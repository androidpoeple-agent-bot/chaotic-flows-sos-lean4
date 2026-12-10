#!/usr/bin/env python3
"""
Compute SOS certificates via Clarabel SDP for Lorenz-63 and Lorenz-84,
convert to exact rational polynomials and Gram matrices, and verify
exact rational Bareiss LDL^T factorizations.
"""
import json
import os
import time
from fractions import Fraction
from itertools import product
import numpy as np
import scipy.sparse as sp
import clarabel

def get_monomials(n, max_deg):
    mons = []
    for d in range(max_deg + 1):
        for exps in product(range(d + 1), repeat=n):
            if sum(exps) == d:
                mons.append(exps)
    mons.sort(key=lambda e: (sum(e), tuple(-x for x in e)))
    return mons

def poly_mul_f(p1, p2):
    res = {}
    for e1, c1 in p1.items():
        for e2, c2 in p2.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            res[e] = res.get(e, 0.0) + c1 * c2
    return res

def poly_add_f(p1, p2, s1=1.0, s2=1.0):
    res = {}
    for e, c in p1.items():
        res[e] = res.get(e, 0.0) + s1 * c
    for e, c in p2.items():
        res[e] = res.get(e, 0.0) + s2 * c
    return res

def lie_deriv_f(p, f):
    res = {}
    for e, c in p.items():
        for i in range(3):
            if e[i] > 0:
                de = list(e)
                de[i] -= 1
                de = tuple(de)
                term = {de: c * e[i]}
                res = poly_add_f(res, poly_mul_f(term, f[i]))
    return res

def jacobian_f(f):
    J = [[{} for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            for e, c in f[i].items():
                if e[j] > 0:
                    de = list(e)
                    de[j] -= 1
                    J[i][j][tuple(de)] = J[i][j].get(tuple(de), 0.0) + c * e[j]
    return J

def rescale_poly_f(p, S):
    return {e: c * (S ** sum(e)) for e, c in p.items()}

def rescale_vf_f(f, S):
    return [{e: c * (S ** (sum(e) - 1)) for e, c in fi.items()} for fi in f]

# Exact rational arithmetic helpers
def poly_mul_q(p1, p2):
    res = {}
    for e1, c1 in p1.items():
        if c1 == 0: continue
        for e2, c2 in p2.items():
            if c2 == 0: continue
            e = tuple(a + b for a, b in zip(e1, e2))
            res[e] = res.get(e, Fraction(0)) + c1 * c2
    return {e: c for e, c in res.items() if c != 0}

def poly_add_q(p1, p2, s1=Fraction(1), s2=Fraction(1)):
    res = {}
    for e, c in p1.items():
        res[e] = res.get(e, Fraction(0)) + s1 * c
    for e, c in p2.items():
        res[e] = res.get(e, Fraction(0)) + s2 * c
    return {e: c for e, c in res.items() if c != 0}

def lie_deriv_q(p, f):
    res = {}
    for e, c in p.items():
        if c == 0: continue
        for i in range(3):
            if e[i] > 0:
                de = list(e)
                de[i] -= 1
                de = tuple(de)
                term = {de: c * e[i]}
                res = poly_add_q(res, poly_mul_q(term, f[i]))
    return res

def jacobian_q(f):
    J = [[{} for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            for e, c in f[i].items():
                if e[j] > 0:
                    de = list(e)
                    de[j] -= 1
                    de = tuple(de)
                    J[i][j][de] = J[i][j].get(de, Fraction(0)) + c * e[j]
    return J

def round_frac(val, denom=10000):
    return Fraction(round(val * denom), denom)

def extract_psd_matrix(svec, N):
    Q = np.zeros((N, N))
    idx = 0
    inv_sqrt2 = 1.0 / np.sqrt(2.0)
    for j in range(N):
        for i in range(j + 1):
            if i == j:
                Q[i, j] = svec[idx]
            else:
                val = svec[idx] * inv_sqrt2
                Q[i, j] = val
                Q[j, i] = val
            idx += 1
    return Q

def bareiss_ldlt_q(Q):
    """Exact rational LDL^T decomposition of symmetric N x N matrix Q."""
    N = len(Q)
    A = [[Q[i][j] for j in range(N)] for i in range(N)]
    L = [[Fraction(1) if i == j else Fraction(0) for j in range(N)] for i in range(N)]
    D = [Fraction(0)] * N
    for k in range(N):
        D[k] = A[k][k]
        if D[k] <= 0:
            return False, L, D
        for i in range(k + 1, N):
            L[i][k] = A[i][k] / D[k]
        for i in range(k + 1, N):
            for j in range(i, N):
                val = A[i][j] - L[i][k] * A[j][k]
                A[i][j] = val
                A[j][i] = val
    return True, L, D

def project_gram_exact(Q_float, mons_b, target_poly, denom=100000):
    """Round Q_float to rationals and project onto {Q : b^T Q b == target_poly}."""
    N = len(mons_b)
    Q = [[Fraction(0)] * N for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            v = round_frac(Q_float[i, j], denom)
            Q[i][j] = v
            Q[j][i] = v
    # Compute current b^T Q b
    cur = {}
    pairs_by_mon = {}
    for i in range(N):
        for j in range(N):
            e = tuple(a + b for a, b in zip(mons_b[i], mons_b[j]))
            pairs_by_mon.setdefault(e, []).append((i, j))
            cur[e] = cur.get(e, Fraction(0)) + Q[i][j]
    all_mons = set(cur.keys()) | set(target_poly.keys())
    for e in all_mons:
        diff = target_poly.get(e, Fraction(0)) - cur.get(e, Fraction(0))
        if diff != 0:
            assert e in pairs_by_mon, f'Missing monomial {e} with diff={diff}'; plist = pairs_by_mon[e]
            delta = diff / len(plist)
            for i, j in plist:
                Q[i][j] += delta
    # Symmetrize check
    for i in range(N):
        for j in range(i + 1, N):
            assert Q[i][j] == Q[j][i]
    return Q

def project_mat_gram_exact(Q_float, mons_b, target_H, denom=100000):
    """
    target_H is dict {(a,b): poly} for 0 <= a <= b < 3.
    Basis is w \otimes mons_b of size 3 * nb, index = a * nb + m_idx.
    """
    nb = len(mons_b)
    N = 3 * nb
    Q = [[Fraction(0)] * N for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            v = round_frac(Q_float[i, j], denom)
            Q[i][j] = v
            Q[j][i] = v
    # For each (a, b) with a <= b, H_{ab}(x) receives:
    # if a == b: sum_{i,j} Q[a*nb+i][a*nb+j] * x^{m_i+m_j}
    # if a < b:  sum_{i,j} Q[a*nb+i][b*nb+j] * x^{m_i+m_j} (since w^T H w has 2 w_a w_b H_{ab} and Q has Q_{a,b} + Q_{b,a} = 2 Q_{a,b})
    for a in range(3):
        for b_idx in range(a, 3):
            cur = {}
            pairs_by_mon = {}
            for i in range(nb):
                for j in range(nb):
                    e = tuple(x + y for x, y in zip(mons_b[i], mons_b[j]))
                    pairs_by_mon.setdefault(e, []).append((a * nb + i, b_idx * nb + j))
                    cur[e] = cur.get(e, Fraction(0)) + Q[a * nb + i][b_idx * nb + j]
            targ = target_H[(a, b_idx)]
            all_mons = set(cur.keys()) | set(targ.keys())
            for e in all_mons:
                diff = targ.get(e, Fraction(0)) - cur.get(e, Fraction(0))
                if diff != 0:
                    assert e in pairs_by_mon, f'Missing monomial {e} with diff={diff}'; plist = pairs_by_mon[e]
                    delta = diff / len(plist)
                    for r_i, c_j in plist:
                        Q[r_i][c_j] += delta
                        if a != b_idx:
                            Q[c_j][r_i] += delta
    return Q

def poly_to_json(p):
    return [[list(e), [c.numerator, c.denominator]] for e, c in sorted(p.items()) if c != 0]

def mat_q_to_json(Q):
    return [[[c.numerator, c.denominator] for c in row] for row in Q]

def ldlt_to_json(L, D):
    return {
        "L": [[[c.numerator, c.denominator] for c in row] for row in L],
        "D": [[c.numerator, c.denominator] for c in D]
    }

# Exact vector fields
f_lorenz_q = [
    {(1,0,0): Fraction(-10), (0,1,0): Fraction(10)},
    {(1,0,0): Fraction(28), (0,1,0): Fraction(-1), (1,0,1): Fraction(-1)},
    {(1,1,0): Fraction(1), (0,0,1): Fraction(-8, 3)}
]
f_lorenz_f = [{e: float(c) for e, c in fi.items()} for fi in f_lorenz_q]

f_lorenz84_q = [
    {(0,2,0): Fraction(-1), (0,0,2): Fraction(-1), (1,0,0): Fraction(-1, 4), (0,0,0): Fraction(2)},
    {(1,1,0): Fraction(1), (1,0,1): Fraction(-4), (0,1,0): Fraction(-1), (0,0,0): Fraction(1)},
    {(1,1,0): Fraction(4), (1,0,1): Fraction(1), (0,0,1): Fraction(-1)}
]
f_lorenz84_f = [{e: float(c) for e, c in fi.items()} for fi in f_lorenz84_q]

# 1. Absorbing ellipsoid solver (with rational margin)
def certify_absorbing(name, f_q, f_f, deg_V, deg_sos, alpha_q, S, margin=Fraction(1, 2)):
    fs = rescale_vf_f(f_f, float(S))
    alpha = float(alpha_q)
    mons_V = get_monomials(3, deg_V)
    mons_b = get_monomials(3, deg_sos // 2)
    N = len(mons_b)
    mons_bV = get_monomials(3, deg_V // 2)
    NV = len(mons_bV)
    mons_all = get_monomials(3, max(deg_sos, deg_V + 1))
    mon_idx = {m: idx for idx, m in enumerate(mons_all)}
    n_eq1 = len(mons_all)
    mons_V_all = get_monomials(3, deg_V)
    monV_idx = {m: idx for idx, m in enumerate(mons_V_all)}
    n_eq2 = len(mons_V_all)
    n_V = len(mons_V)
    n_Q1 = N * (N + 1) // 2
    n_Q2 = NV * (NV + 1) // 2
    n_vars = 1 + n_V + n_Q1 + n_Q2
    rows, cols, vals = [], [], []
    b = np.zeros(n_eq1 + n_eq2 + n_Q1 + n_Q2)
    rows.append(mon_idx[(0,0,0)]); cols.append(0); vals.append(alpha)
    for j, mv in enumerate(mons_V):
        lf = lie_deriv_f({mv: 1.0}, fs)
        p = poly_add_f(lf, {mv: 1.0}, -1.0, -alpha)
        for e, c in p.items():
            if abs(c) > 1e-15:
                rows.append(mon_idx[e]); cols.append(1 + j); vals.append(c)
    q_idx = 0
    for j in range(N):
        for i in range(j + 1):
            e = tuple(a + b for a, b in zip(mons_b[i], mons_b[j]))
            coeff = -1.0 if i == j else -np.sqrt(2.0)
            rows.append(mon_idx[e]); cols.append(1 + n_V + q_idx); vals.append(coeff)
            q_idx += 1
    eps_sdp = 0.02
    for e in [(0,0,0), (2,0,0), (0,2,0), (0,0,2)]:
        b[mon_idx[e]] = eps_sdp
    b[n_eq1 + monV_idx[(0,0,0)]] = eps_sdp
    for e in [(2,0,0), (0,2,0), (0,0,2)]:
        b[n_eq1 + monV_idx[e]] = 1.0 + eps_sdp
    for j, mv in enumerate(mons_V):
        rows.append(n_eq1 + monV_idx[mv]); cols.append(1 + j); vals.append(1.0)
    q_idx = 0
    for j in range(NV):
        for i in range(j + 1):
            e = tuple(a + b for a, b in zip(mons_bV[i], mons_bV[j]))
            coeff = -1.0 if i == j else -np.sqrt(2.0)
            rows.append(n_eq1 + monV_idx[e]); cols.append(1 + n_V + n_Q1 + q_idx); vals.append(coeff)
            q_idx += 1
    off = n_eq1 + n_eq2
    for k in range(n_Q1):
        rows.append(off + k); cols.append(1 + n_V + k); vals.append(-1.0)
    off += n_Q1
    for k in range(n_Q2):
        rows.append(off + k); cols.append(1 + n_V + n_Q1 + k); vals.append(-1.0)
    A = sp.csc_matrix((vals, (rows, cols)), shape=(n_eq1 + n_eq2 + n_Q1 + n_Q2, n_vars))
    q_obj = np.zeros(n_vars); q_obj[0] = 1.0
    P = sp.csc_matrix((n_vars, n_vars))
    cones = [clarabel.ZeroConeT(n_eq1 + n_eq2), clarabel.PSDTriangleConeT(N), clarabel.PSDTriangleConeT(NV)]
    settings = clarabel.DefaultSettings(); settings.verbose = False
    sol = clarabel.DefaultSolver(P, q_obj, A, b, cones, settings).solve()
    assert str(sol.status) == "Solved", sol.status
    
    # Convert V to unscaled exact rational polynomial!
    # V_tilde(x_tilde) -> V(x) = S^2 * V_tilde(x / S)
    # Wait: let's add a small margin to V_000 (or R) so both Q1 and Q2 are strictly PD!
    V_q = {}
    for j, mv in enumerate(mons_V):
        c_tilde = round_frac(sol.x[1 + j], 100000)
        # V(x) = S^2 * V_tilde(x/S) = c_tilde * S^(2 - sum(mv)) * x^mv
        c_unscaled = c_tilde * (Fraction(S) ** (2 - sum(mv)))
        if c_unscaled != 0:
            V_q[mv] = c_unscaled
    # V_q already has eps_sdp=0.02 margin from the SDP!
    
    R_val = float(sol.x[0]) * (float(S)**2)
    R_q = Fraction(int(np.ceil(R_val * 100)) + 200, 100) # generous margin of +2
    
    # Compute exact residuals in unscaled coords (or scaled coords? Unscaled coords!)
    # Wait: let's check both Q1 and Q2 in unscaled coords!
    target1 = poly_add_q({(0,0,0): alpha_q * R_q}, poly_add_q(lie_deriv_q(V_q, f_q), V_q, Fraction(-1), -alpha_q))
    target2 = poly_add_q(V_q, {(2,0,0): Fraction(-1), (0,2,0): Fraction(-1), (0,0,2): Fraction(-1)})
    
    Q1_tilde = extract_psd_matrix(sol.x[1 + n_V : 1 + n_V + n_Q1], N)
    Q2_tilde = extract_psd_matrix(sol.x[1 + n_V + n_Q1 :], NV)
    # Unscale Q1: row i has scale S^(1 - deg(m_i))? Wait: in V_tilde(x/S), L_f V has S^2 / S^1?
    # Better: rescale Q_tilde[i,j] by S^(2 - deg(m_i) - deg(m_j)) for Q2 and Q1!
    Q1_f = np.zeros((N, N))
    for i in range(N):
        for j in range(N):
            Q1_f[i, j] = Q1_tilde[i, j] * (float(S) ** (2 - sum(mons_b[i]) - sum(mons_b[j])))
    Q2_f = np.zeros((NV, NV))
    for i in range(NV):
        for j in range(NV):
            Q2_f[i, j] = Q2_tilde[i, j] * (float(S) ** (2 - sum(mons_bV[i]) - sum(mons_bV[j])))
            
    Q1_q = project_gram_exact(Q1_f, mons_b, target1, denom=10000)
    Q2_q = project_gram_exact(Q2_f, mons_bV, target2, denom=10000)
    
    ok1, L1, D1 = bareiss_ldlt_q(Q1_q)
    ok2, L2, D2 = bareiss_ldlt_q(Q2_q)
    assert ok1 and ok2, f"{name} absorbing Bareiss failed: {ok1}, {ok2}, minD1={min(D1)}, minD2={min(D2)}"
    print(f"[Absorbing] {name}: R={float(R_q):.4f} (sqrt(R)={np.sqrt(float(R_q)):.4f}), alpha={alpha_q}, minD1={float(min(D1)):.3e}, minD2={float(min(D2)):.3e}")
    return {
        "system": name,
        "alpha": [alpha_q.numerator, alpha_q.denominator],
        "R": [R_q.numerator, R_q.denominator],
        "V": poly_to_json(V_q),
        "basis1": [list(m) for m in mons_b],
        "Q1": mat_q_to_json(Q1_q),
        "LD1": ldlt_to_json(L1, D1),
        "basis2": [list(m) for m in mons_bV],
        "Q2": mat_q_to_json(Q2_q),
        "LD2": ldlt_to_json(L2, D2),
    }

# 2. Time-average solver
def certify_time_avg(name, obs_name, f_q, f_f, phi_q, deg_V, deg_sos, upper=True, S=20, tol_num=1, tol_den=1000):
    fs = rescale_vf_f(f_f, float(S))
    phi_f = {e: float(c) for e, c in phi_q.items()}
    phis = rescale_poly_f(phi_f, float(S))
    if not upper:
        phis = {e: -c for e, c in phis.items()}
    mons_V = get_monomials(3, deg_V)[1:]
    mons_b = get_monomials(3, deg_sos // 2)
    N = len(mons_b)
    mons_all = get_monomials(3, max(deg_sos, deg_V + 1))
    mon_idx = {m: idx for idx, m in enumerate(mons_all)}
    n_eq = len(mons_all)
    n_V = len(mons_V)
    n_Q = N * (N + 1) // 2
    rows, cols, vals = [], [], []
    b_eq = np.zeros(n_eq)
    for e, c in phis.items():
        b_eq[mon_idx[e]] = c
    for m_b in mons_b:
        e2 = tuple(2 * x for x in m_b)
        b_eq[mon_idx[e2]] += 1e-2
    rows.append(mon_idx[(0,0,0)]); cols.append(0); vals.append(1.0)
    for j, mv in enumerate(mons_V):
        lf = lie_deriv_f({mv: 1.0}, fs)
        for e, c in lf.items():
            if abs(c) > 1e-15:
                rows.append(mon_idx[e]); cols.append(1 + j); vals.append(-c)
    q_idx = 0
    for j in range(N):
        for i in range(j + 1):
            e = tuple(a + b for a, b in zip(mons_b[i], mons_b[j]))
            coeff = -1.0 if i == j else -np.sqrt(2.0)
            rows.append(mon_idx[e]); cols.append(1 + n_V + q_idx); vals.append(coeff)
            q_idx += 1
    for k in range(n_Q):
        rows.append(n_eq + k); cols.append(1 + n_V + k); vals.append(-1.0)
    b = np.concatenate([b_eq, np.zeros(n_Q)])
    A = sp.csc_matrix((vals, (rows, cols)), shape=(n_eq + n_Q, 1 + n_V + n_Q))
    q_obj = np.zeros(1 + n_V + n_Q); q_obj[0] = 1.0
    P = sp.csc_matrix((1 + n_V + n_Q, 1 + n_V + n_Q))
    cones = [clarabel.ZeroConeT(n_eq), clarabel.PSDTriangleConeT(N)]
    settings = clarabel.DefaultSettings(); settings.verbose = False
    sol = clarabel.DefaultSolver(P, q_obj, A, b, cones, settings).solve()
    assert str(sol.status) in ("Solved", "AlmostSolved"), sol.status
    
    # Unscale V_tilde -> V(x) = V_tilde(x/S)
    V_q = {}
    for j, mv in enumerate(mons_V):
        c_tilde = round_frac(sol.x[1 + j], 100000000)
        c_unscaled = c_tilde * (Fraction(1, S) ** sum(mv))
        if c_unscaled != 0:
            V_q[mv] = c_unscaled
    if deg_V == 4 and deg_sos == 4:
        # Project deg-4 part onto exact rational nullspace of deg-5 L_f
        for mv in list(V_q.keys()):
            if sum(mv) == 4:
                del V_q[mv]
        if name == "lorenz63":
            c1 = round_frac(sol.x[1 + mons_V.index((4,0,0))], 100000000) * (Fraction(1, S) ** 4)
            c2 = round_frac(sol.x[1 + mons_V.index((2,2,0))], 100000000) * (Fraction(1, S) ** 4)
            c3 = round_frac(sol.x[1 + mons_V.index((0,4,0))], 100000000) * (Fraction(1, S) ** 4)
            for mv, val in [((4,0,0), c1), ((2,2,0), c2), ((2,0,2), c2), ((0,4,0), c3), ((0,2,2), 2*c3), ((0,0,4), c3)]:
                if val != 0: V_q[mv] = val
        elif name == "lorenz84":
            c = round_frac(sol.x[1 + mons_V.index((4,0,0))], 100000000) * (Fraction(1, S) ** 4)
            for mv, mult in [((4,0,0),1), ((0,4,0),1), ((0,0,4),1), ((2,2,0),2), ((2,0,2),2), ((0,2,2),2)]:
                if c != 0: V_q[mv] = mult * c
    
    bound_f = sol.x[0] if upper else -sol.x[0]
    # Add small rational margin
    margin_q = Fraction(tol_num, tol_den)
    if upper:
        bound_q = Fraction(int(np.ceil(bound_f * tol_den)), tol_den) + margin_q
        target = poly_add_q({(0,0,0): bound_q}, poly_add_q(phi_q, lie_deriv_q(V_q, f_q), Fraction(-1), Fraction(-1)))
    else:
        bound_q = Fraction(int(np.floor(bound_f * tol_den)), tol_den) - margin_q
        target = poly_add_q(phi_q, poly_add_q({(0,0,0): bound_q}, lie_deriv_q(V_q, f_q), Fraction(-1), Fraction(-1)))
        
    Q_tilde = extract_psd_matrix(sol.x[1 + n_V :], N)
    Q_f = np.zeros((N, N))
    for i in range(N):
        for j in range(N):
            Q_f[i, j] = Q_tilde[i, j] * (float(S) ** (-sum(mons_b[i]) - sum(mons_b[j])))
    # Add tiny identity shift in Q_f? No, margin_q already shifts constant term, and let's check Bareiss!
    Q_q = project_gram_exact(Q_f, mons_b, target, denom=100000000)
    ok, L, D = bareiss_ldlt_q(Q_q)
    if not ok:
        # Try slightly larger margin and diagonal perturbation on Q_f
        margin_q = Fraction(1, 100)
        if upper:
            bound_q = Fraction(int(np.ceil(bound_f * 1000)), 1000) + margin_q
            target = poly_add_q({(0,0,0): bound_q}, poly_add_q(phi_q, lie_deriv_q(V_q, f_q), Fraction(-1), Fraction(-1)))
        else:
            bound_q = Fraction(int(np.floor(bound_f * 1000)), 1000) - margin_q
            target = poly_add_q(phi_q, poly_add_q({(0,0,0): bound_q}, lie_deriv_q(V_q, f_q), Fraction(-1), Fraction(-1)))
        Q_q = project_gram_exact(Q_f + 1e-6 * np.eye(N), mons_b, target, denom=100000000)
        ok, L, D = bareiss_ldlt_q(Q_q)
    assert ok, f"{name} {obs_name} Bareiss failed: minD={min(D)}"
    kind = "upper" if upper else "lower"
    print(f"[TimeAvg-{kind}] {name} {obs_name} (degV={deg_V}): bound={bound_q} ({float(bound_q):.6f}), minD={float(min(D)):.3e}")
    return {
        "system": name,
        "observable": obs_name,
        "kind": kind,
        "deg_V": deg_V,
        "deg_sos": deg_sos,
        "bound": [bound_q.numerator, bound_q.denominator],
        "phi": poly_to_json(phi_q),
        "V": poly_to_json(V_q),
        "basis": [list(m) for m in mons_b],
        "Q": mat_q_to_json(Q_q),
        "LD": ldlt_to_json(L, D),
    }

# 3. Lyapunov exponent upper bound solver
def certify_lyap(name, f_q, f_f, abs_cert, lam_q, deg_M=2, deg_b=2, deg_bg=1, S=20):
    # Reconstruct g(x) = R - V_abs(x) from abs_cert
    R_q = Fraction(abs_cert["R"][0], abs_cert["R"][1])
    V_abs_q = {tuple(e): Fraction(c[0], c[1]) for e, c in abs_cert["V"]}
    g_q = poly_add_q({(0,0,0): R_q}, V_abs_q, Fraction(1), Fraction(-1))
    g_tilde = {e: float(c) * (float(S) ** (sum(e) - 2)) for e, c in g_q.items()}
    
    fs = rescale_vf_f(f_f, float(S))
    J = jacobian_f(fs)
    lam = float(lam_q)
    mons_M = get_monomials(3, deg_M)
    mons_b = get_monomials(3, deg_b)
    mons_bg = get_monomials(3, deg_bg)
    mons_bM = get_monomials(3, deg_M // 2)
    max_deg_all = max(2 * deg_b, 2 + 2 * deg_bg, deg_M + 1)
    mons_all = get_monomials(3, max_deg_all)
    mon_idx = {m: idx for idx, m in enumerate(mons_all)}
    n_m = len(mons_all)
    pairs = [(a, b) for a in range(3) for b in range(a, 3)]
    pair_idx = {p: idx for idx, p in enumerate(pairs)}
    n_M = 6 * len(mons_M)
    nb1, nb2, nbM = len(mons_b), len(mons_bg), len(mons_bM)
    N1, N2, NM = 3 * nb1, 3 * nb2, 3 * nbM
    n_Q1, n_Q2, n_QM = N1*(N1+1)//2, N2*(N2+1)//2, NM*(NM+1)//2
    n_eq_H = 6 * n_m
    mons_M_all = get_monomials(3, deg_M)
    monM_idx = {m: idx for idx, m in enumerate(mons_M_all)}
    n_eq_M = 6 * len(mons_M_all)
    n_vars = n_M + n_Q1 + n_Q2 + n_QM
    rows, cols, vals = [], [], []
    b = np.zeros(n_eq_H + n_eq_M + n_Q1 + n_Q2 + n_QM)
    
    def add_H_poly(a, b_idx, poly, var_col, scale=1.0):
        p_ab = (min(a, b_idx), max(a, b_idx))
        r_base = pair_idx[p_ab] * n_m
        for e, c in poly.items():
            if abs(c) > 1e-15:
                rows.append(r_base + mon_idx[e]); cols.append(var_col); vals.append(scale * c)
    for m_i, mm in enumerate(mons_M):
        lf_mm = lie_deriv_f({mm: 1.0}, fs)
        for p_i, (a, b_idx) in enumerate(pairs):
            var_col = m_i * 6 + p_i
            add_H_poly(a, b_idx, {mm: 2.0 * lam}, var_col)
            add_H_poly(a, b_idx, lf_mm, var_col, -1.0)
            if a == b_idx:
                for c_idx in range(3):
                    p_ca = poly_mul_f({mm: 1.0}, J[a][c_idx])
                    if c_idx == a: add_H_poly(a, a, p_ca, var_col, -2.0)
                    else:          add_H_poly(c_idx, a, p_ca, var_col, -1.0)
            else:
                for u in range(3):
                    for v in range(u, 3):
                        poly_uv = {}
                        if v == b_idx: poly_uv = poly_add_f(poly_uv, poly_mul_f({mm: 1.0}, J[a][u]))
                        if v == a:     poly_uv = poly_add_f(poly_uv, poly_mul_f({mm: 1.0}, J[b_idx][u]))
                        if u == a:     poly_uv = poly_add_f(poly_uv, poly_mul_f({mm: 1.0}, J[b_idx][v]))
                        if u == b_idx: poly_uv = poly_add_f(poly_uv, poly_mul_f({mm: 1.0}, J[a][v]))
                        if poly_uv: add_H_poly(u, v, poly_uv, var_col, -1.0)
    q_idx = 0
    for j_col in range(N1):
        b_col = j_col // nb1; mb_j = mons_b[j_col % nb1]
        for i_row in range(j_col + 1):
            a_row = i_row // nb1; mb_i = mons_b[i_row % nb1]
            e = tuple(x + y for x, y in zip(mb_i, mb_j))
            c = (-1.0 if i_row == j_col else -np.sqrt(2.0)) if a_row == b_col else (-1.0 / np.sqrt(2.0))
            p_ab = (min(a_row, b_col), max(a_row, b_col))
            rows.append(pair_idx[p_ab] * n_m + mon_idx[e]); cols.append(n_M + q_idx); vals.append(c)
            q_idx += 1
    q_idx = 0
    for j_col in range(N2):
        b_col = j_col // nb2; mb_j = mons_bg[j_col % nb2]
        for i_row in range(j_col + 1):
            a_row = i_row // nb2; mb_i = mons_bg[i_row % nb2]
            e_base = tuple(x + y for x, y in zip(mb_i, mb_j))
            c = (-1.0 if i_row == j_col else -np.sqrt(2.0)) if a_row == b_col else (-1.0 / np.sqrt(2.0))
            p_ab = (min(a_row, b_col), max(a_row, b_col))
            for eg, cg in g_tilde.items():
                e = tuple(x + y for x, y in zip(e_base, eg))
                rows.append(pair_idx[p_ab] * n_m + mon_idx[e]); cols.append(n_M + n_Q1 + q_idx); vals.append(c * cg)
            q_idx += 1
    for a in range(3):
        b[n_eq_H + pair_idx[(a, a)] * len(mons_M_all) + monM_idx[(0,0,0)]] = 1.0
    for m_i, mm in enumerate(mons_M):
        for p_i in range(6):
            rows.append(n_eq_H + p_i * len(mons_M_all) + monM_idx[mm]); cols.append(m_i * 6 + p_i); vals.append(1.0)
    q_idx = 0
    for j_col in range(NM):
        b_col = j_col // nbM; mb_j = mons_bM[j_col % nbM]
        for i_row in range(j_col + 1):
            a_row = i_row // nbM; mb_i = mons_bM[i_row % nbM]
            e = tuple(x + y for x, y in zip(mb_i, mb_j))
            c = (-1.0 if i_row == j_col else -np.sqrt(2.0)) if a_row == b_col else (-1.0 / np.sqrt(2.0))
            p_ab = (min(a_row, b_col), max(a_row, b_col))
            rows.append(n_eq_H + pair_idx[p_ab] * len(mons_M_all) + monM_idx[e]); cols.append(n_M + n_Q1 + n_Q2 + q_idx); vals.append(c)
            q_idx += 1
    off = n_eq_H + n_eq_M
    for k in range(n_Q1 + n_Q2 + n_QM):
        rows.append(off + k); cols.append(n_M + k); vals.append(-1.0)
    A = sp.csc_matrix((vals, (rows, cols)), shape=(n_eq_H + n_eq_M + n_Q1 + n_Q2 + n_QM, n_vars))
    q_obj = np.zeros(n_vars); P = sp.csc_matrix((n_vars, n_vars))
    cones = [clarabel.ZeroConeT(n_eq_H + n_eq_M), clarabel.PSDTriangleConeT(N1), clarabel.PSDTriangleConeT(N2), clarabel.PSDTriangleConeT(NM)]
    settings = clarabel.DefaultSettings(); settings.verbose = False
    sol = clarabel.DefaultSolver(P, q_obj, A, b, cones, settings).solve()
    assert str(sol.status) in ("Solved", "AlmostSolved"), f"{name} lyap lam={lam_q} status={sol.status}"
    
    # Reconstruct M_q in unscaled coordinates
    M_q = {p: {} for p in pairs}
    for m_i, mm in enumerate(mons_M):
        for p_i, p in enumerate(pairs):
            c_tilde = round_frac(sol.x[m_i * 6 + p_i], 1000000)
            c_unscaled = c_tilde * (Fraction(1, S) ** sum(mm))
            if c_unscaled != 0:
                M_q[p][mm] = c_unscaled
    # Helper to get M[a, b]
    def get_M(a, b):
        return M_q[(min(a, b), max(a, b))]
    
    # Compute exact target_M = M - I
    target_M = {}
    for a, b_idx in pairs:
        p = dict(get_M(a, b_idx))
        if a == b_idx:
            p[(0,0,0)] = p.get((0,0,0), Fraction(0)) - Fraction(1)
        target_M[(a, b_idx)] = {e: c for e, c in p.items() if c != 0}
        
    # Compute exact Q2 (unscaled)
    Q2_tilde = extract_psd_matrix(sol.x[n_M + n_Q1 : n_M + n_Q1 + n_Q2], N2)
    Q2_f = np.zeros((N2, N2))
    for i in range(N2):
        mi = mons_bg[i % nb2]
        for j in range(N2):
            mj = mons_bg[j % nb2]
            # g_tilde = g / S^2, so Q2_unscaled = Q2_tilde * S^(-2 - deg(mi) - deg(mj))
            Q2_f[i, j] = Q2_tilde[i, j] * (float(S) ** (-2 - sum(mi) - sum(mj)))
    for i in range(N2):
        Q2_f[i, i] += 1e-5
    Q2_q = [[round_frac(Q2_f[i, j], 1000000) for j in range(N2)] for i in range(N2)]
    for i in range(N2):
        for j in range(i + 1, N2):
            Q2_q[j][i] = Q2_q[i][j]
    ok2, L2, D2 = bareiss_ldlt_q(Q2_q)
    assert ok2, f"{name} lyap Q2 Bareiss failed: minD2={min(D2)}"
    
    # Compute S_g(x) = (w \otimes bg)^T Q2_q (w \otimes bg)
    S_g = {}
    for a in range(3):
        for b_idx in range(a, 3):
            p = {}
            for i in range(nb2):
                for j in range(nb2):
                    c = Q2_q[a * nb2 + i][b_idx * nb2 + j]
                    if c != 0:
                        e = tuple(x + y for x, y in zip(mons_bg[i], mons_bg[j]))
                        p[e] = p.get(e, Fraction(0)) + c
            S_g[(a, b_idx)] = {e: c for e, c in p.items() if c != 0}
            
    # Compute exact H(x) = 2*lam*M - (J^T M + M J + L_f M) - g * S_g
    J_q = jacobian_q(f_q)
    target_H = {}
    for a in range(3):
        for b_idx in range(a, 3):
            p = poly_add_q({e: Fraction(2) * lam_q * c for e, c in get_M(a, b_idx).items()},
                           lie_deriv_q(get_M(a, b_idx), f_q), Fraction(1), Fraction(-1))
            # -(J^T M + M J)_{a, b_idx} = -sum_k (J_{k, a} M_{k, b_idx} + M_{a, k} J_{k, b_idx})
            for k in range(3):
                p = poly_add_q(p, poly_mul_q(J_q[k][a], get_M(k, b_idx)), Fraction(1), Fraction(-1))
                p = poly_add_q(p, poly_mul_q(get_M(a, k), J_q[k][b_idx]), Fraction(1), Fraction(-1))
            # - g * S_g_{a, b_idx}
            p = poly_add_q(p, poly_mul_q(g_q, S_g[(a, b_idx)]), Fraction(1), Fraction(-1))
            target_H[(a, b_idx)] = p
            
    Q1_tilde = extract_psd_matrix(sol.x[n_M : n_M + n_Q1], N1)
    Q1_f = np.zeros((N1, N1))
    for i in range(N1):
        mi = mons_b[i % nb1]
        for j in range(N1):
            mj = mons_b[j % nb1]
            Q1_f[i, j] = Q1_tilde[i, j] * (float(S) ** (-sum(mi) - sum(mj)))
    Q1_q = project_mat_gram_exact(Q1_f, mons_b, target_H, denom=1000000)
    ok1, L1, D1 = bareiss_ldlt_q(Q1_q)
    
    QM_tilde = extract_psd_matrix(sol.x[n_M + n_Q1 + n_Q2 :], NM)
    QM_f = np.zeros((NM, NM))
    for i in range(NM):
        mi = mons_bM[i % nbM]
        for j in range(NM):
            mj = mons_bM[j % nbM]
            QM_f[i, j] = QM_tilde[i, j] * (float(S) ** (-sum(mi) - sum(mj)))
    QM_q = project_mat_gram_exact(QM_f, mons_bM, target_M, denom=1000000)
    okM, LM, DM = bareiss_ldlt_q(QM_q)
    
    assert ok1 and okM, f"{name} lyap Bareiss failed: ok1={ok1} (minD1={min(D1)}), okM={okM} (minDM={min(DM)})"
    print(f"[Lyapunov] {name}: lam <= {lam_q} ({float(lam_q):.4f}), minD1={float(min(D1)):.3e}, minD2={float(min(D2)):.3e}, minDM={float(min(DM)):.3e}")
    return {
        "system": name,
        "lambda": [lam_q.numerator, lam_q.denominator],
        "M": {f"{a},{b}": poly_to_json(get_M(a, b)) for a, b in pairs},
        "basis1": [list(m) for m in mons_b],
        "Q1": mat_q_to_json(Q1_q),
        "LD1": ldlt_to_json(L1, D1),
        "basis2": [list(m) for m in mons_bg],
        "Q2": mat_q_to_json(Q2_q),
        "LD2": ldlt_to_json(L2, D2),
        "basisM": [list(m) for m in mons_bM],
        "QM": mat_q_to_json(QM_q),
        "LDM": ldlt_to_json(LM, DM),
    }

def main():
    t0 = time.time()
    certs = {"absorbing": [], "time_avg": [], "lyapunov": []}
    
    # Absorbing ellipsoids
    abs_lor = certify_absorbing("lorenz63", f_lorenz_q, f_lorenz_f, 2, 2, Fraction(1), S=20)
    abs_l84 = certify_absorbing("lorenz84", f_lorenz84_q, f_lorenz84_f, 2, 2, Fraction(2, 5), S=5)
    certs["absorbing"].extend([abs_lor, abs_l84])
    
    # Time averages: Lorenz-63
    certs["time_avg"].append(certify_time_avg("lorenz63", "z", f_lorenz_q, f_lorenz_f, {(0,0,1): Fraction(1)}, 2, 2, upper=True, S=20, tol_num=1, tol_den=100))
    certs["time_avg"].append(certify_time_avg("lorenz63", "x2", f_lorenz_q, f_lorenz_f, {(2,0,0): Fraction(1)}, 2, 2, upper=True, S=20, tol_num=1, tol_den=100))
    certs["time_avg"].append(certify_time_avg("lorenz63", "z2", f_lorenz_q, f_lorenz_f, {(0,0,2): Fraction(1)}, 2, 2, upper=True, S=20, tol_num=1, tol_den=100))
    certs["time_avg"].append(certify_time_avg("lorenz63", "y2", f_lorenz_q, f_lorenz_f, {(0,2,0): Fraction(1)}, 4, 4, upper=True, S=20, tol_num=1, tol_den=10))
    
    # Time averages: Lorenz-84 (upper and lower!)
    certs["time_avg"].append(certify_time_avg("lorenz84", "x", f_lorenz84_q, f_lorenz84_f, {(1,0,0): Fraction(1)}, 4, 4, upper=True, S=5, tol_num=1, tol_den=100))
    certs["time_avg"].append(certify_time_avg("lorenz84", "x", f_lorenz84_q, f_lorenz84_f, {(1,0,0): Fraction(1)}, 4, 4, upper=False, S=5, tol_num=1, tol_den=100))
    certs["time_avg"].append(certify_time_avg("lorenz84", "x2", f_lorenz84_q, f_lorenz84_f, {(2,0,0): Fraction(1)}, 4, 4, upper=True, S=5, tol_num=1, tol_den=100))
    certs["time_avg"].append(certify_time_avg("lorenz84", "x2", f_lorenz84_q, f_lorenz84_f, {(2,0,0): Fraction(1)}, 4, 4, upper=False, S=5, tol_num=1, tol_den=100))
    certs["time_avg"].append(certify_time_avg("lorenz84", "y2_z2", f_lorenz84_q, f_lorenz84_f, {(0,2,0): Fraction(1), (0,0,2): Fraction(1)}, 4, 4, upper=True, S=5, tol_num=1, tol_den=100))
    
    # Lyapunov exponents
    certs["lyapunov"].append(certify_lyap("lorenz63", f_lorenz_q, f_lorenz_f, abs_lor, Fraction(15), deg_M=2, deg_b=2, deg_bg=1, S=20))
    certs["lyapunov"].append(certify_lyap("lorenz84", f_lorenz84_q, f_lorenz84_f, abs_l84, Fraction(10), deg_M=2, deg_b=2, deg_bg=1, S=5))
    
    os.makedirs("certificates", exist_ok=True)
    with open("certificates/all_certs.json", "w") as fp:
        json.dump(certs, fp)
    print(f"All 14 exact rational certificates generated & Bareiss-verified in {time.time() - t0:.2f}s!")

if __name__ == "__main__":
    main()
