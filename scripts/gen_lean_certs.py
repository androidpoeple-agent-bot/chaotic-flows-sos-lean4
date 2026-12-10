#!/usr/bin/env python3
"""
Generate lean4/Certificates.lean from certificates/all_certs.json using
denominator-cleared pure-Int SOS certificates (S, [(wZ_k, qZ_k), ...]).
"""
import json
import sys
from math import lcm
from fractions import Fraction

sys.set_int_max_str_digits(50000)

def q_str(num, den):
    if den == 1:
        return f"(Q.ofInt ({num}))"
    return f"(Q.mk' ({num}) {den})"

def poly_str(terms):
    if not terms:
        return "Poly.zero"
    items = [f"(({e[0]}, {e[1]}, {e[2]}), {q_str(c[0], c[1])})" for e, c in terms]
    return "[" + ", ".join(items) + "]"

def polyz_str(terms):
    if not terms:
        return "[]"
    items = [f"(({e[0]}, {e[1]}, {e[2]}), ({c}))" for e, c in terms]
    return "[" + ", ".join(items) + "]"

def lcm_list(xs):
    res = 1
    for x in xs:
        if x > 0:
            res = lcm(res, x)
    return res

def ldlt_to_scalar_sos_z(basis, L, D, extra_dens):
    N = len(basis)
    terms = []
    for k in range(N):
        d_num, d_den = D[k]
        if d_num == 0:
            continue
        row_dens = [L[i][k][1] for i in range(k, N) if L[i][k][0] != 0]
        g_den = lcm_list(row_dens)
        q_poly = []
        for i in range(k, N):
            l_num, l_den = L[i][k]
            if l_num != 0:
                q_poly.append((basis[i], l_num * (g_den // l_den)))
        w = Fraction(d_num, d_den) / Fraction(g_den * g_den, 1)
        terms.append((w, q_poly))
    S = lcm_list([w.denominator for w, _ in terms] + extra_dens)
    terms_z = [(w.numerator * (S // w.denominator), q) for w, q in terms]
    return S, terms_z

def ldlt_to_mat_sos_z(basis, L, D, extra_dens):
    nb = len(basis)
    N = 3 * nb
    terms = []
    for k in range(N):
        d_num, d_den = D[k]
        if d_num == 0:
            continue
        row_dens = [L[i][k][1] for i in range(k, N) if L[i][k][0] != 0]
        g_den = lcm_list(row_dens)
        comps = [[], [], []]
        for i in range(k, N):
            l_num, l_den = L[i][k]
            if l_num != 0:
                comp_idx = i // nb
                mon = basis[i % nb]
                comps[comp_idx].append((mon, l_num * (g_den // l_den)))
        w = Fraction(d_num, d_den) / Fraction(g_den * g_den, 1)
        terms.append((w, comps))
    S = lcm_list([w.denominator for w, _ in terms] + extra_dens)
    terms_z = [(w.numerator * (S // w.denominator), comps) for w, comps in terms]
    return S, terms_z

def scalar_sos_z_str(S, terms_z):
    parts = [f"(({w}), {polyz_str(q)})" for w, q in terms_z]
    return f"({S}, [\n  " + ",\n  ".join(parts) + "\n])"

def mat_sos_z_str(S, terms_z):
    parts = [f"(({w}), ({polyz_str(c[0])}, {polyz_str(c[1])}, {polyz_str(c[2])}))" for w, c in terms_z]
    return f"({S}, [\n  " + ",\n  ".join(parts) + "\n])"

def poly_dens(terms):
    return lcm_list([c[1] for _, c in terms])

def main():
    with open("certificates/all_certs.json") as f:
        certs = json.load(f)

    vf_den = {"lorenz63": 3, "lorenz84": 4}

    lines = [
        "/-",
        "  Certificates.lean",
        "  Denominator-cleared exact integer SOS certificates generated from Clarabel SDP",
        "  and rational Bareiss LDL^T.",
        "-/",
        "import Statements",
        "",
        "abbrev PolyZ := List (Mon × Int)",
        "abbrev CertSOSZ := Nat × List (Int × PolyZ)",
        "abbrev CertMatSOSZ := Nat × List (Int × (PolyZ × PolyZ × PolyZ))",
        "",
    ]

    # Absorbing ellipsoids
    for c in certs["absorbing"]:
        sys_name = c["system"]
        lines.append(f"def cert_{sys_name}_abs_V : Poly := {poly_str(c['V'])}")
        v_den = poly_dens(c["V"])
        a_den = c["alpha"][1]
        r_den = c["R"][1]
        extra1 = [a_den * r_den, v_den * vf_den[sys_name], a_den * v_den]
        extra2 = [v_den]
        S1, s1 = ldlt_to_scalar_sos_z(c["basis1"], c["LD1"]["L"], c["LD1"]["D"], extra1)
        S2, s2 = ldlt_to_scalar_sos_z(c["basis2"], c["LD2"]["L"], c["LD2"]["D"], extra2)
        lines.append(f"def cert_{sys_name}_abs_sos1 : CertSOSZ := {scalar_sos_z_str(S1, s1)}")
        lines.append(f"def cert_{sys_name}_abs_sos2 : CertSOSZ := {scalar_sos_z_str(S2, s2)}")
        lines.append("")

    # Time averages
    abs_info = {c["system"]: c for c in certs["absorbing"]}
    for c in certs["time_avg"]:
        sys_name = c["system"]
        obs = c["observable"]
        kind = c["kind"]
        tag = f"{sys_name}_{obs}_{kind}"
        lines.append(f"def cert_{tag}_V : Poly := {poly_str(c['V'])}")
        v_den = poly_dens(c["V"])
        b_den = c["bound"][1]
        extra = [b_den, v_den * vf_den[sys_name]]
        S, s = ldlt_to_scalar_sos_z(c["basis"], c["LD"]["L"], c["LD"]["D"], extra)
        lines.append(f"def cert_{tag}_sos : CertSOSZ := {scalar_sos_z_str(S, s)}")
        lines.append("")

    # Lyapunov
    for c in certs["lyapunov"]:
        sys_name = c["system"]
        lines.append(f"def cert_{sys_name}_lyap_M : Mat3Poly := fun a b =>")
        lines.append("  match a, b with")
        m_den = 1
        for a in range(3):
            for b in range(3):
                key = f"{min(a,b)},{max(a,b)}"
                m_den = lcm(m_den, poly_dens(c["M"][key]))
                p_str = poly_str(c["M"][key])
                lines.append(f"  | ⟨{a}, _⟩, ⟨{b}, _⟩ => {p_str}")
        lines.append("")
        ab = abs_info[sys_name]
        g_den = lcm(ab["R"][1], poly_dens(ab["V"]))
        lam_den = c["lambda"][1]

        # Sg entries have denominators from LD2 (which are terms of matSosEntry cert_lyap_sos2)
        # Wait: in Statements.lean, Sg = matSosEntry cert_lyap_sos2!
        # Let's compute matSosEntry denominators or just build Sg directly over Z too!
        SM, sm = ldlt_to_mat_sos_z(c["basisM"], c["LDM"]["L"], c["LDM"]["D"], [m_den])
        S2, s2 = ldlt_to_mat_sos_z(c["basis2"], c["LD2"]["L"], c["LD2"]["D"], [1])
        # Note: in Proofs.lean, we pass Sg as Mat3Poly with denominator S2 (from s2)!
        # So Sg has denominator S2, hence g * Sg has denominator g_den * S2!
        extra1 = [lam_den * m_den, m_den * vf_den[sys_name], g_den * S2]
        S1, s1 = ldlt_to_mat_sos_z(c["basis1"], c["LD1"]["L"], c["LD1"]["D"], extra1)
        lines.append(f"def cert_{sys_name}_lyap_sosM : CertMatSOSZ := {mat_sos_z_str(SM, sm)}")
        lines.append(f"def cert_{sys_name}_lyap_sos2 : CertMatSOSZ := {mat_sos_z_str(S2, s2)}")
        lines.append(f"def cert_{sys_name}_lyap_sos1 : CertMatSOSZ := {mat_sos_z_str(S1, s1)}")
        lines.append("")

    with open("lean4/Certificates.lean", "w") as f:
        f.write("\n".join(lines))
    print(f"Wrote lean4/Certificates.lean ({len(lines)} lines)")

if __name__ == "__main__":
    main()
