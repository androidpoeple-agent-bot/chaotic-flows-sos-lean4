#!/usr/bin/env python3
"""
Generate exact LaTeX representations of all 13 rational SOS certificates
from certificates/all_certs.json for inclusion in main.tex.
"""
import json
from fractions import Fraction
from math import lcm

def fmt_q(num, den, first=False):
    if den == 1:
        s = f"{abs(num)}"
    else:
        s = f"\\frac{{{abs(num)}}}{{{den}}}"
    if num < 0:
        return ("-" if first else " - ") + s
    else:
        return ("" if first else " + ") + s

def fmt_mon(e):
    vars_ = ["x", "y", "z"]
    parts = []
    for v, p in zip(vars_, e):
        if p == 1:
            parts.append(v)
        elif p > 1:
            parts.append(f"{v}^{{{p}}}")
    return "".join(parts)

def fmt_poly(terms, wrap_every=0):
    if not terms:
        return "0"
    sorted_t = sorted(terms, key=lambda t: (sum(t[0]), tuple(-x for x in t[0])))
    out = []
    for e, (n, d) in sorted_t:
        if n == 0:
            continue
        m_str = fmt_mon(e)
        is_first = (len(out) == 0)
        if m_str == "":
            tok = fmt_q(n, d, first=is_first)
        else:
            if abs(n) == 1 and d == 1:
                sign = ("-" if n < 0 else ("" if is_first else " + "))
                if not is_first and n < 0:
                    sign = " - "
                tok = sign + m_str
            else:
                tok = fmt_q(n, d, first=is_first) + "\\," + m_str
        if wrap_every > 0 and len(out) > 0 and len(out) % wrap_every == 0:
            out.append("\\\\ &\\quad " + tok.lstrip())
        else:
            out.append(tok)
    return "".join(out) if out else "0"

def ldlt_to_scalar_terms(basis, L, D):
    N = len(basis)
    terms = []
    for k in range(N):
        dn, dd = D[k]
        if dn == 0:
            continue
        row_dens = [L[i][k][1] for i in range(k, N) if L[i][k][0] != 0]
        g_den = 1
        for rd in row_dens:
            g_den = lcm(g_den, rd)
        q_poly = []
        for i in range(k, N):
            ln, ld_ = L[i][k]
            if ln != 0:
                q_poly.append((basis[i], [ln * (g_den // ld_), 1]))
        w = Fraction(dn, dd) / Fraction(g_den * g_den, 1)
        terms.append((w, q_poly))
    return terms

def fmt_basis(basis):
    return "(" + ", ".join(fmt_mon(e) or "1" for e in basis) + ")^\\top"

def main():
    with open("certificates/all_certs.json") as f:
        certs = json.load(f)

    lines = []
    lines.append("\\section{Explicit Rational Auxiliary Functions and SOS Certificates}")
    lines.append("\\label{app:certificates}")
    lines.append("Every certificate below is exported directly from \\texttt{certificates/all\\_certs.json} and verified in pure integer/rational arithmetic by both the Rust Bareiss $LDL^\\top$ verifier and the Lean~4.36.0 kernel (\\texttt{Proofs.lean}). For degree-$2$ witnesses ($N=4$), we print the complete closed-form sum of squares $\\sum_{k=1}^4 w_k q_k(x,y,z)^2$. For degree-$4$ scalar witnesses ($N=10$) and matrix Lyapunov witnesses ($N=12, 30$), we print the exact auxiliary polynomial $V(x,y,z)$ (or $M(x,y,z)$), the exact rational Gram matrix $Q$ in $b(x)^\\top Q b(x)$, and the minimum Bareiss pivot $D_{\\min} > 0$.")
    lines.append("")

    # 1. Absorbing ellipsoids
    lines.append("\\subsection{Global Absorbing Ellipsoid Certificates}")
    for c in certs["absorbing"]:
        sys_label = "Lorenz-63" if c["system"] == "lorenz63" else "Lorenz-84"
        an, ad = c["alpha"]
        rn, rd = c["R"]
        lines.append(f"\\paragraph{{{sys_label} ($\\alpha = {fmt_q(an, ad, True)}$, $R = {fmt_q(rn, rd, True)}$).}}")
        lines.append("\\begin{align*}")
        lines.append(f"V_{{\\mathrm{{abs}}}}(x,y,z) &= {fmt_poly(c['V'], wrap_every=4)}.\\\\")
        s1 = ldlt_to_scalar_terms(c["basis1"], c["LD1"]["L"], c["LD1"]["D"])
        s2 = ldlt_to_scalar_terms(c["basis2"], c["LD2"]["L"], c["LD2"]["D"])
        lines.append("\\alpha R - \\mathcal{L}_f V_{\\mathrm{abs}} - \\alpha V_{\\mathrm{abs}} &= ")
        for idx, (w, q) in enumerate(s1):
            pref = "" if idx == 0 else "\\\\ &\\quad + "
            lines.append(f"{pref}\\frac{{{w.numerator}}}{{{w.denominator}}}\\Big({fmt_poly(q)}\\Big)^2")
        lines.append(",\\\\")
        lines.append("V_{\\mathrm{abs}} - (x^2+y^2+z^2) &= ")
        for idx, (w, q) in enumerate(s2):
            pref = "" if idx == 0 else "\\\\ &\\quad + "
            lines.append(f"{pref}\\frac{{{w.numerator}}}{{{w.denominator}}}\\Big({fmt_poly(q)}\\Big)^2")
        lines.append(".")
        lines.append("\\end{align*}")
        lines.append("")

    # 2. Time-averaged bounds
    lines.append("\\subsection{Time-Averaged Observable Certificates}")
    obs_tex = {"z": "z", "x2": "x^2", "z2": "z^2", "y2": "y^2", "x": "x", "y2_z2": "y^2+z^2"}
    for c in certs["time_avg"]:
        sys_label = "Lorenz-63" if c["system"] == "lorenz63" else "Lorenz-84"
        bn, bd = c["bound"]
        o_tex = obs_tex[c["observable"]]
        ineq = "\\le" if c["kind"] == "upper" else "\\ge"
        lines.append(f"\\paragraph{{{sys_label}: $\\overline{{{o_tex}}} {ineq} {fmt_q(bn, bd, True)}$ ($\\deg V = {c['deg_V']}$).}}")
        lines.append("\\begin{align*}")
        lines.append(f"V(x,y,z) &= {fmt_poly(c['V'], wrap_every=4)}.")
        lines.append("\\end{align*}")
        if len(c["basis"]) == 4:
            s = ldlt_to_scalar_terms(c["basis"], c["LD"]["L"], c["LD"]["D"])
            lhs = f"{fmt_q(bn, bd, True)} - ({o_tex}) - \\mathcal{{L}}_f V" if c["kind"] == "upper" else f"({o_tex}) - {fmt_q(bn, bd, True)} - \\mathcal{{L}}_f V"
            lines.append("\\begin{align*}")
            lines.append(f"{lhs} &= ")
            for idx, (w, q) in enumerate(s):
                pref = "" if idx == 0 else "\\\\ &\\quad + "
                lines.append(f"{pref}\\frac{{{w.numerator}}}{{{w.denominator}}}\\Big({fmt_poly(q)}\\Big)^2")
            lines.append(".")
            lines.append("\\end{align*}")
        else:
            q_den = 1
            for row in c["Q"]:
                for _, d in row:
                    q_den = lcm(q_den, d)
            b_tex = fmt_basis(c["basis"])
            lines.append(f"The residual polynomial equals $b(x)^\\top Q b(x)$ with $b(x) = {b_tex}$ and exact rational Gram matrix $Q = \\frac{{1}}{{{q_den}}}\\widetilde{{Q}}$:")
            lines.append("\\[\\resizebox{\\textwidth}{!}{$\\widetilde{Q} = \\begin{pmatrix}")
            for r_idx, row in enumerate(c["Q"]):
                entries = [str(n * (q_den // d)) for n, d in row]
                lines.append(" & ".join(entries) + (" \\\\" if r_idx < len(c["Q"]) - 1 else ""))
            lines.append("\\end{pmatrix}$}.\\]")
            d_min = min(Fraction(dn, dd) for dn, dd in c["LD"]["D"])
            lines.append(f"Exact Bareiss $LDL^\\top$ verifies all {len(c['basis'])} pivots $D_k > 0$ (minimum pivot $D_{{\\min}} \\approx {float(d_min):.4e}$).")
        lines.append("")

    # 3. Lyapunov bounds
    lines.append("\\subsection{Largest Lyapunov Exponent Certificates}")
    for c in certs["lyapunov"]:
        sys_label = "Lorenz-63" if c["system"] == "lorenz63" else "Lorenz-84"
        ln, ld_ = c["lambda"]
        lines.append(f"\\paragraph{{{sys_label}: $\\lambda_1 \\le {fmt_q(ln, ld_, True)}$.}}")
        lines.append("Exact symmetric quadratic-in-state metric $M(x,y,z) \\in \\mathbb{Q}[x,y,z]^{3\\times 3}$:")
        lines.append("\\begin{align*}")
        for a in range(3):
            for b in range(a, 3):
                key = f"{a},{b}"
                lines.append(f"M_{{{a+1}{b+1}}}(x,y,z) &= {fmt_poly(c['M'][key], wrap_every=4)},\\\\")
        lines[-1] = lines[-1][:-3] + "."
        lines.append("\\end{align*}")
        for label, q_key, ld_key, b_key in [
            ("$M(x) - I_3$", "QM", "LDM", "basisM"),
            ("multiplier $S_g(x)$", "Q2", "LD2", "basis2"),
            ("$2\\Lambda M - (J_f^\\top M + M J_f + \\mathcal{L}_f M) - g S_g$", "Q1", "LD1", "basis1"),
        ]:
            Qmat = c[q_key]
            N = len(Qmat)
            d_min = min(Fraction(dn, dd) for dn, dd in c[ld_key]["D"])
            q_den = 1
            for row in Qmat:
                for _, d in row:
                    q_den = lcm(q_den, d)
            b_tex = fmt_basis(c[b_key])
            if N <= 12:
                lines.append(f"For {label}, $b(x) = {b_tex}$ (tensor $\\mathbb{{R}}^3 \\otimes b(x)$ of dimension ${N}$), exact Gram matrix $Q = \\frac{{1}}{{{q_den}}}\\widetilde{{Q}}$ ($D_{{\\min}} \\approx {float(d_min):.4e}$):")
                lines.append("\\[\\resizebox{\\textwidth}{!}{$\\widetilde{Q} = \\begin{pmatrix}")
                for r_idx, row in enumerate(Qmat):
                    entries = [str(n * (q_den // d)) for n, d in row]
                    lines.append(" & ".join(entries) + (" \\\\" if r_idx < N - 1 else ""))
                lines.append("\\end{pmatrix}$}.\\]")
            else:
                lines.append(
                    "For " + label + f" ($N={N}$, tensor $\\mathbb{{R}}^3 \\otimes b(x)$ with $b(x) = " + b_tex
                    + f"$), the exact rational Gram matrix $Q_1 = \\frac{{1}}{{{q_den}}}\\widetilde{{Q}}_1$ has integer entries $\\widetilde{{Q}}_{{1,ij}}$ and all $30$ Bareiss $LDL^\\top$ pivots $D_k > 0$ ($D_{{\\min}} \\approx {float(d_min):.4e}$); its full $30\\times 30$ integer matrix and Bareiss factors are verified in \\texttt{{certificates/all\\_certs.json}}, \\texttt{{verifiers/rust\\_bareiss\\_verifier.rs}}, and \\texttt{{lean4/Certificates.lean}}. Diagonal entries of $\\widetilde{{Q}}_1$: "
                )
                diag = ", ".join(str(Qmat[i][i][0] * (q_den // Qmat[i][i][1])) for i in range(N))
                lines.append(f"\\texttt{{{diag}}}.")
        lines.append("")

    with open("appendix_certs.tex", "w") as f:
        f.write("\n".join(lines))
    print(f"Wrote appendix_certs.tex ({len(lines)} lines)")

if __name__ == "__main__":
    main()
