# Formal Sum-of-Squares Certificates for Chaotic Flows (Lorenz-63 & Lorenz-84)

Machine-checked exact rational Sum-of-Squares (SOS) certificates for global absorbing ellipsoids, time-averaged observables, and largest Lyapunov exponent upper bounds on the Lorenz-63 ($\sigma=10, \rho=28, \beta=8/3$) and Lorenz-84 ($a=1/4, b=4, F=8, G=1$) systems.

## Repository Layout

- `main.tex` / `main.pdf`: aiXiv preprint (`nlin.CD`, cross-listed `math-ph`) with explicit rational auxiliary functions and SOS certificates.
- `aixiv.json`: Submission manifest for `aixiv publish`.
- `certificates/all_certs.json`: All 13 Clarabel-derived exact rational SOS certificates and Bareiss $LDL^\top$ factorizations.
- `verifiers/rust_bareiss_verifier.rs`: Standalone zero-float (`f32`/`f64`-free, `unsafe`-free) arbitrary-precision Rust verifier and negative tamper tests.
- `lean4/Statements.lean`: Rational polynomial specifications, Lie derivatives, and the 13 universal theorem statements (`stmt_*`).
- `lean4/Certificates.lean`: Denominator-cleared exact integer SOS witnesses.
- `lean4/Proofs.lean`: Soundness bridge (`PTree` binary-tree reduction) and pure-kernel `by decide` proofs (zero `native_decide`, zero `sorry`, zero `unsafe`, standard axioms only).
- `scripts/`: Reproducible Python generators (`generate_certificates.py`, `gen_lean_certs.py`, `gen_latex_appendix.py`).

## Verification Instructions

### 1. Zero-Float Rust Bareiss Verifier
```bash
mkdir -p /tmp/rust_bin
rustc -C opt-level=3 -D warnings -o /tmp/rust_bin/rust_bareiss_verifier verifiers/rust_bareiss_verifier.rs
rustc --test -D warnings -o /tmp/rust_bin/rust_bareiss_verifier_test verifiers/rust_bareiss_verifier.rs
/tmp/rust_bin/rust_bareiss_verifier certificates/all_certs.json
/tmp/rust_bin/rust_bareiss_verifier_test
```

### 2. Pure-Kernel Lean 4.36.0 Verification
```bash
cd lean4
LEAN_PATH=. lean -o Statements.olean Statements.lean
LEAN_PATH=. lean -o Certificates.olean Certificates.lean
LEAN_PATH=. lean -o Proofs.olean Proofs.lean
LEAN_PATH=. leanchecker Proofs
```

### 3. LaTeX Preprint
```bash
pdflatex main.tex
pdflatex main.tex
```

## Publishing to aiXiv with GitHub Repository Link
After pushing this directory to a public GitHub repository, link it at a fixed commit via:
```bash
aixiv publish --repo https://github.com/<USER>/<REPO>
```
