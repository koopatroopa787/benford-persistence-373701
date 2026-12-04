# Benford persistence (MathDB 373701): Lean formalization

Lean 4 / Mathlib formalization for the Principia Math project
[MathDB 373701](https://principia-math.com/projects/ec82fadda62e9dd0b8098dd8fcb2943d), by Kanishk Sachan and Akshita.

The accompanying paper is [paper/benford-persistence-373701.pdf](paper/benford-persistence-373701.pdf). The exposition and applications pages are at
<https://koopatroopa787.github.io/benford-persistence-373701/> (sources in `docs/`), with PDF copies at
[docs/exposition.pdf](docs/exposition.pdf) and [docs/applications.pdf](docs/applications.pdf).

Hyman (arXiv 2603.18243, Cor. 3.16 and Conj. 3.17) conjectured that the integer bases whose Benford
sequences persist have natural density 1/12. Ten statements are proved here:

| Statement | Content |
|---|---|
| `NoNaturalDensity` | For every fixed depth N ≥ 3 the persistent bases have no natural density (the Principia harness solution's Theorem 1) |
| `MeasureUpper`, `MeasureLower` | 2S(N)/(N(ln N+2)) ≤ λ(E_N) ≤ 2S(N)/(N ln N), with S(N) = Σ_{q≤N} φ(q)/q (lower bound for N ≥ 8) |
| `MeasureTendsToZero`, `MeasureAsymptotic` | λ(E_N) → 0 and λ(E_N) · ln N → 12/π² |
| `LogDensityEq` | The persistent bases have logarithmic density λ(E_N), for every N |
| `OscillationLower` | Upper minus lower natural density ≥ (1 − 10^(−L₁))(1 − λ(E_N)), of order 1/(N ln N) |
| `PowersInherit` | For a prime p, the share of persistent θ with pθ also persistent tends to 2/(p+1) |
| `ConvergentEmpty` | Hyman's "convergent" class is empty for N ≥ 8 |
| `BoundedNeverPersistent` | Partial quotients bounded by A ≤ ln N exclude persistence |

## Layout

- `Benford373701/Statements.lean`: definitions and the ten statement constants, with no proofs. Its
  header records each modelling choice against Hyman's text.
- `Challenge.lean`: the ten theorems with `sorry`, the surface to audit.
- `Solution.lean`: the same theorems, each assigned its proof from `Benford373701/`.
- `comparator.json`: Comparator checks that `Solution` proves exactly the `Challenge` statements,
  with axioms limited to `propext`, `Quot.sound` and `Classical.choice`, under the Lean kernel and
  the independent kernels NanoDa and con-ron.
- `formalization.yaml`: provenance, authorship, automation and fidelity notes.

Build with `lake build`; run the comparator with `./scripts/verify-comparator.sh`. Derived from the
[PrincipiaTemplate](https://github.com/PrincipiaMathOrg/PrincipiaTemplate). Apache-2.0.
