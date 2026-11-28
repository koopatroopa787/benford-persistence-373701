module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# MathDB #373701 — statements only (Benford persistence)

Definitions and statement constants for the project, with **no proofs**. `Challenge373701` imports
this module and nothing else. `Solution373701` discharges the same constants from the development.

## Fidelity to the source (Hyman, arXiv 2603.18243, Cor. 3.16 and Conj. 3.17)

* `pq θ` is the partial-quotient sequence of `θ`, computed by the Gauss map on `fract θ`:
  `x₀ = fract θ`, `a_{k+1} = ⌊1/x_k⌋`, `x_{k+1} = fract (1/x_k)`. Only `fract θ` matters, so
  `pq (log₁₀ b)` and `pq (fract (log₁₀ b))` agree for `k ≥ 1`, which is the source's own reduction.
  (`a₀` is never used: `qden a 0 = 1` and `qden` reads only `a 1, a 2, …`.)
* `Persistent N a` is copied verbatim from `Benford373701.Problem` (Cor. 3.16, `B-EQUI-PERS`,
  natural logarithm, `k ≥ 0` admitted). The paper's text leaves the log base unstated; the author's
  reference code (`classify_base`, github.com/machyman/hyman2026eight) uses the natural log, as we do.
* For rational `θ` the Gauss map hits `0`, every later quotient is `⌊1/0⌋ = 0`, and the
  base is not persistent. Among integer bases this happens only for powers of 10 (density zero),
  and among reals only on a null set. So it affects neither statement.
* `HasNatDensity S δ` is the ordinary natural density over `b ∈ [2, B]` with denominator `B − 1`,
  exactly the limit in Conj. 3.17.

## The statements

* `NoNaturalDensity` (the AI solution's Theorem 1): for each fixed `N ≥ 3` the persistent bases
  have **no** natural density. So Conjecture 3.17 fails as stated, for every sample depth.
* `MeasureUpper` (new): the persistent rotation numbers in `(0,1)` have Lebesgue measure at most
  `2 S(N) / (N ln N)`, where `S(N) = ∑_{q ≤ N} φ(q)/q`. Since `S(N) ≤ N`, this is `≤ 2 / ln N → 0`.
* `MeasureLower` (new): for `N ≥ 8` that measure is at least `2 S(N) / (N (ln N + 2))`.
  (`N ≥ 8` is where `ln N > 2`, which the disjointness argument needs.)

* `MeasureTendsToZero` (new): that measure tends to `0`.
* `MeasureAsymptotic` (new): `λ(S_N) · ln N → 12/π²`. It follows from the two bounds and
  `S(N)/N → 6/π²`, which is proved in the development from `∑ μ(d)/d² = 1/ζ(2)`.
* `LogDensityEq` (new, Theorem A): for every `N` the persistent bases have logarithmic density
  `λ(S_N)`.
* `OscillationLower` (new): the upper and lower natural densities differ by at least
  `(1 − 10^{−L₁}) (1 − λ(S_N))`, of order `1/(N ln N)`.
* `PowersInherit` (new): for a prime `p`, the share of persistent `θ` with `pθ` also persistent
  tends to `2/(p+1)`.
* `ConvergentEmpty` (new, short) and `BoundedNeverPersistent` (a two-line remark: `A q_k ≤ A N ≤ N ln N`).
-/

namespace Principia.MathDB.P373701

open MeasureTheory Filter Topology

/-- Continued-fraction denominators from partial quotients `a 1, a 2, …`
(`q₀ = 1`, `q₁ = a₁`, `q_{k+2} = a_{k+2} q_{k+1} + q_k`). Same as the development's `qden`. -/
def qden (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 1
  | (k + 2) => a (k + 2) * qden a (k + 1) + qden a k

/-- Hyman's Corollary 3.16 (`B-EQUI-PERS`): some convergent denominator `q_k ≤ N` is followed by
a partial quotient with `a_{k+1} q_k > N log N`. Same as the development's `Persistent`. -/
def Persistent (N : ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ k, qden a k ≤ N ∧ (N : ℝ) * Real.log N < ((a (k + 1) * qden a k : ℕ) : ℝ)

/-- Gauss-map orbit of `fract θ`: `x₀ = fract θ`, `x_{k+1} = fract (1 / x_k)`. -/
noncomputable def gaussOrbit (θ : ℝ) : ℕ → ℝ
  | 0 => Int.fract θ
  | (k + 1) => Int.fract (1 / gaussOrbit θ k)

/-- Partial quotients of `θ`: `a_{k+1} = ⌊1 / x_k⌋`. The value at `0` is a placeholder (`1`, so every quotient of an irrational is `≥ 1`) and is never read by `qden`. -/
noncomputable def pq (θ : ℝ) : ℕ → ℕ
  | 0 => 1
  | (k + 1) => ⌊1 / gaussOrbit θ k⌋₊

/-- Base `b` is persistent at sample depth `N` (continued fraction of `log₁₀ b`). -/
def PersistentBase (N b : ℕ) : Prop :=
  Persistent N (pq (Real.logb 10 b))

/-- Natural density over `b ∈ [2, B]`, with the source's denominator `B − 1`. -/
def HasNatDensity (S : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun B : ℕ => ((S ∩ Set.Icc 2 B).ncard : ℝ) / ((B : ℝ) - 1)) atTop (𝓝 δ)

/-- Persistent rotation numbers in `(0,1)` at sample depth `N`. -/
def persistentSet (N : ℕ) : Set ℝ :=
  {θ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ Persistent N (pq θ)}

/-- `S(N) = ∑_{q=1}^{N} φ(q)/q`. -/
noncomputable def totientSum (N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) / q

/-- **(i) Conjecture 3.17 fails.** For every fixed sample depth `N ≥ 3`, the persistent integer
bases have no natural density. In particular the proposed density `1/12` does not exist. -/
def NoNaturalDensity : Prop :=
  ∀ N : ℕ, 3 ≤ N → ¬ ∃ δ : ℝ, HasNatDensity {b | PersistentBase N b} δ

/-- **(ii-a) Upper bound (new).** `λ(persistent θ) ≤ 2 S(N) / (N ln N)`. -/
def MeasureUpper : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (volume (persistentSet N)).toReal ≤ 2 * totientSum N / ((N : ℝ) * Real.log N)

/-- **(ii-b) Lower bound (new).** For `N ≥ 8`, `λ(persistent θ) ≥ 2 S(N) / (N (ln N + 2))`. -/
def MeasureLower : Prop :=
  ∀ N : ℕ, 8 ≤ N →
    2 * totientSum N / ((N : ℝ) * (Real.log N + 2)) ≤ (volume (persistentSet N)).toReal

/-- **Corollary inside the statement surface:** the persistent measure tends to `0`. It follows
from `MeasureUpper` and `S(N) ≤ N`, and is stated separately so that it survives even if the
sharp constants are dropped. -/
def MeasureTendsToZero : Prop :=
  Tendsto (fun N : ℕ => (volume (persistentSet N)).toReal) atTop (𝓝 0)

/-- **(ii-c) The asymptotic law (new).** `λ(persistent θ) · ln N → 12/π²`, i.e.
`λ(S_N) ~ 12/(π² ln N)`. By Theorem A (`LogDensityEq` below), `λ(S_N)` is also the logarithmic
density of the persistent bases, so that density tends to `0`, not to `1/12`. -/
def MeasureAsymptotic : Prop :=
  Tendsto (fun N : ℕ => (volume (persistentSet N)).toReal * Real.log N) atTop
    (𝓝 (12 / Real.pi ^ 2))

/-- **(ii-d) Theorem A: logarithmic density (new).** For every depth `N`, the persistent bases have
logarithmic density equal to `λ(S_N)`:
`(∑_{2 ≤ b < B, b persistent} 1/b) / ln B → λ(S_N)`. Together with `MeasureAsymptotic` this says
the log-density of persistent bases is `~ 12/(π² ln N)`, so it tends to `0`, not to `1/12`. -/
def LogDensityEq : Prop :=
  ∀ N : ℕ, Tendsto (fun B : ℕ => (∑ b ∈ Finset.Ico 2 B,
      {b | PersistentBase N b}.indicator (fun b : ℕ => (1 : ℝ) / b) b) / Real.log B) atTop
    (𝓝 (volume (persistentSet N)).toReal)

/-- **(ii-e) How far the natural density fails (new).** Write `r(B)` for the share of persistent
bases in `[2, B]` (denominator `B − 1`, as in `HasNatDensity`), `F = ⌊N ln N⌋` and
`L₁ = 1/(F+1) + 1/(F+2)`. For every `ε > 0` and every `B₀` there are `B, B' ≥ B₀` with
`r(B') − r(B) ≥ (1 − 10^{−L₁}) (1 − λ(S_N)) − ε`; that is, the upper natural density exceeds the lower
one by at least `(1 − 10^{−L₁}) (1 − λ(S_N)) ~ ln 10 · 2 / (N ln N)`. -/
def OscillationLower : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ ε : ℝ, 0 < ε → ∀ B₀ : ℕ, ∃ B B' : ℕ, B₀ ≤ B ∧ B₀ ≤ B' ∧
    (1 - (10 : ℝ) ^ (-(1 / ((⌊(N : ℝ) * Real.log N⌋₊ : ℝ) + 1) +
        1 / ((⌊(N : ℝ) * Real.log N⌋₊ : ℝ) + 2)))) * (1 - (volume (persistentSet N)).toReal) - ε ≤
      (({b | PersistentBase N b} ∩ Set.Icc 2 B').ncard : ℝ) / ((B' : ℝ) - 1) -
        (({b | PersistentBase N b} ∩ Set.Icc 2 B).ncard : ℝ) / ((B : ℝ) - 1)

/-- Hyman's Cor. 3.16 **convergent** criterion (`B-EQUI-CONV`):
`max_{k : q_k ≤ N} a_{k+1} q_k < N / log N`. -/
def ConvCriterion (N : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ k, qden a k ≤ N → ((a (k + 1) * qden a k : ℕ) : ℝ) < N / Real.log N

/-- **(iii) The convergent class is empty (new).** For `N ≥ 8` no irrational rotation number meets
the CONV criterion, because `a_{k+1} q_k > N/2` at the last `q_k ≤ N`. So every base (other than the
powers of 10) is transitional or persistent, and Thm 3.13(a)'s hypothesis `ℛ < 1/log N` never
holds. -/
def ConvergentEmpty : Prop :=
  ∀ N : ℕ, 8 ≤ N → ∀ θ : ℝ, Irrational θ → ¬ ConvCriterion N (pq θ)

/-- **(iv) Bounded quotients are never persistent (new).** If every partial quotient of `θ` is at
most `A` and `A ≤ log N`, then `θ` is not persistent at depth `N` (e.g. the golden ratio, `A = 1`,
for `N ≥ 3`). -/
def BoundedNeverPersistent : Prop :=
  ∀ (N A : ℕ) (θ : ℝ), (∀ i, pq θ i ≤ A) → (A : ℝ) ≤ Real.log N → ¬ Persistent N (pq θ)

/-- **(ii-f) Powers inherit persistence (new).** Fix a prime `p`. Among the persistent rotation
numbers, the share whose `p`-th multiple is also persistent tends to `2/(p+1)` (`b ↦ b^p` multiplies
`log₁₀ b` by `p`): two thirds for squares, a half for cubes, although `λ(S_N) → 0`. -/
def PowersInherit : Prop :=
  ∀ p : ℕ, p.Prime → Tendsto (fun N : ℕ =>
    (volume {θ | θ ∈ persistentSet N ∧ Persistent N (pq (p * θ))}).toReal /
      (volume (persistentSet N)).toReal) atTop (𝓝 (2 / ((p : ℝ) + 1)))

end Principia.MathDB.P373701
