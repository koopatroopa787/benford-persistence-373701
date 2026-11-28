module

public import Benford373701.Statements

public section

/-!
# MathDB #373701: advertised statements

The audit surface. The definitions (`Persistent`, `pq`, `PersistentBase`, `HasNatDensity`,
`persistentSet`, `totientSum`, ...) and the ten statement constants live in
`Benford373701.Statements`, which contains no proofs; its header records every modelling choice
against Hyman (arXiv 2603.18243, Cor. 3.16 and Conj. 3.17). Each theorem below is `sorry`.
-/

namespace MathDB373701

open Principia.MathDB.P373701

/-- Conjecture 3.17 fails: for every fixed depth `N ≥ 3` the persistent bases have no natural
density (the AI solution's Theorem 1). -/
theorem no_natural_density : NoNaturalDensity := by sorry

/-- `λ(E_N) ≤ 2 S(N) / (N ln N)`, `S(N) = ∑_{q ≤ N} φ(q)/q`. -/
theorem measure_upper : MeasureUpper := by sorry

/-- For `N ≥ 8`, `λ(E_N) ≥ 2 S(N) / (N (ln N + 2))`. -/
theorem measure_lower : MeasureLower := by sorry

/-- `λ(E_N) → 0`. -/
theorem measure_tendsto_zero : MeasureTendsToZero := by sorry

/-- `λ(E_N) · ln N → 12/π²`. -/
theorem measure_asymptotic : MeasureAsymptotic := by sorry

/-- For `N ≥ 8` no irrational meets Hyman's Cor. 3.16 convergent criterion. -/
theorem convergent_empty : ConvergentEmpty := by sorry

/-- Partial quotients all `≤ A ≤ ln N` imply not persistent. -/
theorem bounded_never_persistent : BoundedNeverPersistent := by sorry

/-- Theorem A: the persistent bases have logarithmic density `λ(E_N)`, for every `N`. -/
theorem log_density_eq : LogDensityEq := by sorry

/-- The natural density fails by at least `(1 − 10^{−L₁})(1 − λ(E_N))`, `L₁ = 1/(F+1) + 1/(F+2)`,
`F = ⌊N ln N⌋`: upper minus lower natural density, stated with an `ε` and a tail. -/
theorem oscillation_lower : OscillationLower := by sorry

/-- For a prime `p`, the share of persistent rotation numbers whose `p`-th multiple is persistent
tends to `2/(p+1)`. -/
theorem powers_inherit : PowersInherit := by sorry

end MathDB373701
