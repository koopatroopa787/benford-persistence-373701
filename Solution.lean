module

public import Benford373701

public section

/-!
# MathDB #373701: proved solution

The same ten declarations as `Challenge.lean`, each discharged by term assignment from the
development in `Benford373701/`. Comparator checks that the statements match and that only the
permitted axioms are used.
-/

namespace MathDB373701

open Principia.MathDB.P373701

theorem no_natural_density : NoNaturalDensity := no_natural_density_proof

theorem measure_upper : MeasureUpper := measure_upper_proof

theorem measure_lower : MeasureLower := measure_lower_proof

theorem measure_tendsto_zero : MeasureTendsToZero := measure_tendsto_zero_proof

theorem measure_asymptotic : MeasureAsymptotic := measure_asymptotic_proof

theorem convergent_empty : ConvergentEmpty := convergent_empty_proof

theorem bounded_never_persistent : BoundedNeverPersistent := bounded_never_persistent_proof

theorem log_density_eq : LogDensityEq := log_density_eq_proof

theorem oscillation_lower : OscillationLower := oscillation_lower_proof

theorem powers_inherit : PowersInherit := powers_inherit_proof

end MathDB373701
