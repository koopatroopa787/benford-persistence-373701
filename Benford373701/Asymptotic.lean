module

public import Benford373701.Lower
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# Module C: `S(N)/N → 6/π²`, hence `λ(S_N) · log N → 12/π²`

* `∑ μ(d)/d² = 1/ζ(2) = 6/π²` (Mathlib: `L ζ · L μ = 1`, `ζ(2) = π²/6`).
* `φ(n)/n = ∑_{d ∣ n} μ(d)/d` (Möbius inversion of `∑_{d ∣ n} φ(d) = n`).
* `S(N) = ∑_{d ≤ N} μ(d)/d · ⌊N/d⌋`, and `|S(N)/N − ∑_{d ≤ N} μ(d)/d²| ≤ H_N / N ≤ (1 + log N)/N`.
* Squeeze the sandwich bounds.
-/

namespace Principia.MathDB.P373701

open MeasureTheory Filter Topology Finset ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.Moebius

/-! ### `∑ μ(d)/d² = 6/π²` -/

theorem L_moebius_two : LSeries (↗μ) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [eq_div_iff (pow_ne_zero 2 hpi)]
  linear_combination 6 * h

theorem hasSum_moebius_div_sq :
    HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := (LSeriesSummable_moebius_iff.2 hs).hasSum
  change HasSum _ (LSeries ↗μ 2) at h
  rw [L_moebius_two] at h
  rw [← Complex.hasSum_ofReal]
  convert h using 1
  · funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]; push_cast; rw [Complex.cpow_ofNat]
  · push_cast; ring

/-! ### `S(N) = ∑_{d ≤ N} μ(d)/d · ⌊N/d⌋` -/

theorem totient_div_eq (n : ℕ) (hn : 0 < n) :
    (Nat.totient n : ℝ) / n = ∑ d ∈ n.divisors, (μ d : ℝ) / d := by
  have hinv := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun n => (Nat.totient n : ℝ))
    (g := fun n => (n : ℝ))).1 (fun n _ => by exact_mod_cast Nat.sum_totient n) n hn
  rw [← hinv, Finset.sum_div]
  have := Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℝ) * (y : ℝ) / n) (n := n)
  rw [this]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_div hdn hd0.ne']
  field_simp

theorem totientSum_eq (N : ℕ) :
    totientSum N = ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * ((N / d : ℕ) : ℝ) := by
  unfold totientSum
  rw [Finset.sum_congr rfl fun n hn => totient_div_eq n (Finset.mem_Icc.1 hn).1]
  rw [Finset.sum_comm' (t' := Icc 1 N) (s' := fun d => (Icc 1 N).filter (d ∣ ·))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hI : Icc 1 N = Ioc 0 N := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
  · intro n d
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdn, hn0⟩
      exact ⟨⟨⟨h1, h2⟩, hdn⟩, Nat.pos_of_dvd_of_pos hdn (by omega),
        (Nat.le_of_dvd (by omega) hdn).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdn⟩, -, -⟩
      exact ⟨⟨h1, h2⟩, hdn, by omega⟩

/-! ### `S(N)/N → 6/π²` -/

theorem term_err (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    |(μ d : ℝ) / d * ((N / d : ℕ) : ℝ) / N - (μ d : ℝ) / (d : ℝ) ^ 2| ≤ 1 / d * (1 / N) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set u : ℝ := ((N / d : ℕ) : ℝ) with hu
  have hle : u ≤ (N : ℝ) / d := Nat.cast_div_le
  have hge : (N : ℝ) / d - 1 < u := by
    have hdm := Nat.div_add_mod N d
    have hlt := Nat.mod_lt N (by omega : d > 0)
    have hcast : (N : ℝ) = d * u + ((N % d : ℕ) : ℝ) := by rw [hu]; exact_mod_cast hdm.symm
    have hlt' : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast hlt
    rw [div_sub_one hdR.ne', div_lt_iff₀ hdR]
    linarith
  have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have e : (μ d : ℝ) / d * u / N - (μ d : ℝ) / (d : ℝ) ^ 2 = (μ d : ℝ) / d * ((u - N / d) / N) := by
    field_simp
  rw [e, abs_mul, abs_div, abs_of_pos hdR]
  have h2 : |(u - N / d) / N| ≤ 1 / N := by
    rw [abs_div, abs_of_pos hNR]
    apply div_le_div_of_nonneg_right _ hNR.le
    rw [abs_le]; constructor <;> linarith
  calc |(μ d : ℝ)| / d * |(u - N / d) / N| ≤ 1 / d * (1 / N) := by
        gcongr
    _ = _ := rfl

theorem totientSum_div_tendsto :
    Tendsto (fun N : ℕ => totientSum N / N) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  set f : ℕ → ℝ := fun d => (μ d : ℝ) / (d : ℝ) ^ 2 with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have e : ∀ N, ∑ d ∈ Icc 1 N, f d = ∑ d ∈ range (N + 1), f d := by
    intro N
    induction N with
    | zero => simp [hf0]
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (n + 1)]
  have hP : Tendsto (fun N => ∑ d ∈ Icc 1 N, f d) atTop (𝓝 (6 / Real.pi ^ 2)) := by
    simp_rw [e]
    exact hasSum_moebius_div_sq.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hE : Tendsto (fun N : ℕ => (1 + Real.log N) / N) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun N => ?_
    simp only [Function.comp_apply, pow_one, one_mul, add_zero]
    ring
  have hdiff : Tendsto (fun N : ℕ => totientSum N / N - ∑ d ∈ Icc 1 N, f d) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs, totientSum_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Icc 1 N, ((μ d : ℝ) / d * ((N / d : ℕ) : ℝ) / N - f d)|
        ≤ ∑ d ∈ Icc 1 N, |(μ d : ℝ) / d * ((N / d : ℕ) : ℝ) / N - f d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 N, 1 / (d : ℝ) * (1 / N) :=
          Finset.sum_le_sum fun d hd => term_err N d hN (Finset.mem_Icc.1 hd).1
      _ = (harmonic N : ℝ) / N := by
          rw [← Finset.sum_mul, harmonic_eq_sum_Icc]; push_cast
          simp only [one_div]; ring
      _ ≤ (1 + Real.log N) / N := by
          gcongr; exact harmonic_le_one_add_log N
  have := hP.add hdiff
  rw [add_zero] at this
  exact this.congr fun N => by ring

/-! ### The asymptotic -/

theorem measure_asymptotic_aux :
    Tendsto (fun N : ℕ => (volume (persistentSet N)).toReal * Real.log N) atTop
      (𝓝 (12 / Real.pi ^ 2)) := by
  have hS := totientSum_div_tendsto
  have hup : Tendsto (fun N : ℕ => 2 * (totientSum N / N)) atTop (𝓝 (12 / Real.pi ^ 2)) := by
    have := hS.const_mul 2
    convert this using 2; ring
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N : ℕ => Real.log N / (Real.log N + 2)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun N : ℕ => 2 / (Real.log N + 2)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 2 hlog).const_div_atTop 2
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with N hN
    field_simp; ring
  have hlow : Tendsto (fun N : ℕ => 2 * (totientSum N / N) * (Real.log N / (Real.log N + 2)))
      atTop (𝓝 (12 / Real.pi ^ 2)) := by
    have := hup.mul hratio
    rwa [mul_one] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 8] with N hN
    have hl := two_le_log hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h := measure_lower_proof N hN
    calc 2 * (totientSum N / N) * (Real.log N / (Real.log N + 2))
        = 2 * totientSum N / ((N : ℝ) * (Real.log N + 2)) * Real.log N := by
          field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h := measure_upper_proof N hN
    calc (volume (persistentSet N)).toReal * Real.log N
        ≤ 2 * totientSum N / ((N : ℝ) * Real.log N) * Real.log N := by gcongr
      _ = 2 * (totientSum N / N) := by field_simp

/-- **The asymptotic law**, against the statement constant. -/
theorem measure_asymptotic_proof : MeasureAsymptotic := measure_asymptotic_aux

end Principia.MathDB.P373701
