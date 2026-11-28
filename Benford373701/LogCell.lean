module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Group.Indicator

@[expose] public section

/-!
# Logarithmic density of one interval of `fract (log₁₀ b)`

For `0 ≤ α ≤ β ≤ 1`, the bases `b` with `fract (log₁₀ b) ∈ [α, β)` have logarithmic density
`β − α`. In decade `m` the weighted count is `∑_{⌈10^{m+α}⌉ ≤ b < ⌈10^{m+β}⌉} 1/b`, which tends to
`(β − α) ln 10` (harmonic sums minus `log` converge). A Cesàro mean and monotonicity in `B` then
give the limit.
-/

namespace Principia.MathDB.P373701

open Filter Topology Finset

/-- `∑_{b < B, b ∈ S} 1/b`. -/
noncomputable def logSum (S : Set ℕ) (B : ℕ) : ℝ :=
  ∑ b ∈ range B, S.indicator (fun b : ℕ => (1 : ℝ) / b) b

theorem logSum_term_nonneg (S : Set ℕ) (b : ℕ) :
    0 ≤ S.indicator (fun b : ℕ => (1 : ℝ) / b) b :=
  Set.indicator_nonneg (fun b _ => by positivity) b

theorem logSum_mono (S : Set ℕ) : Monotone (logSum S) := by
  intro B C h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun b _ _ => logSum_term_nonneg S b)

/-- Bases whose `fract (log₁₀ b)` lies in `[α, β)`. -/
def cellSet (α β : ℝ) : Set ℕ := {b | Int.fract (Real.logb 10 b) ∈ Set.Ico α β}

/-- `∑_{b<n} 1/b − ln n → γ`. -/
theorem harm_sub_log :
    Tendsto (fun n : ℕ => (∑ b ∈ range n, (1 : ℝ) / b) - Real.log n) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have key : ∀ n : ℕ, Real.eulerMascheroniSeq n =
      (∑ b ∈ range (n + 1), (1 : ℝ) / b) - Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n
    rw [Finset.sum_range_succ', Real.eulerMascheroniSeq, harmonic]
    push_cast
    simp [one_div]
  exact (tendsto_add_atTop_iff_nat 1).1 (Real.tendsto_eulerMascheroniSeq.congr key)

theorem log_ceil_sub_log {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun m => Real.log (⌈x m⌉₊ : ℝ) - Real.log (x m)) atTop (𝓝 0) := by
  have hup := (Real.tendsto_log_comp_add_sub_log 1).comp hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hx.eventually_ge_atTop 1] with m hm
    have : Real.log (x m) ≤ Real.log (⌈x m⌉₊ : ℝ) :=
      Real.log_le_log (by linarith) (Nat.le_ceil _)
    linarith
  · filter_upwards [hx.eventually_ge_atTop 1] with m hm
    have hc : (⌈x m⌉₊ : ℝ) ≤ x m + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hc0 : (0 : ℝ) < ⌈x m⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil (x m))
    have := Real.log_le_log hc0 hc
    simp only [Function.comp]
    linarith

/-- The decade-`m` weighted count of a cell is a harmonic block. -/
theorem decade_eq {α β : ℝ} (h0 : 0 ≤ α) (_hαβ : α ≤ β) (h1 : β ≤ 1) (m : ℕ) :
    ∑ b ∈ Ico (10 ^ m) (10 ^ (m + 1)), (cellSet α β).indicator (fun b : ℕ => (1 : ℝ) / b) b =
      ∑ b ∈ Ico ⌈(10 : ℝ) ^ ((m : ℝ) + α)⌉₊ ⌈(10 : ℝ) ^ ((m : ℝ) + β)⌉₊, (1 : ℝ) / b := by
  classical
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Ico, cellSet, Set.mem_Ico]
  have hpm : (10 : ℝ) ^ (m : ℝ) = ((10 ^ m : ℕ) : ℝ) := by push_cast; exact Real.rpow_natCast 10 m
  have hpm1 : (10 : ℝ) ^ ((m : ℝ) + 1) = ((10 ^ (m + 1) : ℕ) : ℝ) := by
    push_cast; rw [← Real.rpow_natCast]; push_cast; rfl
  constructor
  · rintro ⟨⟨hb1, hb2⟩, hα, hβ⟩
    have hbR : (0 : ℝ) < b := by
      have : 0 < 10 ^ m := by positivity
      exact_mod_cast lt_of_lt_of_le this hb1
    have l1 : (m : ℝ) ≤ Real.logb 10 b := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hbR, hpm]; exact_mod_cast hb1
    have l2 : Real.logb 10 b < m + 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hbR, hpm1]; exact_mod_cast hb2
    have hfl : ⌊Real.logb 10 b⌋ = m := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨l1, l2⟩
    have hfr : Int.fract (Real.logb 10 b) = Real.logb 10 b - m := by
      rw [Int.fract, hfl]; push_cast; ring
    rw [hfr] at hα hβ
    constructor
    · rw [Nat.ceil_le, ← Real.le_logb_iff_rpow_le (by norm_num) hbR]; linarith
    · rw [Nat.lt_ceil, ← Real.logb_lt_iff_lt_rpow (by norm_num) hbR]; linarith
  · rintro ⟨hb1, hb2⟩
    rw [Nat.ceil_le] at hb1
    rw [Nat.lt_ceil] at hb2
    have hlo : (10 : ℝ) ^ (m : ℝ) ≤ b :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hb1
    have hhi : (b : ℝ) < 10 ^ ((m : ℝ) + 1) :=
      lt_of_lt_of_le hb2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hbR : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hlo
    have l1 : (m : ℝ) + α ≤ Real.logb 10 b := (Real.le_logb_iff_rpow_le (by norm_num) hbR).2 hb1
    have l2 : Real.logb 10 b < m + β := (Real.logb_lt_iff_lt_rpow (by norm_num) hbR).2 hb2
    have hfl : ⌊Real.logb 10 b⌋ = m := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract (Real.logb 10 b) = Real.logb 10 b - m := by
      rw [Int.fract, hfl]; push_cast; ring
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hpm] at hlo; exact_mod_cast hlo
    · rw [hpm1] at hhi; exact_mod_cast hhi
    · rw [hfr]; linarith
    · rw [hfr]; linarith

theorem rpow_tendsto (c : ℝ) :
    Tendsto (fun m : ℕ => (10 : ℝ) ^ ((m : ℝ) + c)) atTop atTop := by
  have h : Tendsto (fun m : ℕ => (m : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop_of_base_gt_one 10 (by norm_num)).comp h

/-- The decade-`m` weighted count of a cell tends to `(β − α) ln 10`. -/
theorem decade_tendsto {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α ≤ β) (h1 : β ≤ 1) :
    Tendsto (fun m : ℕ => ∑ b ∈ Ico (10 ^ m) (10 ^ (m + 1)),
      (cellSet α β).indicator (fun b : ℕ => (1 : ℝ) / b) b) atTop
      (𝓝 ((β - α) * Real.log 10)) := by
  set x : ℕ → ℝ := fun m => (10 : ℝ) ^ ((m : ℝ) + α)
  set y : ℕ → ℝ := fun m => (10 : ℝ) ^ ((m : ℝ) + β)
  have hx : Tendsto x atTop atTop := rpow_tendsto α
  have hy : Tendsto y atTop atTop := rpow_tendsto β
  have hxc : Tendsto (fun m => ⌈x m⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp hx
  have hyc : Tendsto (fun m => ⌈y m⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp hy
  set g : ℕ → ℝ := fun n => (∑ b ∈ range n, (1 : ℝ) / b) - Real.log n
  have hg := harm_sub_log
  have hxy : ∀ m, ⌈x m⌉₊ ≤ ⌈y m⌉₊ := fun m =>
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hlog : ∀ m, Real.log (y m) - Real.log (x m) = (β - α) * Real.log 10 := by
    intro m
    simp only [x, y]
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
    ring
  have heq : ∀ m, ∑ b ∈ Ico (10 ^ m) (10 ^ (m + 1)),
      (cellSet α β).indicator (fun b : ℕ => (1 : ℝ) / b) b =
      (g ⌈y m⌉₊ - g ⌈x m⌉₊) + (Real.log (⌈y m⌉₊ : ℝ) - Real.log (y m))
        - (Real.log (⌈x m⌉₊ : ℝ) - Real.log (x m)) + (β - α) * Real.log 10 := by
    intro m
    rw [decade_eq h0 hαβ h1 m, Finset.sum_Ico_eq_sub _ (hxy m), ← hlog m]
    simp only [g]
    ring
  simp_rw [heq]
  have hgg : Tendsto (fun m => g ⌈y m⌉₊ - g ⌈x m⌉₊) atTop (𝓝 0) := by
    have := (hg.comp hyc).sub (hg.comp hxc)
    rw [sub_self] at this
    exact this
  have := ((hgg.add (log_ceil_sub_log hy)).sub (log_ceil_sub_log hx)).add_const
    ((β - α) * Real.log 10)
  simpa using this

/-- `logSum S (10^M) = ∑_{m<M} D_m` (the `b = 0` term is `1/0 = 0`). -/
theorem logSum_pow (S : Set ℕ) (M : ℕ) :
    logSum S (10 ^ M) = S.indicator (fun b : ℕ => (1 : ℝ) / b) 0 +
      ∑ m ∈ range M, ∑ b ∈ Ico (10 ^ m) (10 ^ (m + 1)),
        S.indicator (fun b : ℕ => (1 : ℝ) / b) b := by
  induction M with
  | zero => simp [logSum]
  | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, logSum, logSum,
        Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))]

theorem logb10_bounds {B : ℕ} (hB : 1 ≤ B) :
    (Nat.log 10 B : ℝ) * Real.log 10 ≤ Real.log B ∧
      Real.log B < ((Nat.log 10 B : ℝ) + 1) * Real.log 10 := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : 10 ^ Nat.log 10 B ≤ B := Nat.pow_log_le_self 10 (by omega)
  have h2 : B < 10 ^ (Nat.log 10 B + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
  constructor
  · have : Real.log ((10 ^ Nat.log 10 B : ℕ) : ℝ) ≤ Real.log B :=
      Real.log_le_log (by positivity) (by exact_mod_cast h1)
    simpa [Real.log_pow] using this
  · have : Real.log B < Real.log ((10 ^ (Nat.log 10 B + 1) : ℕ) : ℝ) :=
      Real.log_lt_log hBR (by exact_mod_cast h2)
    simpa [Real.log_pow] using this

/-- General principle: if the decade blocks `D_m → c`, then `logSum S B / ln B → c / ln 10`. -/
theorem logSum_tendsto_of_decades (S : Set ℕ) {c : ℝ}
    (hD : Tendsto (fun m : ℕ => ∑ b ∈ Ico (10 ^ m) (10 ^ (m + 1)),
      S.indicator (fun b : ℕ => (1 : ℝ) / b) b) atTop (𝓝 c)) :
    Tendsto (fun B : ℕ => logSum S B / Real.log B) atTop (𝓝 (c / Real.log 10)) := by
  set D : ℕ → ℝ := fun m => ∑ b ∈ Ico (10 ^ m) (10 ^ (m + 1)),
      S.indicator (fun b : ℕ => (1 : ℝ) / b) b
  have hL10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  -- T M / M → c
  have hces := hD.cesaro
  have hT : ∀ M, logSum S (10 ^ M) = ∑ m ∈ range M, D m := by
    intro M
    have h0 : S.indicator (fun b : ℕ => (1 : ℝ) / b) 0 = 0 := by simp
    rw [logSum_pow, h0, zero_add]
  -- lower and upper sequences in M
  have hlowM : Tendsto (fun M : ℕ => logSum S (10 ^ M) / (((M : ℝ) + 1) * Real.log 10)) atTop
      (𝓝 (c / Real.log 10)) := by
    have hr : Tendsto (fun M : ℕ => (M : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have := (hces.mul hr).div_const (Real.log 10)
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    rw [hT]
    field_simp
  have hupM : Tendsto (fun M : ℕ => logSum S (10 ^ (M + 1)) / ((M : ℝ) * Real.log 10)) atTop
      (𝓝 (c / Real.log 10)) := by
    have hr : Tendsto (fun M : ℕ => ((M : ℝ) + 1) / (M : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
      rw [inv_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [inv_div]
    have hc1 := (tendsto_add_atTop_iff_nat 1).2 hces
    have := (hc1.mul hr).div_const (Real.log 10)
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    rw [hT]
    push_cast
    field_simp
  have hlog : Tendsto (fun B : ℕ => Nat.log 10 B) atTop atTop :=
    tendsto_atTop_atTop.2 fun k => ⟨10 ^ k, fun B hB => Nat.le_log_of_pow_le (by norm_num) hB⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlowM.comp hlog) (hupM.comp hlog) ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with B hB
    obtain ⟨l1, l2⟩ := logb10_bounds (by omega : 1 ≤ B)
    have hS0 : 0 ≤ logSum S (10 ^ Nat.log 10 B) :=
      Finset.sum_nonneg fun b _ => logSum_term_nonneg S b
    have hmono : logSum S (10 ^ Nat.log 10 B) ≤ logSum S B :=
      logSum_mono S (Nat.pow_log_le_self 10 (by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
    simp only [Function.comp]
    rw [div_le_div_iff₀ (by positivity) hlB]
    nlinarith
  · filter_upwards [eventually_ge_atTop 10] with B hB
    obtain ⟨l1, l2⟩ := logb10_bounds (by omega : 1 ≤ B)
    have hM1 : 1 ≤ Nat.log 10 B := Nat.le_log_of_pow_le (by norm_num) (by simpa using hB)
    have hmono : logSum S B ≤ logSum S (10 ^ (Nat.log 10 B + 1)) :=
      logSum_mono S (Nat.lt_pow_succ_log_self (by norm_num) B).le
    have hS0 : 0 ≤ logSum S B := Finset.sum_nonneg fun b _ => logSum_term_nonneg S b
    have hM1R : (1 : ℝ) ≤ Nat.log 10 B := by exact_mod_cast hM1
    have hlB : 0 < Real.log B := lt_of_lt_of_le (by positivity) l1
    simp only [Function.comp]
    rw [div_le_div_iff₀ hlB (by positivity)]
    nlinarith

/-- **Cell theorem.** For `0 ≤ α ≤ β ≤ 1`, `logSum (cellSet α β) B / ln B → β − α`. -/
theorem cell_logDensity {α β : ℝ} (h0 : 0 ≤ α) (hαβ : α ≤ β) (h1 : β ≤ 1) :
    Tendsto (fun B : ℕ => logSum (cellSet α β) B / Real.log B) atTop (𝓝 (β - α)) := by
  have := logSum_tendsto_of_decades (cellSet α β) (decade_tendsto h0 hαβ h1)
  rwa [mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne', mul_one] at this

end Principia.MathDB.P373701
