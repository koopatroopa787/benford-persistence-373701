module

public import Benford373701.Bridge
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Module B, part 1: the upper bound `λ(S_N) ≤ 2 S(N) / (N log N)` and `λ(S_N) → 0`

Cover the persistent set by the rationals (a null set) and, for each `1 ≤ q ≤ N`, the intervals of
radius `1/(q N log N)` around the reduced fractions `p/q ∈ [0,1]`. There are `φ(q)` of them for
`q ≥ 2`, and two half-intervals for `q = 1`.
-/

namespace Principia.MathDB.P373701

open MeasureTheory Filter Topology Finset

/-- Intervals of radius `1/(q X)` around the reduced fractions `p/q ∈ [0,1]`, inside `(0,1)`. -/
def nbhd (X : ℝ) (q : ℕ) : Set ℝ :=
  {θ | θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ p : ℕ, p ≤ q ∧ Nat.Coprime p q ∧ |θ - p / q| < 1 / (q * X)}

theorem one_lt_mul_log {N : ℕ} (hN : 2 ≤ N) : 1 < (N : ℝ) * Real.log N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_one_lt_d9
    have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) h2
  nlinarith

/-- A persistent irrational lies in some `nbhd X q`, `1 ≤ q ≤ N`. -/
theorem mem_nbhd_of_persistent {N : ℕ} (hN : 2 ≤ N) {θ : ℝ} (hθ : Irrational θ)
    (h01 : θ ∈ Set.Ioo (0 : ℝ) 1) (hP : Persistent N (pq θ)) :
    ∃ q ∈ Finset.Icc 1 N, θ ∈ nbhd ((N : ℝ) * Real.log N) q := by
  set X : ℝ := (N : ℝ) * Real.log N with hX
  have hX1 : 1 < X := one_lt_mul_log hN
  obtain ⟨q₀, hq₀1, hq₀N, p₀, hp⟩ := approx_of_persistent hN hθ hP
  have hq₀ : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀1
  have hr : 1 / (q₀ * X) < 1 / q₀ := by
    apply one_div_lt_one_div_of_lt (by positivity); nlinarith
  rw [abs_lt] at hp
  obtain ⟨hlo, hhi⟩ := hp
  -- `0 ≤ p₀ ≤ q₀`
  have hp0 : 0 ≤ p₀ := by
    have : (-1 : ℝ) / q₀ < p₀ / q₀ := by
      have := h01.1; rw [neg_div]; linarith
    have : (-1 : ℝ) < p₀ := (div_lt_div_iff_of_pos_right (by positivity)).1 this
    have h' : (-1 : ℤ) < p₀ := by exact_mod_cast this
    omega
  have hpq : p₀ ≤ q₀ := by
    have : (p₀ : ℝ) / q₀ < (q₀ + 1) / q₀ := by
      rw [add_div, div_self (by positivity)]; have := h01.2; linarith
    have : (p₀ : ℝ) < q₀ + 1 := (div_lt_div_iff_of_pos_right (by positivity)).1 this
    have : p₀ < (q₀ : ℤ) + 1 := by exact_mod_cast this
    omega
  -- reduce `p₀ / q₀` to lowest terms
  set m := p₀.toNat with hm
  have hmp : (m : ℤ) = p₀ := Int.toNat_of_nonneg hp0
  have hmq : m ≤ q₀ := by omega
  obtain ⟨m', q', hco, hm', hq'⟩ := Nat.exists_coprime m q₀
  have hg : 0 < Nat.gcd m q₀ := Nat.gcd_pos_of_pos_right _ hq₀1
  generalize Nat.gcd m q₀ = g at hm' hq' hg
  have hq'1 : 1 ≤ q' := by
    rcases Nat.eq_zero_or_pos q' with h | h
    · rw [h, zero_mul] at hq'; omega
    · exact h
  have hq'le : q' ≤ q₀ := by
    rw [hq']; exact Nat.le_mul_of_pos_right _ hg
  have hratio : (m' : ℝ) / q' = (p₀ : ℝ) / q₀ := by
    rw [← hmp, hq', hm']
    push_cast
    rw [mul_div_mul_right _ _ (by exact_mod_cast hg.ne')]
  refine ⟨q', Finset.mem_Icc.2 ⟨hq'1, hq'le.trans hq₀N⟩, h01, m', ?_, hco, ?_⟩
  · -- `m' ≤ q'`
    have : m' * g ≤ q' * g := by rw [← hm', ← hq']; exact hmq
    exact Nat.le_of_mul_le_mul_right this hg
  · have hrad : 1 / ((q₀ : ℝ) * X) ≤ 1 / (q' * X) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (q' : ℝ) ≤ q₀ := by exact_mod_cast hq'le
      nlinarith
    rw [hratio, abs_lt]; constructor <;> linarith

/-- Volume of one `nbhd`. -/
theorem volume_nbhd_le {X : ℝ} (hX : 1 < X) {q : ℕ} (hq : 1 ≤ q) :
    volume (nbhd X q) ≤ ENNReal.ofReal (2 * (Nat.totient q : ℝ) / q * (1 / X)) := by
  have hX0 : 0 < X := by linarith
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · -- `q = 1`: two half-intervals at the ends
    obtain rfl : q = 1 := by omega
    have hsub : nbhd X 1 ⊆ Set.Ioo 0 (1 / X) ∪ Set.Ioo (1 - 1 / X) 1 := by
      rintro θ ⟨⟨h0, h1⟩, p, hp, -, hθ⟩
      simp only [Nat.cast_one, div_one, one_mul] at hθ
      rw [abs_lt] at hθ
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hp with rfl | rfl
      · left; simp at hθ; exact ⟨h0, by rw [one_div]; linarith [hθ.2]⟩
      · right; simp at hθ; exact ⟨by rw [one_div]; linarith [hθ.1], h1⟩
    calc volume (nbhd X 1) ≤ volume (Set.Ioo 0 (1 / X) ∪ Set.Ioo (1 - 1 / X) 1) :=
          measure_mono hsub
      _ ≤ volume (Set.Ioo 0 (1 / X)) + volume (Set.Ioo (1 - 1 / X) 1) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / X) + ENNReal.ofReal (1 / X) := by
          rw [Real.volume_Ioo, Real.volume_Ioo]; congr 1 <;> ring_nf
      _ = ENNReal.ofReal (2 * (Nat.totient 1 : ℝ) / (1 : ℕ) * (1 / X)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; simp; ring
  · -- `q ≥ 2`: `φ(q)` balls of radius `1/(qX)`
    have hsub : nbhd X q ⊆ ⋃ p ∈ ({a ∈ range q | q.Coprime a} : Finset ℕ),
        Metric.ball ((p : ℝ) / q) (1 / (q * X)) := by
      rintro θ ⟨-, p, hp, hco, hθ⟩
      have hpq : p ≠ q := by
        rintro rfl; have := (Nat.coprime_self _).1 hco; omega
      simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq, Finset.mem_filter,
        Finset.mem_range]
      exact ⟨p, ⟨by omega, hco.symm⟩, hθ⟩
    calc volume (nbhd X q) ≤ _ := measure_mono hsub
      _ ≤ ∑ p ∈ ({a ∈ range q | q.Coprime a} : Finset ℕ),
            volume (Metric.ball ((p : ℝ) / q) (1 / (q * X))) := measure_biUnion_finset_le _ _
      _ = ∑ p ∈ ({a ∈ range q | q.Coprime a} : Finset ℕ), ENNReal.ofReal (2 * (1 / (q * X))) := by
          simp only [Real.volume_ball]
      _ = ENNReal.ofReal (2 * (Nat.totient q : ℝ) / q * (1 / X)) := by
          rw [Finset.sum_const, ← Nat.totient_eq_card_coprime, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp

/-- **Upper bound.** -/
theorem measure_upper_proof : MeasureUpper := by
  intro N hN
  set X : ℝ := (N : ℝ) * Real.log N with hX
  have hX1 : 1 < X := one_lt_mul_log hN
  have hX0 : 0 < X := by linarith
  have hcover : persistentSet N ⊆
      {θ : ℝ | ¬ Irrational θ} ∪ ⋃ q ∈ Finset.Icc 1 N, nbhd X q := by
    rintro θ ⟨h01, hP⟩
    by_cases hθ : Irrational θ
    · right
      obtain ⟨q, hq, hmem⟩ := mem_nbhd_of_persistent hN hθ h01 hP
      exact Set.mem_biUnion hq hmem
    · left; exact hθ
  have hrat : volume {θ : ℝ | ¬ Irrational θ} = 0 := by
    have : {θ : ℝ | ¬ Irrational θ} = Set.range ((↑) : ℚ → ℝ) := by
      ext θ; simp [Irrational]
    rw [this]; exact (Set.countable_range _).measure_zero _
  have hnn : ∀ q ∈ Finset.Icc 1 N, 0 ≤ 2 * (Nat.totient q : ℝ) / q * (1 / X) := by
    intro q _; positivity
  have hbound : volume (persistentSet N) ≤
      ENNReal.ofReal (∑ q ∈ Finset.Icc 1 N, 2 * (Nat.totient q : ℝ) / q * (1 / X)) := by
    calc volume (persistentSet N)
        ≤ volume {θ : ℝ | ¬ Irrational θ} + volume (⋃ q ∈ Finset.Icc 1 N, nbhd X q) :=
          (measure_mono hcover).trans (measure_union_le _ _)
      _ ≤ 0 + ∑ q ∈ Finset.Icc 1 N, volume (nbhd X q) := by
          rw [hrat]; gcongr; exact measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 N, ENNReal.ofReal (2 * (Nat.totient q : ℝ) / q * (1 / X)) := by
          rw [zero_add]
          exact Finset.sum_le_sum fun q hq => volume_nbhd_le hX1 (Finset.mem_Icc.1 hq).1
      _ = _ := (ENNReal.ofReal_sum_of_nonneg hnn).symm
  have hsum : ∑ q ∈ Finset.Icc 1 N, 2 * (Nat.totient q : ℝ) / q * (1 / X) =
      2 * totientSum N / X := by
    rw [totientSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hsum] at hbound
  exact ENNReal.toReal_le_of_le_ofReal (by unfold totientSum; positivity) hbound

theorem totientSum_le (N : ℕ) : totientSum N ≤ N := by
  unfold totientSum
  calc ∑ q ∈ Finset.Icc 1 N, (Nat.totient q : ℝ) / q ≤ ∑ q ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.1 hq).1
        rw [div_le_one hq]; exact_mod_cast Nat.totient_le q
    _ = N := by simp

/-- **The persistent measure tends to `0`** (from the upper bound and `S(N) ≤ N`). -/
theorem measure_tendsto_zero_proof : MeasureTendsToZero := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => 2 * (Real.log N)⁻¹) atTop (𝓝 0) := by
    simpa using hlog.inv_tendsto_atTop.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hX := measure_upper_proof N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  refine hX.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have := totientSum_le N
  calc 2 * totientSum N ≤ 2 * N := by linarith
    _ = 2 * (Real.log N)⁻¹ * (N * Real.log N) := by field_simp

end Principia.MathDB.P373701
