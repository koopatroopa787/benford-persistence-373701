module

public import Benford373701.LogCell
public import Benford373701.Density
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section

/-!
# Theorem A: the logarithmic density of the persistent bases is `λ(S_N)` (`LogDensityEq`)

1. `cell_logDensity` (in `LogCell`): an interval `[α, β) ⊆ [0, 1)` of `fract (log₁₀ b)` has
   logarithmic density `β − α`.
2. `logDensity_of_null_frontier`: any `E ⊆ [0, 1)` whose frontier is Lebesgue-null has logarithmic
   density `λ(E)`. Grid cells of width `1/M` inside `E`, and those meeting `E`, give inner and
   outer unions. A cell of the second kind that is not of the first contains a frontier point, so
   it lies in the `1/M`-thickening of the frontier, whose measure tends to `0`.
3. `persistent_eventually`: near an irrational `θ` the first `N + 2` partial quotients are
   locally constant, and persistence at depth `N` only reads those. So the frontier of the
   persistent set consists of rationals and is null.
-/

namespace Principia.MathDB.P373701

open Filter Topology Finset MeasureTheory Metric

/-! ### Grid cells -/

/-- The cell `[j/M, (j+1)/M)`. -/
def cell (M j : ℕ) : Set ℝ := Set.Ico ((j : ℝ) / M) (((j : ℝ) + 1) / M)

/-- A finite union of cells. -/
def cellUnion (M : ℕ) (J : Finset ℕ) : Set ℝ := ⋃ j ∈ J, cell M j

theorem mem_cell {M j : ℕ} (hM : 0 < M) {x : ℝ} :
    x ∈ cell M j ↔ (j : ℝ) ≤ x * M ∧ x * M < j + 1 := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  rw [cell, Set.mem_Ico, div_le_iff₀ hMR, lt_div_iff₀ hMR]

theorem floor_of_mem_cell {M j : ℕ} (hM : 0 < M) {x : ℝ} (h : x ∈ cell M j) :
    ⌊x * M⌋₊ = j := by
  rw [mem_cell hM] at h
  rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) h.1)]
  exact h

theorem cell_disjoint {M i j : ℕ} (hM : 0 < M) (h : i ≠ j) : Disjoint (cell M i) (cell M j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  exact h ((floor_of_mem_cell hM hi).symm.trans (floor_of_mem_cell hM hj))

theorem cell_subset_Icc {M j : ℕ} : cell M j ⊆ Set.Icc ((j : ℝ) / M) (((j : ℝ) + 1) / M) :=
  Set.Ico_subset_Icc_self

theorem volume_cellUnion {M : ℕ} (hM : 0 < M) (J : Finset ℕ) :
    volume (cellUnion M J) = J.card * ENNReal.ofReal (1 / M) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  rw [cellUnion, measure_biUnion_finset (fun i _ j _ hij => cell_disjoint hM hij)
    (fun j _ => measurableSet_Ico)]
  have h : ∀ j : ℕ, ((j : ℝ) + 1) / M - j / M = 1 / M := by
    intro j; field_simp; ring
  simp only [cell, Real.volume_Ico, h, Finset.sum_const, nsmul_eq_mul]

theorem volume_cellUnion_ne_top {M : ℕ} (hM : 0 < M) (J : Finset ℕ) :
    volume (cellUnion M J) ≠ ⊤ := by
  rw [volume_cellUnion hM]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

theorem toReal_volume_cellUnion {M : ℕ} (hM : 0 < M) (J : Finset ℕ) :
    (volume (cellUnion M J)).toReal = J.card / M := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  rw [volume_cellUnion hM, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### Logarithmic sums over unions of cells -/

/-- Bases whose `fract (log₁₀ b)` lies in `E`. -/
def baseSet (E : Set ℝ) : Set ℕ := {b | Int.fract (Real.logb 10 b) ∈ E}

theorem logSum_mono_set {S T : Set ℕ} (h : S ⊆ T) (B : ℕ) : logSum S B ≤ logSum T B :=
  Finset.sum_le_sum fun b _ =>
    Set.indicator_le_indicator_of_subset h (fun b => by positivity) b

theorem indicator_cellUnion {M : ℕ} (hM : 0 < M) (J : Finset ℕ) (b : ℕ) :
    (baseSet (cellUnion M J)).indicator (fun b : ℕ => (1 : ℝ) / b) b =
      ∑ j ∈ J, (cellSet ((j : ℝ) / M) (((j : ℝ) + 1) / M)).indicator
        (fun b : ℕ => (1 : ℝ) / b) b := by
  by_cases h : ∃ j ∈ J, Int.fract (Real.logb 10 b) ∈ cell M j
  · obtain ⟨j0, hj0, hmem⟩ := h
    have hU : b ∈ baseSet (cellUnion M J) := by
      show Int.fract (Real.logb 10 b) ∈ ⋃ j ∈ J, cell M j
      exact Set.mem_biUnion hj0 hmem
    rw [Set.indicator_of_mem hU, Finset.sum_eq_single j0]
    · exact (Set.indicator_of_mem (show b ∈ cellSet ((j0 : ℝ) / M) (((j0 : ℝ) + 1) / M) from hmem)
        (fun b : ℕ => (1 : ℝ) / b)).symm
    · intro j _ hne
      apply Set.indicator_of_notMem
      intro hm
      exact Set.disjoint_left.1 (cell_disjoint hM hne) (show _ ∈ cell M j from hm) hmem
    · intro h; exact absurd hj0 h
  · push Not at h
    have hU : b ∉ baseSet (cellUnion M J) := by
      show Int.fract (Real.logb 10 b) ∉ ⋃ j ∈ J, cell M j
      simp only [Set.mem_iUnion, not_exists]
      exact fun j hj => h j hj
    rw [Set.indicator_of_notMem hU, Finset.sum_eq_zero]
    intro j hj
    exact Set.indicator_of_notMem (show b ∉ cellSet _ _ from h j hj) _

theorem cellUnion_logDensity {M : ℕ} (hM : 0 < M) (J : Finset ℕ) (hJ : J ⊆ range M) :
    Tendsto (fun B : ℕ => logSum (baseSet (cellUnion M J)) B / Real.log B) atTop
      (𝓝 ((J.card : ℝ) / M)) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum : ∀ B : ℕ, logSum (baseSet (cellUnion M J)) B / Real.log B =
      ∑ j ∈ J, logSum (cellSet ((j : ℝ) / M) (((j : ℝ) + 1) / M)) B / Real.log B := by
    intro B
    rw [← Finset.sum_div]
    congr 1
    simp only [logSum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => indicator_cellUnion hM J b
  simp_rw [hsum]
  have hlim : ∀ j ∈ J, Tendsto
      (fun B : ℕ => logSum (cellSet ((j : ℝ) / M) (((j : ℝ) + 1) / M)) B / Real.log B) atTop
      (𝓝 (1 / M)) := by
    intro j hj
    have hjM : j < M := Finset.mem_range.1 (hJ hj)
    have hjM' : (j : ℝ) + 1 ≤ M := by exact_mod_cast hjM
    have := cell_logDensity (α := (j : ℝ) / M) (β := ((j : ℝ) + 1) / M) (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hMR.le) (by rw [div_le_one hMR]; exact hjM')
    have he : ((j : ℝ) + 1) / M - j / M = 1 / M := by field_simp; ring
    rwa [he] at this
  have := tendsto_finsetSum J hlim
  rwa [Finset.sum_const, nsmul_eq_mul, mul_one_div] at this

/-! ### Sets with null frontier -/

theorem exists_frontier_mem {E : Set ℝ} {x y : ℝ} (hx : x ∈ E) (hy : y ∉ E) :
    ∃ z ∈ Set.uIcc x y, z ∈ frontier E := by
  by_contra h
  push Not at h
  have hsub : Set.uIcc x y ⊆ interior E ∪ interior Eᶜ := by
    intro z hz
    by_cases hzi : z ∈ interior E
    · exact Or.inl hzi
    · right
      rw [interior_compl]
      intro hzc
      exact h z hz ⟨hzc, hzi⟩
  have hdisj : Disjoint (interior E) (interior Eᶜ) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact (interior_subset h2) (interior_subset h1)
  rcases isPreconnected_uIcc.subset_or_subset isOpen_interior isOpen_interior hdisj hsub with
    h1 | h2
  · exact hy (interior_subset (h1 Set.right_mem_uIcc))
  · exact (interior_subset (h2 Set.left_mem_uIcc)) hx

theorem tendsto_cthickening_frontier {E : Set ℝ} (hE : E ⊆ Set.Ico 0 1)
    (hF : volume (frontier E) = 0) :
    Tendsto (fun M : ℕ => volume (cthickening (1 / (M : ℝ)) (frontier E))) atTop (𝓝 0) := by
  have hb : Bornology.IsBounded (frontier E) := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset (frontier_subset_closure.trans ?_)
    exact isClosed_Icc.closure_subset_iff.2 (hE.trans Set.Ico_subset_Icc_self)
  have hfin : ∃ R > 0, volume (cthickening R (frontier E)) ≠ ⊤ :=
    ⟨1, one_pos, (hb.cthickening.measure_lt_top).ne⟩
  have h := tendsto_measure_cthickening_of_isClosed hfin isClosed_frontier
  rw [hF] at h
  exact h.comp tendsto_one_div_atTop_nhds_zero_nat

/-- Inner and outer cell unions whose sizes differ by at most `ε`. -/
theorem cell_approx {E : Set ℝ} (hE : E ⊆ Set.Ico 0 1) (hF : volume (frontier E) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ JI JO : Finset ℕ, JI ⊆ range M ∧ JO ⊆ range M ∧
      cellUnion M JI ⊆ E ∧ E ⊆ cellUnion M JO ∧
      (JO.card : ℝ) / M ≤ (JI.card : ℝ) / M + ε := by
  classical
  obtain ⟨M, hMε, hM1⟩ := ((tendsto_cthickening_frontier hE hF).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and (eventually_ge_atTop 1) |>.exists
  have hM : 0 < M := hM1
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set JI := (range M).filter (fun j => cell M j ⊆ E)
  set JO := (range M).filter (fun j => (cell M j ∩ E).Nonempty)
  refine ⟨M, hM, JI, JO, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro x hx
    simp only [cellUnion, Set.mem_iUnion] at hx
    obtain ⟨j, hj, hx⟩ := hx
    exact (Finset.mem_filter.1 hj).2 hx
  · intro x hxE
    have hx := hE hxE
    have hxM : 0 ≤ x * M := mul_nonneg hx.1 hMR.le
    have hmem : x ∈ cell M ⌊x * M⌋₊ := by
      rw [mem_cell hM]
      exact ⟨Nat.floor_le hxM, Nat.lt_floor_add_one _⟩
    have hlt : ⌊x * M⌋₊ < M := by
      rw [Nat.floor_lt hxM]
      nlinarith [hx.2]
    simp only [cellUnion, Set.mem_iUnion]
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, ⟨x, hmem, hxE⟩⟩, hmem⟩
  · -- the outer union lies in the inner union plus the `1/M`-thickening of the frontier
    have hsub : cellUnion M JO ⊆ cellUnion M JI ∪ cthickening (1 / (M : ℝ)) (frontier E) := by
      intro w hw
      simp only [cellUnion, Set.mem_iUnion] at hw
      obtain ⟨j, hj, hwj⟩ := hw
      obtain ⟨hjr, ⟨x, hxj, hxE⟩⟩ := Finset.mem_filter.1 hj
      by_cases hc : cell M j ⊆ E
      · left
        simp only [cellUnion, Set.mem_iUnion]
        exact ⟨j, Finset.mem_filter.2 ⟨hjr, hc⟩, hwj⟩
      · right
        obtain ⟨y, hyj, hyE⟩ := Set.not_subset.1 hc
        obtain ⟨z, hz, hzF⟩ := exists_frontier_mem hxE hyE
        have hzI : z ∈ Set.Icc ((j : ℝ) / M) (((j : ℝ) + 1) / M) :=
          Set.uIcc_subset_Icc (cell_subset_Icc hxj) (cell_subset_Icc hyj) hz
        have hwI := cell_subset_Icc hwj
        apply mem_cthickening_of_dist_le w z _ _ hzF
        have he : ((j : ℝ) + 1) / M - j / M = 1 / M := by field_simp; ring
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hzI.1, hzI.2, hwI.1, hwI.2]
    have hle : volume (cellUnion M JO) ≤
        volume (cellUnion M JI) + volume (cthickening (1 / (M : ℝ)) (frontier E)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hne1 := volume_cellUnion_ne_top hM JI
    have hne2 : volume (cthickening (1 / (M : ℝ)) (frontier E)) ≠ ⊤ :=
      ne_top_of_lt hMε
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) hle
    rw [ENNReal.toReal_add hne1 hne2, toReal_volume_cellUnion hM,
      toReal_volume_cellUnion hM] at this
    have hth : (volume (cthickening (1 / (M : ℝ)) (frontier E))).toReal ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε.le hMε.le
    linarith

/-- **Null-frontier sets are log-equidistributed.** -/
theorem logDensity_of_null_frontier {E : Set ℝ} (hE : E ⊆ Set.Ico 0 1)
    (hF : volume (frontier E) = 0) :
    Tendsto (fun B : ℕ => logSum (baseSet E) B / Real.log B) atTop
      (𝓝 (volume E).toReal) := by
  have hEfin : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono hE)
  have hlog : ∀ᶠ B : ℕ in atTop, 0 < Real.log B :=
    (eventually_ge_atTop 2).mono fun B hB => Real.log_pos (by exact_mod_cast hB)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨M, hM, JI, JO, hJI, _, hIE, hEO, hcard⟩ := cell_approx hE hF (ε := ((volume E).toReal - a) / 2)
      (by linarith)
    have hvO : (volume E).toReal ≤ (JO.card : ℝ) / M := by
      rw [← toReal_volume_cellUnion hM]
      exact ENNReal.toReal_mono (volume_cellUnion_ne_top hM JO) (measure_mono hEO)
    have hlt : a < (JI.card : ℝ) / M := by linarith
    filter_upwards [(cellUnion_logDensity hM JI hJI).eventually (lt_mem_nhds hlt), hlog]
      with B h1 h2
    exact lt_of_lt_of_le h1
      (div_le_div_of_nonneg_right (logSum_mono_set (fun b hb => hIE hb) B) h2.le)
  · intro a ha
    obtain ⟨M, hM, JI, JO, _, hJO, hIE, hEO, hcard⟩ := cell_approx hE hF (ε := (a - (volume E).toReal) / 2)
      (by linarith)
    have hvI : (JI.card : ℝ) / M ≤ (volume E).toReal := by
      rw [← toReal_volume_cellUnion hM]
      exact ENNReal.toReal_mono hEfin (measure_mono hIE)
    have hlt : (JO.card : ℝ) / M < a := by linarith
    filter_upwards [(cellUnion_logDensity hM JO hJO).eventually (gt_mem_nhds hlt), hlog]
      with B h1 h2
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (logSum_mono_set (fun b hb => hEO hb) B) h2.le) h1

/-! ### Persistence is locally constant at irrationals -/

theorem floor_eventually {y0 : ℝ} (h : Irrational y0) : ∀ᶠ y in 𝓝 y0, ⌊y⌋ = ⌊y0⌋ := by
  have hlo : (⌊y0⌋ : ℝ) < y0 := lt_of_le_of_ne (Int.floor_le y0) (h.ne_int _).symm
  have hhi : y0 < ⌊y0⌋ + 1 := Int.lt_floor_add_one y0
  filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
  rw [Int.floor_eq_iff]
  exact ⟨hy.1.le, hy.2⟩

theorem natFloor_eventually {y0 : ℝ} (h : Irrational y0) (h0 : 0 < y0) :
    ∀ᶠ y in 𝓝 y0, ⌊y⌋₊ = ⌊y0⌋₊ := by
  have hlo : (⌊y0⌋₊ : ℝ) < y0 :=
    lt_of_le_of_ne (Nat.floor_le h0.le) (by exact_mod_cast (h.ne_nat _).symm)
  have hhi : y0 < ⌊y0⌋₊ + 1 := Nat.lt_floor_add_one y0
  filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
  rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hy.1.le)]
  exact ⟨hy.1.le, hy.2⟩

theorem fract_continuousAt {f : ℝ → ℝ} {θ : ℝ} (hf : ContinuousAt f θ) (h : Irrational (f θ)) :
    ContinuousAt (fun t => Int.fract (f t)) θ := by
  have hev : ∀ᶠ t in 𝓝 θ, ⌊f t⌋ = ⌊f θ⌋ := hf.tendsto.eventually (floor_eventually h)
  have heq : (fun t => f t - ⌊f θ⌋) =ᶠ[𝓝 θ] fun t => Int.fract (f t) :=
    hev.mono fun t ht => by show f t - ⌊f θ⌋ = Int.fract (f t); rw [← Int.self_sub_floor, ht]
  exact (hf.sub continuousAt_const).congr heq

theorem gaussOrbit_continuousAt {θ : ℝ} (hθ : Irrational θ) :
    ∀ k, ContinuousAt (fun t => gaussOrbit t k) θ
  | 0 => fract_continuousAt continuousAt_id hθ
  | k + 1 => by
      have hk := gaussOrbit_continuousAt hθ k
      have hne : gaussOrbit θ k ≠ 0 := (gaussOrbit_irrational hθ k).ne_zero
      have hirr : Irrational (1 / gaussOrbit θ k) := by
        rw [one_div]; exact (gaussOrbit_irrational hθ k).inv
      exact fract_continuousAt (continuousAt_const.div hk hne) hirr

theorem pq_eventually {θ : ℝ} (hθ : Irrational θ) (k : ℕ) :
    ∀ᶠ t in 𝓝 θ, pq t (k + 1) = pq θ (k + 1) := by
  have hk := gaussOrbit_continuousAt hθ k
  have hne : gaussOrbit θ k ≠ 0 := (gaussOrbit_irrational hθ k).ne_zero
  have hirr : Irrational (1 / gaussOrbit θ k) := by
    rw [one_div]; exact (gaussOrbit_irrational hθ k).inv
  have hpos : 0 < 1 / gaussOrbit θ k := one_div_pos.2 (gaussOrbit_pos hθ k)
  exact (continuousAt_const.div hk hne).tendsto.eventually (natFloor_eventually hirr hpos)

theorem pq_eventually_all {θ : ℝ} (hθ : Irrational θ) :
    ∀ K : ℕ, ∀ᶠ t in 𝓝 θ, ∀ i ≤ K, pq t i = pq θ i
  | 0 => Eventually.of_forall fun t i hi => by
      obtain rfl : i = 0 := by omega
      rfl
  | K + 1 => (pq_eventually_all hθ K).and (pq_eventually hθ K) |>.mono fun t ⟨h1, h2⟩ i hi => by
      rcases Nat.le_succ_iff.1 hi with h | h
      · exact h1 i h
      · rw [h]; exact h2

theorem qden_congr (a a' : ℕ → ℕ) (K : ℕ) (h : ∀ i ≤ K, a i = a' i) :
    ∀ k, k ≤ K → qden a k = qden a' k
  | 0, _ => rfl
  | 1, hk => h 1 hk
  | k + 2, hk => by
      rw [qden_succ_succ, qden_succ_succ, h (k + 2) hk, qden_congr a a' K h (k + 1) (by omega),
        qden_congr a a' K h k (by omega)]

theorem qden_ge (a : ℕ → ℕ) (K : ℕ) (hpos : ∀ j, 1 ≤ j → j ≤ K → 1 ≤ a j) :
    ∀ k, k ≤ K → k ≤ qden a k ∧ 1 ≤ qden a k
  | 0, _ => ⟨Nat.zero_le _, le_rfl⟩
  | 1, hk => ⟨hpos 1 le_rfl hk, hpos 1 le_rfl hk⟩
  | k + 2, hk => by
      have h1 := qden_ge a K hpos (k + 1) (by omega)
      have h0 := qden_ge a K hpos k (by omega)
      have ha := hpos (k + 2) (by omega) hk
      rw [qden_succ_succ]
      have : qden a (k + 1) ≤ a (k + 2) * qden a (k + 1) := Nat.le_mul_of_pos_left _ ha
      constructor <;> omega

theorem gauss_zero_of_pq_zero {t : ℝ} {i : ℕ} (h : pq t (i + 1) = 0) : gaussOrbit t i = 0 := by
  have h0 : 0 ≤ gaussOrbit t i := by cases i <;> exact Int.fract_nonneg _
  have h1 := gaussOrbit_lt_one (θ := t) i
  by_contra hne
  have hpos : 0 < gaussOrbit t i := lt_of_le_of_ne h0 (Ne.symm hne)
  have : 1 ≤ pq t (i + 1) := by
    show 1 ≤ ⌊1 / gaussOrbit t i⌋₊
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hpos, one_mul]
    exact h1.le
  omega

theorem pq_zero_succ {t : ℝ} {i : ℕ} (h : pq t (i + 1) = 0) : pq t (i + 2) = 0 := by
  show ⌊1 / gaussOrbit t (i + 1)⌋₊ = 0
  have : gaussOrbit t (i + 1) = 0 := by
    show Int.fract (1 / gaussOrbit t i) = 0
    rw [gauss_zero_of_pq_zero h]; simp
  rw [this]; simp

theorem pq_zero_of_le {t : ℝ} {j : ℕ} (hj : pq t (j + 1) = 0) : ∀ n, pq t (j + 1 + n) = 0
  | 0 => hj
  | n + 1 => by
      have := pq_zero_succ (t := t) (i := j + n)
        (by rw [show j + n + 1 = j + 1 + n by omega]; exact pq_zero_of_le hj n)
      rwa [show j + n + 2 = j + 1 + (n + 1) by omega] at this

theorem pq_pos_before {t : ℝ} {k : ℕ} (hk : 1 ≤ pq t (k + 1)) :
    ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ pq t j := by
  intro j hj hjk
  by_contra h
  push Not at h
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have := pq_zero_of_le (show pq t (j' + 1) = 0 by omega) (k - j')
  rw [show j' + 1 + (k - j') = k + 1 by omega] at this
  omega

theorem persistent_eventually {N : ℕ} {θ : ℝ} (hθ : Irrational θ) :
    ∀ᶠ t in 𝓝 θ, (Persistent N (pq t) ↔ Persistent N (pq θ)) := by
  filter_upwards [pq_eventually_all hθ (N + 1)] with t ht
  have hq := qden_congr _ _ (N + 1) ht
  have hNl : 0 ≤ (N : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hpos : 1 ≤ pq t (k + 1) := by
      by_contra h
      push Not at h
      have h0 : pq t (k + 1) = 0 := by omega
      rw [h0, zero_mul, Nat.cast_zero] at hk2
      linarith
    have hkN : k ≤ N := by
      by_contra h
      push Not at h
      have := (qden_ge (pq t) (k + 1) (pq_pos_before hpos) k (by omega)).1
      omega
    refine ⟨k, ?_, ?_⟩
    · rw [← hq k (by omega)]; exact hk1
    · rw [← hq k (by omega), ← ht (k + 1) (by omega)]; exact hk2
  · rintro ⟨k, hk1, hk2⟩
    have hkN : k ≤ N := by
      have := (qden_ge (pq θ) k (fun j _ _ => pq_pos hθ j) k le_rfl).1
      omega
    refine ⟨k, ?_, ?_⟩
    · rw [hq k (by omega)]; exact hk1
    · rw [hq k (by omega), ht (k + 1) (by omega)]; exact hk2

theorem frontier_persistentSet_subset (N : ℕ) :
    frontier (persistentSet N) ⊆ Set.range ((↑) : ℚ → ℝ) := by
  intro θ hF
  by_contra hθ
  have hθ' : Irrational θ := hθ
  have hIoo : ∀ᶠ t in 𝓝 θ, (t ∈ Set.Ioo (0 : ℝ) 1 ↔ θ ∈ Set.Ioo (0 : ℝ) 1) := by
    by_cases h : θ ∈ Set.Ioo (0 : ℝ) 1
    · filter_upwards [Ioo_mem_nhds h.1 h.2] with t ht
      exact ⟨fun _ => h, fun _ => ht⟩
    · have h' : θ < 0 ∨ 1 < θ := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h
        rcases h with h | h
        · exact Or.inl (lt_of_le_of_ne h hθ'.ne_zero)
        · exact Or.inr (lt_of_le_of_ne h hθ'.ne_one.symm)
      rcases h' with h' | h'
      · filter_upwards [gt_mem_nhds h'] with t ht
        exact ⟨fun h2 => absurd h2.1 (by linarith), fun h2 => absurd h2 h⟩
      · filter_upwards [lt_mem_nhds h'] with t ht
        exact ⟨fun h2 => absurd h2.2 (by linarith), fun h2 => absurd h2 h⟩
  have hev : ∀ᶠ t in 𝓝 θ, (t ∈ persistentSet N ↔ θ ∈ persistentSet N) := by
    filter_upwards [hIoo, persistent_eventually (N := N) hθ'] with t h1 h2
    exact and_congr h1 h2
  by_cases hmem : θ ∈ persistentSet N
  · have : persistentSet N ∈ 𝓝 θ := hev.mono fun t ht => ht.2 hmem
    exact hF.2 (mem_interior_iff_mem_nhds.2 this)
  · have hfr := mem_closure_iff_frequently.1 hF.1
    obtain ⟨t, ht1, ht2⟩ := (hfr.and_eventually hev).exists
    exact hmem (ht2.1 ht1)

theorem volume_frontier_persistentSet (N : ℕ) : volume (frontier (persistentSet N)) = 0 :=
  measure_mono_null (frontier_persistentSet_subset N)
    ((Set.countable_range _).measure_zero volume)

/-! ### Assembly -/

theorem pq_zero_all : ∀ k, pq 0 (k + 1) = 0 := by
  have hg : ∀ k, gaussOrbit 0 k = 0 := by
    intro k
    induction k with
    | zero => show Int.fract (0 : ℝ) = 0; simp
    | succ k ih => show Int.fract (1 / gaussOrbit 0 k) = 0; rw [ih]; simp
  intro k
  show ⌊1 / gaussOrbit 0 k⌋₊ = 0
  rw [hg]; simp

theorem persistentBase_eq_baseSet (N : ℕ) :
    {b | PersistentBase N b} = baseSet (persistentSet N) := by
  ext b
  simp only [PersistentBase, baseSet, persistentSet, Set.mem_ofPred_eq]
  rw [← pq_fract]
  constructor
  · intro h
    refine ⟨⟨?_, Int.fract_lt_one _⟩, h⟩
    rcases (Int.fract_nonneg (Real.logb 10 b)).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      rw [← h0] at h
      obtain ⟨k, _, hk⟩ := h
      rw [pq_zero_all, zero_mul, Nat.cast_zero] at hk
      have : 0 ≤ (N : ℝ) * Real.log N :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
      linarith
  · exact fun h => h.2

theorem log_density_eq_proof : LogDensityEq := by
  intro N
  have hE : persistentSet N ⊆ Set.Ico 0 1 := fun θ h => Set.Ioo_subset_Ico_self h.1
  have h := logDensity_of_null_frontier hE (volume_frontier_persistentSet N)
  rw [← persistentBase_eq_baseSet] at h
  refine h.congr fun B => ?_
  congr 1
  rw [logSum]
  symm
  apply Finset.sum_subset
  · intro b hb
    exact Finset.mem_range.2 (Finset.mem_Ico.1 hb).2
  · intro b hb hnot
    have hb2 : b < 2 := by
      simp only [Finset.mem_Ico, not_and, not_lt] at hnot
      by_contra h2
      push Not at h2
      exact absurd (hnot h2) (by simpa using (Finset.mem_range.1 hb).not_ge)
    apply Set.indicator_of_notMem
    rw [persistentBase_eq_baseSet]
    intro hmem
    have hz : Int.fract (Real.logb 10 (b : ℕ)) = 0 := by
      interval_cases b <;> simp
    exact (hmem.1.1).ne' hz

end Principia.MathDB.P373701
