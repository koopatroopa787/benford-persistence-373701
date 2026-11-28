module

public import Benford373701.LogDensity

@[expose] public section

/-!
# How far the natural density fails (`OscillationLower`)

Let `M = ⌊N ln N⌋ + 1`. Every `θ ∈ (M/(M+1), 1) ∪ (0, 1/M)` is persistent (the `q = 1` arcs:
`a₁ = 1, a₂ ≥ M`, resp. `a₁ ≥ M`). So every base `b` with `10^{m + M/(M+1)} < b < 10^{m+1+1/M}`,
except `10^{m+1}`, is persistent. Crossing that window multiplies `B` by `10^{L₁}`,
`L₁ = 1/M + 1/(M+1)`, and lifts the share `r(B)` of persistent bases in `[2, B]` to at least
`1 − (1 − r) 10^{−L₁}`.

Take `L` the infimum of `r` over a tail. The lower natural density is at most the logarithmic one
(Abel summation), which is `λ(E_N)` by Theorem A; so `L ≤ λ + ε`. Starting the window at any point of
the tail gives `r(B') ≥ 1 − (1 − L) 10^{−L₁} − ε`, while some `B` has `r(B) ≤ L + ε`. The difference
is `(1 − 10^{−L₁}) (1 − L) − O(ε) ≥ (1 − 10^{−L₁}) (1 − λ) − O(ε)`.
-/

namespace Principia.MathDB.P373701

open MeasureTheory Filter Topology

/-! ### The `q = 1` arcs -/

/-- `M = ⌊N log N⌋ + 1`. -/
noncomputable def arcM (N : ℕ) : ℕ := ⌊(N : ℝ) * Real.log N⌋₊ + 1

theorem arcM_pos (N : ℕ) : 1 ≤ arcM N := Nat.le_add_left 1 _

theorem lt_arcM (N : ℕ) : (N : ℝ) * Real.log N < arcM N := by
  unfold arcM; push_cast; exact Nat.lt_floor_add_one _

/-- On `(0, 1/M)` the first quotient is at least `M`, so `k = 0` witnesses persistence. -/
theorem persistent_of_near_zero {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1 / (arcM N : ℝ)) : Persistent N (pq θ) := by
  have hM : (1 : ℝ) ≤ arcM N := by exact_mod_cast arcM_pos N
  have hθ1 : θ < 1 := lt_of_lt_of_le h1 (by rw [div_le_one (by linarith)]; exact hM)
  have hfract : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨h0.le, hθ1⟩
  have hpq : arcM N ≤ pq θ 1 := by
    show arcM N ≤ ⌊1 / gaussOrbit θ 0⌋₊
    simp only [gaussOrbit, hfract]
    apply Nat.le_floor
    rw [lt_div_iff₀ (by linarith)] at h1
    rw [le_div_iff₀ h0]; nlinarith
  refine ⟨0, ?_, ?_⟩
  · rw [qden_zero]; exact hN
  · rw [qden_zero, Nat.zero_add, Nat.mul_one]
    have : ((arcM N : ℕ) : ℝ) ≤ (pq θ 1 : ℝ) := by exact_mod_cast hpq
    linarith [lt_arcM N]

/-- On `(M/(M+1), 1)`: `a₁ = 1`, `a₂ ≥ M`, so `k = 1` witnesses persistence. -/
theorem persistent_of_near_one {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (h0 : (arcM N : ℝ) / (arcM N + 1) < θ) (h1 : θ < 1) : Persistent N (pq θ) := by
  have hA := arcM_pos N
  have hA' : (1 : ℝ) ≤ arcM N := by exact_mod_cast hA
  have hhalf : 1 / 2 < θ := by
    have : (1 : ℝ) / 2 ≤ (arcM N : ℝ) / (arcM N + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  have ha1 := (gauss_step_of_half_lt hhalf h1).1
  have ha2 := pq_two_ge hA h0 h1
  have hq : qden (pq θ) 1 = 1 := by rw [qden_one, ha1]
  refine ⟨1, ?_, ?_⟩
  · rw [hq]; exact hN
  · rw [hq, Nat.mul_one]
    have : ((arcM N : ℕ) : ℝ) ≤ (pq θ 2 : ℝ) := by exact_mod_cast ha2
    linarith [lt_arcM N]

/-- Every base in the window `(10^{m + M/(M+1)}, 10^{m+1+1/M})` other than `10^{m+1}` is
persistent. -/
theorem persistentBase_of_arc {N m b : ℕ} (hN : 1 ≤ N)
    (h1 : (10 : ℝ) ^ ((m : ℝ) + (arcM N : ℝ) / (arcM N + 1)) < b)
    (h2 : (b : ℝ) < 10 ^ ((m : ℝ) + 1 + 1 / (arcM N : ℝ)))
    (h3 : b ≠ 10 ^ (m + 1)) : PersistentBase N b := by
  have hM : (1 : ℝ) ≤ arcM N := by exact_mod_cast arcM_pos N
  have hs0 : (0 : ℝ) ≤ (arcM N : ℝ) / (arcM N + 1) := by positivity
  have hpow : (10 : ℝ) ^ ((m : ℝ) + 1) = ((10 ^ (m + 1) : ℕ) : ℝ) := by
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    norm_num
  have hne : (b : ℝ) ≠ 10 ^ ((m : ℝ) + 1) := by
    intro h; apply h3; exact_mod_cast h.trans hpow
  unfold PersistentBase
  rw [← pq_fract]
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨hs, ht, -, -⟩ := fract_logb_mem hs0 le_rfl h1 h
    exact persistent_of_near_one hN hs ht
  · have h1' : (10 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 0) < b := by
      rw [Nat.cast_add, Nat.cast_one, add_zero]; exact h
    have h2' : (b : ℝ) < 10 ^ (((m + 1 : ℕ) : ℝ) + 1 / (arcM N : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one]; exact h2
    obtain ⟨hs, ht, -, -⟩ :=
      fract_logb_mem le_rfl (by rw [div_le_one (by linarith)]; exact hM) h1' h2'
    exact persistent_of_near_zero hN hs ht

/-! ### Counting -/

theorem ncard_Ioc_nat (a b : ℕ) : (Set.Ioc a b).ncard = b - a := by
  rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc]

theorem ncard_inter_Icc_le (S : Set ℕ) (B : ℕ) : (S ∩ Set.Icc 2 B).ncard ≤ B - 1 := by
  calc (S ∩ Set.Icc 2 B).ncard ≤ (Set.Icc 2 B).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 2 B)
    _ = B + 1 - 2 := by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    _ = B - 1 := by omega

/-- If every point of `(B₁, B₂]` but one lies in `S`, the count rises by at least `B₂ − B₁ − 1`. -/
theorem count_jump {S : Set ℕ} {B1 B2 p : ℕ} (h1 : 1 ≤ B1) (h12 : B1 ≤ B2)
    (hS : ∀ b, B1 < b → b ≤ B2 → b ≠ p → b ∈ S) :
    ((S ∩ Set.Icc 2 B1).ncard : ℝ) + ((B2 : ℝ) - B1) - 1 ≤ (S ∩ Set.Icc 2 B2).ncard := by
  rw [ncard_split S h1 h12]
  have hsub : Set.Ioc B1 B2 \ {p} ⊆ S ∩ Set.Ioc B1 B2 := by
    rintro b ⟨⟨hb1, hb2⟩, hbp⟩
    exact ⟨hS b hb1 hb2 hbp, hb1, hb2⟩
  have hfin : (S ∩ Set.Ioc B1 B2).Finite := (Set.finite_Ioc B1 B2).subset Set.inter_subset_right
  have hle := Set.ncard_le_ncard hsub hfin
  have hdiff := Set.pred_ncard_le_ncard_sdiff_singleton (Set.Ioc B1 B2) p
  rw [ncard_Ioc_nat] at hdiff
  have hcnt : ((B2 - B1 - 1 : ℕ) : ℝ) ≤ ((S ∩ Set.Ioc B1 B2).ncard : ℝ) := by
    exact_mod_cast hdiff.trans hle
  have e1 := cast_sub_ge B2 B1
  have e2 := cast_sub_ge (B2 - B1) 1
  push_cast at e2 ⊢
  linarith

/-! ### The lower natural density is at most the logarithmic one -/

theorem ncard_eq_sum (S : Set ℕ) (B : ℕ) :
    ((S ∩ Set.Icc 2 B).ncard : ℝ) = ∑ b ∈ Finset.Icc 2 B, S.indicator (fun _ => (1 : ℝ)) b := by
  classical
  have h : S ∩ Set.Icc 2 B = ↑((Finset.Icc 2 B).filter (· ∈ S)) := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    tauto
  rw [h, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b ∈ S <;> simp [hb]

theorem abel_step (S : Set ℕ) (B : ℕ) :
    ∑ b ∈ Finset.Ico 2 (B + 1 + 1), S.indicator (fun b : ℕ => (1 : ℝ) / b) b -
      ∑ b ∈ Finset.Ico 2 (B + 1), S.indicator (fun b : ℕ => (1 : ℝ) / b) b =
    (∑ b ∈ Finset.Icc 2 (B + 1), S.indicator (fun _ => (1 : ℝ)) b -
      ∑ b ∈ Finset.Icc 2 B, S.indicator (fun _ => (1 : ℝ)) b) / ((B : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · have e1 : Finset.Ico 2 (0 + 1 + 1) = (∅ : Finset ℕ) := by decide
    have e2 : Finset.Ico 2 (0 + 1) = (∅ : Finset ℕ) := by decide
    have e3 : Finset.Icc 2 (0 + 1) = (∅ : Finset ℕ) := by decide
    have e4 : Finset.Icc 2 0 = (∅ : Finset ℕ) := by decide
    rw [e1, e2, e3, e4]; simp
  · rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ B + 1),
      Finset.sum_Icc_succ_top (by omega : 2 ≤ B + 1)]
    by_cases hb : B + 1 ∈ S
    · simp only [Set.indicator_of_mem hb]; push_cast; ring
    · simp only [Set.indicator_of_notMem hb]; ring

/-- Abel summation: `∑_{2 ≤ b ≤ B} 1_S(b)/b = ∑_{b ≤ B} C(b) (1/b − 1/(b+1)) + C(B)/(B+1)`. -/
theorem abel_identity (S : Set ℕ) (B : ℕ) :
    ∑ b ∈ Finset.Ico 2 (B + 1), S.indicator (fun b : ℕ => (1 : ℝ) / b) b =
      ∑ b ∈ Finset.range (B + 1), (∑ c ∈ Finset.Icc 2 b, S.indicator (fun _ => (1 : ℝ)) c) *
          (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) +
        (∑ c ∈ Finset.Icc 2 B, S.indicator (fun _ => (1 : ℝ)) c) / ((B : ℝ) + 1) := by
  induction B with
  | zero =>
    have e1 : Finset.Ico 2 (0 + 1) = (∅ : Finset ℕ) := by decide
    have e2 : Finset.Icc 2 0 = (∅ : Finset ℕ) := by decide
    rw [e1]; simp
  | succ B ih =>
    have hstep := abel_step S B
    rw [Finset.sum_range_succ]
    set T1 := ∑ b ∈ Finset.Ico 2 (B + 1), S.indicator (fun b : ℕ => (1 : ℝ) / b) b
    set T2 := ∑ b ∈ Finset.Ico 2 (B + 1 + 1), S.indicator (fun b : ℕ => (1 : ℝ) / b) b
    set C1 := ∑ c ∈ Finset.Icc 2 B, S.indicator (fun _ => (1 : ℝ)) c
    set C2 := ∑ c ∈ Finset.Icc 2 (B + 1), S.indicator (fun _ => (1 : ℝ)) c
    set R := ∑ b ∈ Finset.range (B + 1), (∑ c ∈ Finset.Icc 2 b, S.indicator (fun _ => (1 : ℝ)) c) *
          (1 / (b : ℝ) - 1 / ((b : ℝ) + 1))
    have hT : T2 = T1 + (C2 - C1) / ((B : ℝ) + 1) := by linarith
    rw [hT, ih]
    push_cast
    have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    have hB2 : (0 : ℝ) < (B : ℝ) + 1 + 1 := by positivity
    field_simp
    ring

/-- `∑_{b₀ ≤ b < n} (b − 1)(1/b − 1/(b+1)) ≥ log(n+1) − log(b₀+1) − 1/b₀ + 1/n`. -/
theorem tele_lower (B0 : ℕ) (hB0 : 1 ≤ B0) : ∀ n, B0 ≤ n →
    Real.log ((n : ℝ) + 1) - Real.log ((B0 : ℝ) + 1) - 1 / (B0 : ℝ) + 1 / (n : ℝ) ≤
      ∑ b ∈ Finset.Ico B0 n, ((b : ℝ) - 1) * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans hB0 hn
    have hlog : Real.log ((n : ℝ) + 1 + 1) - Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) by positivity)
      have e : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        field_simp; ring
      linarith
    have key : ((n : ℝ) - 1) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) =
        2 / ((n : ℝ) + 1) - 1 / (n : ℝ) := by
      field_simp; ring
    push_cast
    rw [key]
    have h2 : 2 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    linarith

/-- **The lower natural density is at most the logarithmic density.** -/
theorem exists_ratio_le_logDensity {S : Set ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hT : Tendsto (fun B : ℕ => (∑ b ∈ Finset.Ico 2 B,
      S.indicator (fun b : ℕ => (1 : ℝ) / b) b) / Real.log B) atTop (𝓝 lam))
    {ε : ℝ} (hε : 0 < ε) (B0 : ℕ) :
    ∃ B, B0 ≤ B ∧ 2 ≤ B ∧ ((S ∩ Set.Icc 2 B).ncard : ℝ) / ((B : ℝ) - 1) ≤ lam + ε := by
  by_contra hcon
  push Not at hcon
  set B1 := max B0 2 with hB1
  have hB1_2 : 2 ≤ B1 := le_max_right _ _
  set α := lam + ε with hα
  have hα0 : 0 < α := by linarith
  set C : ℕ → ℝ := fun n => ∑ b ∈ Finset.Icc 2 n, S.indicator (fun _ => (1 : ℝ)) b with hCdef
  set T : ℕ → ℝ := fun n => ∑ b ∈ Finset.Ico 2 n, S.indicator (fun b : ℕ => (1 : ℝ) / b) b
    with hTdef
  have hC : ∀ n, B1 ≤ n → α * ((n : ℝ) - 1) ≤ C n := by
    intro n hn
    have h2n : 2 ≤ n := le_trans hB1_2 hn
    have h := hcon n (le_trans (le_max_left _ _) hn) h2n
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2n
      linarith
    rw [lt_div_iff₀ hpos, ncard_eq_sum] at h
    show α * ((n : ℝ) - 1) ≤ C n
    simp only [hCdef]; linarith
  have hC0 : ∀ n, 0 ≤ C n := fun n =>
    Finset.sum_nonneg fun b _ => Set.indicator_nonneg (fun _ _ => zero_le_one) b
  have hCzero : C 0 = 0 := by
    have e : Finset.Icc 2 0 = (∅ : Finset ℕ) := by decide
    simp [hCdef]
  -- `T (n+1) ≥ α (log (n+1) − log (B1+1) − 1)` for `n ≥ B1`
  have hlow : ∀ n, B1 ≤ n →
      α * (Real.log ((n : ℝ) + 1) - (Real.log ((B1 : ℝ) + 1) + 1)) ≤ T (n + 1) := by
    intro n hn
    have hid := abel_identity S n
    have hw : ∀ b : ℕ, 1 ≤ b → 0 ≤ 1 / (b : ℝ) - 1 / ((b : ℝ) + 1) := by
      intro b hb
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hnonneg : ∀ b ∈ Finset.range (n + 1), b ∉ Finset.Ico B1 (n + 1) →
        0 ≤ C b * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) := by
      intro b _ _
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [hCzero, zero_mul]
      · exact mul_nonneg (hC0 b) (hw b hb)
    have hsub : Finset.Ico B1 (n + 1) ⊆ Finset.range (n + 1) := by
      intro b hb; simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega
    have s1 := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    have s2 : ∑ b ∈ Finset.Ico B1 (n + 1), α * (((b : ℝ) - 1) * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1))) ≤
        ∑ b ∈ Finset.Ico B1 (n + 1), C b * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' := (Finset.mem_Ico.1 hb).1
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC b hb') (hw b (by omega))
    rw [← Finset.mul_sum] at s2
    have s3 := tele_lower B1 (by omega) (n + 1) (by omega)
    have hlast : 0 ≤ C n / ((n : ℝ) + 1) := div_nonneg (hC0 n) (by positivity)
    have hTn : T (n + 1) = ∑ b ∈ Finset.range (n + 1), C b * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) +
        C n / ((n : ℝ) + 1) := hid
    have hmono : Real.log ((n : ℝ) + 1) ≤ Real.log (((n + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hB1inv : 1 / (B1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ B1)
    have hinv : 0 ≤ 1 / (((n + 1 : ℕ) : ℝ)) := by positivity
    have hs3 : Real.log ((n : ℝ) + 1) - (Real.log ((B1 : ℝ) + 1) + 1) ≤
        ∑ b ∈ Finset.Ico B1 (n + 1), ((b : ℝ) - 1) * (1 / (b : ℝ) - 1 / ((b : ℝ) + 1)) := by
      linarith
    have := mul_le_mul_of_nonneg_left hs3 hα0.le
    linarith
  -- contradiction with the log-density limit
  set K := Real.log ((B1 : ℝ) + 1) + 1 with hK
  have hlogT : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ev1 : ∀ᶠ n : ℕ in atTop, T n / Real.log n < lam + ε / 2 :=
    hT.eventually (gt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ n : ℕ in atTop, (2 * α * K + ε) / ε ≤ Real.log n :=
    hlogT.eventually_ge_atTop _
  obtain ⟨n, h1, h2, h3⟩ := (ev1.and (ev2.and (eventually_ge_atTop (B1 + 1)))).exists
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hlow' := hlow k (by omega)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log ((B1 : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B1])
    linarith
  have hmul := (div_le_iff₀ hε).1 h2
  have hlogpos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by
    have : 0 ≤ 2 * α * K := by positivity
    have : 0 < (2 * α * K + ε) / ε := by positivity
    linarith
  rw [div_lt_iff₀ hlogpos] at h1
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h1 hmul
  have e1 : α * (Real.log ((k : ℝ) + 1) - K) =
      lam * Real.log ((k : ℝ) + 1) + ε * Real.log ((k : ℝ) + 1) - α * K := by
    rw [hα]; ring
  have e2 : (lam + ε / 2) * Real.log ((k : ℝ) + 1) =
      lam * Real.log ((k : ℝ) + 1) + ε * Real.log ((k : ℝ) + 1) / 2 := by ring
  have e3 : Real.log ((k : ℝ) + 1) * ε = ε * Real.log ((k : ℝ) + 1) := by ring
  have e4 : 2 * α * K = 2 * (α * K) := by ring
  linarith

/-! ### The theorem -/

set_option maxHeartbeats 1000000 in
theorem oscillation_lower_proof : OscillationLower := by
  intro N hN ε hε B₀
  have hN1 : 1 ≤ N := by omega
  set S : Set ℕ := {b | PersistentBase N b} with hSdef
  set lam : ℝ := (volume (persistentSet N)).toReal with hlam
  have hlam0 : 0 ≤ lam := ENNReal.toReal_nonneg
  set F : ℕ := ⌊(N : ℝ) * Real.log N⌋₊ with hF
  have hMF : (arcM N : ℝ) = (F : ℝ) + 1 := by unfold arcM; push_cast; rfl
  set M : ℝ := (arcM N : ℝ) with hMdef
  have hM1 : (1 : ℝ) ≤ M := by rw [hMF]; linarith [Nat.cast_nonneg (α := ℝ) F]
  set s : ℝ := M / (M + 1) with hs
  set e : ℝ := 1 / M with he
  set σ : ℝ := (10 : ℝ) ^ s with hσ
  set A : ℝ := (10 : ℝ) ^ (1 + e) with hA
  set κ : ℝ := (10 : ℝ) ^ (-(1 / ((F : ℝ) + 1) + 1 / ((F : ℝ) + 2))) with hκ
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  have he0 : 0 < e := by positivity
  have hσ1 : 1 ≤ σ := Real.one_le_rpow (by norm_num) hs0
  have hA10 : 10 ≤ A := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
      (show (1 : ℝ) ≤ 1 + e by linarith)
    simpa [hA] using this
  have hσA : σ < A := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hκeq : κ = σ / A := by
    rw [hκ, hσ, hA, ← Real.rpow_sub (by norm_num)]
    congr 1
    rw [hs, he, hMF]
    have : (0 : ℝ) < (F : ℝ) + 1 := by positivity
    field_simp; ring
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκeq, div_le_one (by linarith)]; exact hσA.le
  have hlog := log_density_eq_proof N
  set δ : ℝ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set B1' := max B₀ 2 with hB1'
  have hB1'2 : 2 ≤ B1' := le_max_right _ _
  set r : ℕ → ℝ := fun B => ((S ∩ Set.Icc 2 B).ncard : ℝ) / ((B : ℝ) - 1) with hr
  have hr0 : ∀ B, 2 ≤ B → 0 ≤ r B := by
    intro B hB
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hr1 : ∀ B, 2 ≤ B → r B ≤ 1 := by
    intro B hB
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
    have hc : ((S ∩ Set.Icc 2 B).ncard : ℝ) ≤ (B : ℝ) - 1 := by
      have := ncard_inter_Icc_le S B
      have h' : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← h']; exact_mod_cast this
    exact (div_le_one (by linarith)).2 hc
  -- infimum of `r` on the tail `B ≥ B1'`
  set R : Set ℝ := r '' {B | B1' ≤ B} with hR
  have hRne : R.Nonempty := ⟨r B1', B1', show B1' ≤ B1' from le_rfl, rfl⟩
  have hRbdd : BddBelow R := ⟨0, by rintro _ ⟨B, hB, rfl⟩; exact hr0 B (le_trans hB1'2 hB)⟩
  set L := sInf R with hL
  have hLle : ∀ B, B1' ≤ B → L ≤ r B := fun B hB => csInf_le hRbdd ⟨B, hB, rfl⟩
  have hL0 : 0 ≤ L := le_csInf hRne (by rintro _ ⟨B, hB, rfl⟩; exact hr0 B (le_trans hB1'2 hB))
  have hLlam : L ≤ lam + δ := by
    obtain ⟨B, hB, -, hBr⟩ := exists_ratio_le_logDensity hlam0 hlog hδ0 B1'
    exact (hLle B hB).trans hBr
  obtain ⟨_, ⟨Bl, hBl, rfl⟩, hBlt⟩ := exists_lt_of_csInf_lt hRne (lt_add_of_pos_right L hδ0)
  -- choose the decade
  set Kp : ℝ := (B1' : ℝ) + 2 + (2 + 2 * δ) / δ + 1 / δ + 2 / (A - σ) with hKp
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt Kp (by norm_num : (1 : ℝ) < 10)
  set P : ℝ := (10 : ℝ) ^ m with hP
  have hP0 : 0 < P := by positivity
  have hAσ : 0 < A - σ := by linarith
  have hPa : (B1' : ℝ) + 2 ≤ P := by
    have : 0 ≤ (2 + 2 * δ) / δ + 1 / δ + 2 / (A - σ) := by positivity
    linarith
  have hPb : (2 + 2 * δ) / δ ≤ P := by
    have : 0 ≤ (B1' : ℝ) + 2 + 1 / δ + 2 / (A - σ) := by positivity
    linarith
  have hPc : 1 / δ + 2 ≤ P := by
    have : 0 ≤ (B1' : ℝ) + (2 + 2 * δ) / δ + 2 / (A - σ) := by positivity
    linarith
  have hPd : 2 / (A - σ) ≤ P := by
    have : 0 ≤ (B1' : ℝ) + 2 + (2 + 2 * δ) / δ + 1 / δ := by positivity
    linarith
  have hσP : (10 : ℝ) ^ ((m : ℝ) + M / (M + 1)) = σ * P := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, hσ, hs]; ring
  have hAP : (10 : ℝ) ^ ((m : ℝ) + 1 + 1 / M) = A * P := by
    rw [add_assoc, Real.rpow_add (by norm_num), Real.rpow_natCast, hA, he]; ring
  set B1 : ℕ := ⌊σ * P⌋₊ with hB1
  set B2 : ℕ := ⌈A * P⌉₊ - 1 with hB2
  have hσP0 : 0 ≤ σ * P := by positivity
  have hB1le : (B1 : ℝ) ≤ σ * P := Nat.floor_le hσP0
  have hB1gt : σ * P - 1 < (B1 : ℝ) := Nat.sub_one_lt_floor _
  have hceil1 : 1 ≤ ⌈A * P⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hB2cast : (B2 : ℝ) = (⌈A * P⌉₊ : ℝ) - 1 := by
    rw [hB2, Nat.cast_sub hceil1]; simp
  have hB2ge : A * P - 1 ≤ (B2 : ℝ) := by
    rw [hB2cast]; linarith [Nat.le_ceil (A * P)]
  have hB2lt : (B2 : ℝ) < A * P := by
    rw [hB2cast]; linarith [Nat.ceil_lt_add_one (show 0 ≤ A * P by positivity)]
  -- `B1 ≥ B1'`
  have hB1ge : B1' ≤ B1 := by
    have hσPP : P ≤ σ * P := le_mul_of_one_le_left hP0.le hσ1
    have : (B1' : ℝ) < (B1 : ℝ) + 1 := by linarith
    exact_mod_cast Nat.lt_add_one_iff.1 (by exact_mod_cast this)
  have hB1_2 : 2 ≤ B1 := le_trans hB1'2 hB1ge
  -- `B1 < B2`
  have hgap : 2 ≤ (A - σ) * P := by
    have := (div_le_iff₀ hAσ).1 hPd; linarith
  have hB12 : (B1 : ℝ) + 1 ≤ (B2 : ℝ) := by
    have : (A - σ) * P = A * P - σ * P := by ring
    linarith
  have hB12n : B1 ≤ B2 := by
    have : (B1 : ℝ) ≤ B2 := by linarith
    exact_mod_cast this
  -- the window is persistent
  have hS : ∀ b, B1 < b → b ≤ B2 → b ≠ 10 ^ (m + 1) → b ∈ S := by
    intro b hb1 hb2 hbp
    apply persistentBase_of_arc hN1
    · rw [hσP]; exact (Nat.floor_lt hσP0).1 hb1
    · rw [hAP]
      have : b < ⌈A * P⌉₊ := by omega
      exact Nat.lt_ceil.1 this
    · exact hbp
  have hjump := count_jump (by omega : 1 ≤ B1) hB12n hS
  -- the algebra
  set c1 : ℝ := ((S ∩ Set.Icc 2 B1).ncard : ℝ) with hc1
  set c2 : ℝ := ((S ∩ Set.Icc 2 B2).ncard : ℝ) with hc2
  set D1 : ℝ := (B1 : ℝ) - 1 with hD1def
  set D2 : ℝ := (B2 : ℝ) - 1 with hD2def
  have hD1 : 0 < D1 := by
    have : (2 : ℝ) ≤ B1 := by exact_mod_cast hB1_2
    linarith
  have hD2 : 0 < D2 := by linarith
  have hr1def : r B1 = c1 / D1 := rfl
  have hr2def : r B2 = c2 / D2 := rfl
  have hrB1L : L ≤ c1 / D1 := hLle B1 hB1ge
  have hrB1one : c1 / D1 ≤ 1 := hr1 B1 hB1_2
  -- `D1 / D2 ≤ κ + δ` and `1 / D2 ≤ δ`
  have hD2ge : A * P - 2 ≤ D2 := by linarith
  have hq : D1 / D2 ≤ κ + δ := by
    rw [div_le_iff₀ hD2]
    have h1 : D1 ≤ σ * P - 1 := by linarith
    have hκA : κ * A = σ := by rw [hκeq]; field_simp
    have hδP : 2 + 2 * δ ≤ δ * P := by
      have := (div_le_iff₀ hδ0).1 hPb; linarith
    have hAP' : P ≤ A * P := le_mul_of_one_le_left hP0.le (by linarith)
    have hδAP : δ * P ≤ δ * (A * P) := mul_le_mul_of_nonneg_left hAP' hδ0.le
    have hexp : (κ + δ) * (A * P - 2) = (κ * A) * P - 2 * κ + δ * (A * P) - 2 * δ := by ring
    rw [hκA] at hexp
    have hk : σ * P - 1 ≤ (κ + δ) * (A * P - 2) := by rw [hexp]; linarith
    have hk2 : (κ + δ) * (A * P - 2) ≤ (κ + δ) * D2 :=
      mul_le_mul_of_nonneg_left hD2ge (add_nonneg hκ0 hδ0.le)
    have hk3 : D2 * (κ + δ) = (κ + δ) * D2 := mul_comm _ _
    linarith
  have hq0 : 0 ≤ D1 / D2 := by positivity
  have hinv : 1 / D2 ≤ δ := by
    rw [div_le_iff₀ hD2]
    have h1 := (div_le_iff₀ hδ0).1 (show 1 / δ ≤ P - 2 by linarith)
    have hPA : P - 2 ≤ D2 := by
      have : P ≤ A * P := le_mul_of_one_le_left hP0.le (by linarith)
      linarith
    have h2 : (P - 2) * δ ≤ D2 * δ := mul_le_mul_of_nonneg_right hPA hδ0.le
    linarith
  -- `r B2 ≥ 1 − (1 − r B1) (D1/D2) − 1/D2`
  have hr2 : 1 - (1 - c1 / D1) * (D1 / D2) - 1 / D2 ≤ c2 / D2 := by
    have : (c1 + (D2 - D1) - 1) / D2 ≤ c2 / D2 := by
      apply div_le_div_of_nonneg_right _ hD2.le
      have : (B2 : ℝ) - B1 = D2 - D1 := by rw [hD1def, hD2def]; ring
      linarith
    have e : (c1 + (D2 - D1) - 1) / D2 = 1 - (1 - c1 / D1) * (D1 / D2) - 1 / D2 := by
      field_simp; ring
    linarith
  have hx0 : 0 ≤ 1 - c1 / D1 := by linarith
  have hxL : 1 - c1 / D1 ≤ 1 - L := by linarith
  have hprod : (1 - c1 / D1) * (D1 / D2) ≤ (1 - L) * (κ + δ) :=
    mul_le_mul hxL hq hq0 (by linarith)
  have hL1 : L ≤ 1 := hrB1L.trans hrB1one
  refine ⟨Bl, B2, le_trans (le_max_left _ _) hBl, ?_, ?_⟩
  · have : B1' ≤ B2 := le_trans hB1ge hB12n
    exact le_trans (le_max_left _ _) this
  · suffices key : (1 - κ) * (1 - lam) - ε ≤ c2 / D2 - r Bl by exact key
    have hfin1 : (1 - lam - δ) * (1 - κ) ≤ (1 - L) * (1 - κ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hfin2 : (1 - L) * δ ≤ δ := by
      have := mul_nonneg hL0 hδ0.le
      linarith [show (1 - L) * δ = δ - L * δ by ring]
    have hfin3 : δ * (1 - κ) ≤ δ := by
      have := mul_nonneg hδ0.le hκ0
      linarith [show δ * (1 - κ) = δ - δ * κ by ring]
    have e1 : (1 - lam - δ) * (1 - κ) = (1 - κ) * (1 - lam) - δ * (1 - κ) := by ring
    have e2 : (1 - L) * (κ + δ) = (1 - L) - (1 - L) * (1 - κ) + (1 - L) * δ := by ring
    have e3 : ε = 4 * δ := by rw [hδ]; ring
    linarith

end Principia.MathDB.P373701
