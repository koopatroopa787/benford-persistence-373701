module

public import Benford373701.Convergent
public import Benford373701.Cylinders

@[expose] public section

/-!
# Module A: the persistent bases have no natural density (`NoNaturalDensity`)

Following the AI solution (two intervals of `θ = fract (log₁₀ b)` that repeat in every decade):
* `J₊ = (N²/(N²+1), 1)`: every base there is persistent (`persistent_of_mem_Jplus`).
* `J₋ = (g − ρ, g + ρ)`, `g = (√5−1)/2`, `ρ = 3^{-(N+1)}/20`: the first `N+1` partial quotients are
  all `1` (the Gauss map expands by less than `3` near its fixed point `g`), so `q_{N+1} > N` and
  `not_persistent_of_all_ones` applies.
* Counting on `⌊κ 10^m⌋` (`tendsto_scaled`): `J₊` forces `δ ≥ 1` and `J₋` forces `δ = 0`.
-/

namespace Principia.MathDB.P373701

open Filter Topology

/-! ### Only the fractional part matters -/

theorem gaussOrbit_fract (θ : ℝ) : ∀ k, gaussOrbit (Int.fract θ) k = gaussOrbit θ k
  | 0 => by show Int.fract (Int.fract θ) = Int.fract θ; exact Int.fract_fract θ
  | k + 1 => by
      show Int.fract (1 / gaussOrbit (Int.fract θ) k) = Int.fract (1 / gaussOrbit θ k)
      rw [gaussOrbit_fract θ k]

theorem pq_fract (θ : ℝ) : pq (Int.fract θ) = pq θ := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
      show ⌊1 / gaussOrbit (Int.fract θ) k⌋₊ = ⌊1 / gaussOrbit θ k⌋₊
      rw [gaussOrbit_fract]

/-! ### Locating `fract (log₁₀ b)` -/

theorem fract_logb_mem {b m : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1)
    (h1 : (10 : ℝ) ^ ((m : ℝ) + s) < b) (h2 : (b : ℝ) < 10 ^ ((m : ℝ) + t)) :
    s < Int.fract (Real.logb 10 b) ∧ Int.fract (Real.logb 10 b) < t ∧
      (m : ℝ) < Real.logb 10 b ∧ Real.logb 10 b < m + 1 := by
  have hb : (0 : ℝ) < b := lt_trans (by positivity) h1
  have l1 : (m : ℝ) + s < Real.logb 10 b := (Real.lt_logb_iff_rpow_lt (by norm_num) hb).2 h1
  have l2 : Real.logb 10 b < (m : ℝ) + t := (Real.logb_lt_iff_lt_rpow (by norm_num) hb).2 h2
  have hfl : ⌊Real.logb 10 b⌋ = m := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfr : Int.fract (Real.logb 10 b) = Real.logb 10 b - m := by
    rw [Int.fract, hfl]; push_cast; ring
  rw [hfr]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A base strictly inside a decade has irrational `log₁₀`. -/
theorem irrational_logb {b m : ℕ} (hb2 : 2 ≤ b) (h1 : (m : ℝ) < Real.logb 10 b)
    (h2 : Real.logb 10 b < m + 1) : Irrational (Real.logb 10 b) := by
  rintro ⟨r, hr⟩
  have hbR : (0 : ℝ) < b := by positivity
  have hpow : (10 : ℝ) ^ (r : ℝ) = b := by
    rw [hr, Real.rpow_logb (by norm_num) (by norm_num) hbR]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := by rw [hr]; linarith
    exact_mod_cast this
  have hnum : 0 < r.num := Rat.num_pos.2 hr0
  have hnR : (r.num : ℝ) = (r.num.toNat : ℕ) := by
    have := Int.toNat_of_nonneg hnum.le
    exact_mod_cast this.symm
  have hden : (b : ℝ) ^ r.den = 10 ^ r.num.toNat := by
    rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (r : ℝ) * r.den = (r.num.toNat : ℕ) := by
      rw [← hnR]; exact_mod_cast Rat.mul_den_eq_num r
    rw [this, Real.rpow_natCast]
  have hdenN : b ^ r.den = 10 ^ r.num.toNat := by exact_mod_cast hden
  have hcop : Nat.Coprime r.num.toNat r.den := by
    have := r.reduced
    rwa [show r.num.natAbs = r.num.toNat by omega] at this
  have hd1 := denominator_one_of_pow_eq b r.num.toNat r.den hb2 hdenN hcop
  have hint : ((r.num : ℚ) : ℝ) = Real.logb 10 b := by
    rw [(Rat.den_eq_one_iff r).1 hd1, hr]
  push_cast at hint
  rw [← hint] at h1 h2
  have e1 : (m : ℤ) < r.num := by exact_mod_cast h1
  have e2 : r.num < (m : ℤ) + 1 := by exact_mod_cast h2
  omega

/-! ### The golden-ratio cylinder -/

/-- `g = (√5 − 1)/2`, the fixed point of the Gauss map on `(1/2, 1)`. -/
noncomputable def gold : ℝ := (Real.sqrt 5 - 1) / 2

theorem gold_bounds : 0.61 < gold ∧ gold < 0.65 ∧ gold * gold + gold = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ?_⟩ <;> unfold gold
  · nlinarith
  · nlinarith
  · nlinarith

theorem gauss_step_near_gold {x ε : ℝ} (hε : ε ≤ 1 / 20) (hx : |x - gold| < ε) :
    ⌊1 / x⌋₊ = 1 ∧ |Int.fract (1 / x) - gold| < 3 * ε := by
  obtain ⟨g1, g2, g3⟩ := gold_bounds
  have hx' := abs_lt.1 hx
  have hxpos : 0 < x := by linarith [hx'.1]
  have hi1 : 1 ≤ 1 / x := by rw [le_div_iff₀ hxpos]; linarith [hx'.2]
  have hi2 : 1 / x < 2 := by rw [div_lt_iff₀ hxpos]; linarith [hx'.1]
  have hfl : ⌊1 / x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; push_cast; exact ⟨hi1, by linarith⟩
  refine ⟨hfl, ?_⟩
  have hfr : Int.fract (1 / x) = 1 / x - 1 := by
    have : ⌊1 / x⌋ = 1 := by rw [Int.floor_eq_iff]; push_cast; exact ⟨hi1, by linarith⟩
    rw [Int.fract, this]; push_cast; ring
  rw [hfr]
  have hxg : 0 < x * gold := by nlinarith
  have hxinv : 1 / x * x = 1 := by field_simp
  have key : 1 / x - 1 - gold = (gold - x) / (x * gold) := by
    rw [eq_div_iff hxg.ne']
    linear_combination gold * hxinv - x * g3
  rw [key, abs_div, abs_of_pos hxg, abs_sub_comm, div_lt_iff₀ hxg]
  have h3 : 1 < 3 * (x * gold) := by nlinarith [hx'.1]
  have hε0 : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hx
  nlinarith

theorem orbit_near_gold {θ : ℝ} (L : ℕ) (h01 : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : |θ - gold| < (1 / 20) / 3 ^ L) :
    ∀ k, k ≤ L → |gaussOrbit θ k - gold| < (1 / 20) * 3 ^ k / 3 ^ L
  | 0, _ => by
      show |Int.fract θ - gold| < (1 / 20) * 3 ^ 0 / 3 ^ L
      rw [Int.fract_eq_self.2 ⟨h01.1.le, h01.2⟩, pow_zero, mul_one]; exact hθ
  | k + 1, hk => by
      have ih := orbit_near_gold L h01 hθ k (by omega)
      have hε : (1 / 20 : ℝ) * 3 ^ k / 3 ^ L ≤ 1 / 20 := by
        rw [div_le_iff₀ (by positivity)]
        have : (3 : ℝ) ^ k ≤ 3 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      have hstep := (gauss_step_near_gold hε ih).2
      show |Int.fract (1 / gaussOrbit θ k) - gold| < _
      calc _ < 3 * ((1 / 20 : ℝ) * 3 ^ k / 3 ^ L) := hstep
        _ = _ := by rw [pow_succ]; ring

theorem pq_eq_one_near_gold {θ : ℝ} (L : ℕ) (h01 : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : |θ - gold| < (1 / 20) / 3 ^ L) : ∀ j, 1 ≤ j → j ≤ L → pq θ j = 1 := by
  intro j hj1 hjL
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have ih := orbit_near_gold L h01 hθ k (by omega)
  have hε : (1 / 20 : ℝ) * 3 ^ k / 3 ^ L ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    have : (3 : ℝ) ^ k ≤ 3 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  exact (gauss_step_near_gold hε ih).1

/-- The radius of the non-persistent window at depth `N`. -/
noncomputable def rho (N : ℕ) : ℝ := (1 / 20) / 3 ^ (N + 1)

theorem rho_pos (N : ℕ) : 0 < rho N := by unfold rho; positivity

theorem rho_le (N : ℕ) : rho N ≤ 1 / 20 := by
  unfold rho
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ 3 ^ (N + 1) := one_le_pow₀ (by norm_num)
  nlinarith

theorem not_persistent_near_gold {N : ℕ} (hN : 3 ≤ N) {θ : ℝ} (hθ : Irrational θ)
    (h01 : θ ∈ Set.Ioo (0 : ℝ) 1) (hnear : |θ - gold| < rho N) : ¬ Persistent N (pq θ) := by
  apply not_persistent_of_all_ones N (N + 1) (pq θ) hN (pq_pos hθ)
    (pq_eq_one_near_gold (N + 1) h01 hnear)
  have := le_qden _ (pq_pos hθ) (N + 1)
  omega

/-! ### The two families of bases -/

theorem persistentBase_of_Jplus {N m b : ℕ} (hN : 1 ≤ N)
    (h1 : (10 : ℝ) ^ ((m : ℝ) + ((N ^ 2 : ℕ) : ℝ) / ((N ^ 2 : ℕ) + 1)) < b)
    (h2 : (b : ℝ) < 10 ^ ((m : ℝ) + 1)) : PersistentBase N b := by
  obtain ⟨hs, ht, -, -⟩ := fract_logb_mem (by positivity) le_rfl h1 h2
  unfold PersistentBase
  rw [← pq_fract]
  exact persistent_of_mem_Jplus hN hs ht

theorem not_persistentBase_near_gold {N m b : ℕ} (hN : 3 ≤ N) (hb : 2 ≤ b)
    (h1 : (10 : ℝ) ^ ((m : ℝ) + (gold - rho N)) < b)
    (h2 : (b : ℝ) < 10 ^ ((m : ℝ) + (gold + rho N))) : ¬ PersistentBase N b := by
  obtain ⟨g1, g2, -⟩ := gold_bounds
  have hr := rho_le N
  have hr0 := rho_pos N
  obtain ⟨hs, ht, hm1, hm2⟩ := fract_logb_mem (by linarith) (by linarith) h1 h2
  have hirr : Irrational (Int.fract (Real.logb 10 b)) := by
    show Irrational (Real.logb 10 b - ⌊Real.logb 10 b⌋)
    exact (irrational_logb hb hm1 hm2).sub_intCast _
  unfold PersistentBase
  rw [← pq_fract]
  refine not_persistent_near_gold hN hirr ⟨by linarith, by linarith⟩ ?_
  rw [abs_lt]; constructor <;> linarith

/-! ### Counting -/

theorem ncard_split (S : Set ℕ) {B1 B2 : ℕ} (h1 : 1 ≤ B1) (h : B1 ≤ B2) :
    (S ∩ Set.Icc 2 B2).ncard = (S ∩ Set.Icc 2 B1).ncard + (S ∩ Set.Ioc B1 B2).ncard := by
  have hU : S ∩ Set.Icc 2 B2 = (S ∩ Set.Icc 2 B1) ∪ (S ∩ Set.Ioc B1 B2) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨hs, hx1, hx2⟩
      by_cases hx : x ≤ B1
      · exact Or.inl ⟨hs, hx1, hx⟩
      · exact Or.inr ⟨hs, by omega, hx2⟩
    · rintro (⟨hs, hx1, hx2⟩ | ⟨hs, hx1, hx2⟩)
      · exact ⟨hs, hx1, by omega⟩
      · exact ⟨hs, by omega, hx2⟩
  rw [hU, Set.ncard_union_eq _ ((Set.finite_Icc 2 B1).subset Set.inter_subset_right)
    ((Set.finite_Ioc B1 B2).subset Set.inter_subset_right)]
  rw [Set.disjoint_left]
  rintro x ⟨-, -, hx⟩ ⟨-, hx', -⟩
  omega

theorem tendsto_scaled {S : Set ℕ} {δ κ : ℝ} (hS : HasNatDensity S δ) (B : ℕ → ℕ)
    (hge : ∀ m, 10 ^ m ≤ B m) (hlo : ∀ m, κ * 10 ^ m - 1 < (B m : ℝ))
    (hhi : ∀ m, (B m : ℝ) ≤ κ * 10 ^ m) :
    Tendsto (fun m : ℕ => ((S ∩ Set.Icc 2 (B m)).ncard : ℝ) / 10 ^ m) atTop (𝓝 (δ * κ)) := by
  have hBtend : Tendsto B atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) tendsto_id
    exact (Nat.lt_pow_self (by norm_num : 1 < 10)).le.trans (hge m)
  have h1 := hS.comp hBtend
  have hR : Tendsto (fun m : ℕ => ((B m : ℝ) - 1) / 10 ^ m) atTop (𝓝 κ) := by
    have hz : Tendsto (fun m : ℕ => κ - 2 * (1 / 10 : ℝ) ^ m) atTop (𝓝 κ) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
        (by norm_num)).const_mul 2
      simpa using (tendsto_const_nhds (x := κ)).sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds (fun m => ?_)
      (fun m => ?_)
    · have hp : (0 : ℝ) < 10 ^ m := by positivity
      have hl := hlo m
      have hpm : (1 / 10 : ℝ) ^ m * 10 ^ m = 1 := by rw [← mul_pow]; norm_num
      show κ - 2 * (1 / 10 : ℝ) ^ m ≤ ((B m : ℝ) - 1) / 10 ^ m
      rw [le_div_iff₀ hp]
      nlinarith
    · have hp : (0 : ℝ) < 10 ^ m := by positivity
      show ((B m : ℝ) - 1) / 10 ^ m ≤ κ
      rw [div_le_iff₀ hp]; linarith [hhi m]
  refine (h1.mul hR).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h10 : (10 : ℝ) ≤ B m := by
    have a := hge m
    have b : (10 : ℕ) ≤ 10 ^ m := Nat.le_self_pow (by omega) 10
    exact_mod_cast b.trans a
  have hne : (B m : ℝ) - 1 ≠ 0 := by linarith
  simp only [Function.comp_apply]
  field_simp

theorem cast_sub_ge (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

/-! ### The theorem -/

theorem no_natural_density_proof : NoNaturalDensity := by
  rintro N hN ⟨δ, hS⟩
  set S : Set ℕ := {b | PersistentBase N b} with hSdef
  -- generic facts about `B_κ(m) = ⌊κ 10^m⌋₊`
  have hge : ∀ κ : ℝ, 1 ≤ κ → ∀ m : ℕ, 10 ^ m ≤ ⌊κ * 10 ^ m⌋₊ := fun κ hκ m =>
    Nat.le_floor (by push_cast; nlinarith [pow_pos (show (0 : ℝ) < 10 by norm_num) m])
  have hlo : ∀ κ : ℝ, ∀ m : ℕ, κ * 10 ^ m - 1 < (⌊κ * 10 ^ m⌋₊ : ℝ) := fun κ m =>
    Nat.sub_one_lt_floor _
  have hhi : ∀ κ : ℝ, 0 ≤ κ → ∀ m : ℕ, (⌊κ * 10 ^ m⌋₊ : ℝ) ≤ κ * 10 ^ m := fun κ hκ m =>
    Nat.floor_le (by positivity)
  have lim : ∀ κ : ℝ, 1 ≤ κ → Tendsto (fun m : ℕ =>
      ((S ∩ Set.Icc 2 ⌊κ * 10 ^ m⌋₊).ncard : ℝ) / 10 ^ m) atTop (𝓝 (δ * κ)) :=
    fun κ hκ => tendsto_scaled hS _ (hge κ hκ) (hlo κ) (hhi κ (by linarith))
  have hrpow : ∀ (s : ℝ) (m : ℕ), (10 : ℝ) ^ ((m : ℝ) + s) = (10 : ℝ) ^ s * 10 ^ m := by
    intro s m; rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; ring
  ------------------------------------------------------------------ `J₊` gives `δ ≥ 1`
  set a : ℝ := ((N ^ 2 : ℕ) : ℝ) / ((N ^ 2 : ℕ) + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one (by positivity)]; linarith
  set κa : ℝ := (10 : ℝ) ^ a with hκa
  have hκa1 : 1 ≤ κa := Real.one_le_rpow (by norm_num) ha0
  have hκa10 : κa < 10 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) ha1
    simpa using this
  have hplus : ∀ m : ℕ, (10 - κa) - (1 / 10 : ℝ) ^ m ≤
      ((S ∩ Set.Icc 2 ⌊(10 : ℝ) * 10 ^ m⌋₊).ncard : ℝ) / 10 ^ m -
        ((S ∩ Set.Icc 2 ⌊κa * 10 ^ m⌋₊).ncard : ℝ) / 10 ^ m := by
    intro m
    have hp : (0 : ℝ) < 10 ^ m := by positivity
    set B1 := ⌊κa * 10 ^ m⌋₊ with hB1
    set B2 := ⌊(10 : ℝ) * 10 ^ m⌋₊ with hB2
    have hB2e : B2 = 10 ^ (m + 1) := by
      rw [hB2, show (10 : ℝ) * 10 ^ m = ((10 ^ (m + 1) : ℕ) : ℝ) by push_cast; ring]
      exact Nat.floor_natCast _
    have hB1le : B1 ≤ B2 := Nat.floor_le_floor (by nlinarith)
    have hB11 : 1 ≤ B1 := le_trans (Nat.one_le_pow _ _ (by norm_num)) (hge κa hκa1 m)
    rw [ncard_split S hB11 hB1le]
    have hsub : Set.Ioo B1 B2 ⊆ S ∩ Set.Ioc B1 B2 := by
      intro b hb
      refine ⟨?_, hb.1, hb.2.le⟩
      show PersistentBase N b
      apply persistentBase_of_Jplus (m := m) (by omega)
      · rw [hrpow]
        have hfl := Nat.lt_floor_add_one (κa * 10 ^ m)
        have hb1 : (B1 : ℝ) + 1 ≤ b := by exact_mod_cast hb.1
        rw [← hB1] at hfl
        linarith
      · have : (10 : ℝ) ^ ((m : ℝ) + 1) = ((10 ^ (m + 1) : ℕ) : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]; push_cast; ring
        rw [this]
        have := hb.2; rw [hB2e] at this
        exact_mod_cast this
    have hcard : ((Set.Ioo B1 B2).ncard : ℝ) ≤ ((S ∩ Set.Ioc B1 B2).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Ioc B1 B2).subset Set.inter_subset_right)
    have hIoo : (Set.Ioo B1 B2).ncard = B2 - B1 - 1 := by
      rw [← Finset.coe_Ioo, Set.ncard_coe_finset, Nat.card_Ioo]
    rw [hIoo] at hcard
    have hc1 := cast_sub_ge (B2 - B1) 1
    have hc2 := cast_sub_ge B2 B1
    have hB1r : (B1 : ℝ) ≤ κa * 10 ^ m := hhi κa (by linarith) m
    have hB2r : (B2 : ℝ) = 10 * 10 ^ m := by rw [hB2e]; push_cast; ring
    have hpm : (1 / 10 : ℝ) ^ m * 10 ^ m = 1 := by rw [← mul_pow]; norm_num
    push_cast
    rw [← sub_div, le_div_iff₀ hp]
    push_cast at hc1
    nlinarith
  have hδ1 : 1 ≤ δ := by
    have hL : Tendsto (fun m : ℕ => (10 - κa) - (1 / 10 : ℝ) ^ m) atTop (𝓝 (10 - κa)) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10)
        (by norm_num))
      simpa using (tendsto_const_nhds (x := 10 - κa)).sub this
    have hR := (lim 10 (by norm_num)).sub (lim κa hκa1)
    have := le_of_tendsto_of_tendsto' hL hR hplus
    nlinarith
  ------------------------------------------------------------------ `J₋` gives `δ = 0`
  obtain ⟨g1, g2, -⟩ := gold_bounds
  have hr := rho_le N
  have hr0 := rho_pos N
  set κc : ℝ := (10 : ℝ) ^ (gold - rho N) with hκc
  set κd : ℝ := (10 : ℝ) ^ gold with hκd
  have hκc1 : 1 ≤ κc := Real.one_le_rpow (by norm_num) (by linarith)
  have hκcd : κc < κd := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hzero : ∀ m : ℕ,
      ((S ∩ Set.Icc 2 ⌊κd * 10 ^ m⌋₊).ncard : ℝ) / 10 ^ m -
        ((S ∩ Set.Icc 2 ⌊κc * 10 ^ m⌋₊).ncard : ℝ) / 10 ^ m = 0 := by
    intro m
    set B1 := ⌊κc * 10 ^ m⌋₊ with hB1
    set B2 := ⌊κd * 10 ^ m⌋₊ with hB2
    have hB1le : B1 ≤ B2 := Nat.floor_le_floor (by gcongr)
    have hB11 : 1 ≤ B1 := le_trans (Nat.one_le_pow _ _ (by norm_num)) (hge κc hκc1 m)
    have hempty : S ∩ Set.Ioc B1 B2 = ∅ := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hbS hb
      refine not_persistentBase_near_gold (m := m) hN (by have := hb.1; omega) ?_ ?_ hbS
      · rw [hrpow]
        have hfl := Nat.lt_floor_add_one (κc * 10 ^ m)
        have hb1 : (B1 : ℝ) + 1 ≤ b := by exact_mod_cast hb.1
        rw [← hB1] at hfl
        linarith
      · rw [hrpow]
        have hb2 : (b : ℝ) ≤ B2 := by exact_mod_cast hb.2
        have h2 := hhi κd (by positivity) m
        rw [← hB2] at h2
        have hlt : κd < (10 : ℝ) ^ (gold + rho N) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        have hp : (0 : ℝ) < 10 ^ m := by positivity
        nlinarith
    rw [ncard_split S hB11 hB1le, hempty, Set.ncard_empty]
    push_cast; ring
  have hδ0 : δ = 0 := by
    have hR := (lim κd (by linarith)).sub (lim κc hκc1)
    have h0 : Tendsto (fun m : ℕ =>
        ((S ∩ Set.Icc 2 ⌊κd * 10 ^ m⌋₊).ncard : ℝ) / 10 ^ m -
          ((S ∩ Set.Icc 2 ⌊κc * 10 ^ m⌋₊).ncard : ℝ) / 10 ^ m) atTop (𝓝 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    have := tendsto_nhds_unique hR h0
    have hd : δ * (κd - κc) = 0 := by linarith
    rcases mul_eq_zero.1 hd with h | h
    · exact h
    · linarith
  linarith

end Principia.MathDB.P373701
