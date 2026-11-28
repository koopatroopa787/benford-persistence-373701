module

public import Benford373701.Upper
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.Algebra.ContinuedFractions.Determinant

@[expose] public section

/-!
# Module B, part 2: the lower bound `2 S(N) / (N (log N + 2)) ≤ λ(S_N)` for `N ≥ 8`

Around each reduced `p/q ∈ [0,1]`, `q ≤ N`, take the interval of radius `ρ_q = 1/(q (N log N + 2q))`.
* **Persistence** (`persistent_of_near`): by Legendre, `p/q` is a convergent `p_n/q_n` with
  `q_n = q`; the exact error `|θ − p_n/q_n| = 1/(q_n (x_n⁻¹ q_n + q_{n-1}))` and
  `x_n⁻¹ < a_{n+1} + 1` then force `a_{n+1} q_n > N log N`.
* **Disjointness** (`ival_disjoint`): `|p/q − p'/q'| ≥ 1/(q q')`, and `ρ_q + ρ_{q'} ≤ 1/(q q')` once
  `log N ≥ 2`, i.e. `N ≥ 8`.
-/

namespace Principia.MathDB.P373701

open MeasureTheory Filter Topology Finset GenContFract

variable {θ : ℝ}

/-! ### The exact error of a convergent -/

theorem contsAux_succ_b (hθ : Irrational θ) (n : ℕ) :
    ((GenContFract.of θ).contsAux (n + 1)).b = qden (pq θ) n := by
  rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b]; exact (nums_dens hθ n).2

theorem contsAux_b_le (hθ : Irrational θ) (n : ℕ) :
    0 ≤ ((GenContFract.of θ).contsAux n).b ∧
      ((GenContFract.of θ).contsAux n).b ≤ qden (pq θ) n := by
  cases n with
  | zero => rw [zeroth_contAux_eq_one_zero]; simp
  | succ m =>
      rw [contsAux_succ_b hθ m]
      exact ⟨by positivity, by exact_mod_cast qden_le_succ _ (pq_pos hθ) m⟩

theorem abs_sub_convs_eq (hθ : Irrational θ) (n : ℕ) :
    |θ - (GenContFract.of θ).convs n| = 1 / (qden (pq θ) n *
      ((gaussOrbit θ n)⁻¹ * qden (pq θ) n + ((GenContFract.of θ).contsAux n).b)) := by
  obtain ⟨b, hb⟩ := stream_eq hθ n
  have h := sub_convs_eq hb
  simp only [(gaussOrbit_irrational hθ n).ne_zero, ite_false, contsAux_succ_b hθ n] at h
  rw [h]
  have hq : (0 : ℝ) < qden (pq θ) n := by exact_mod_cast qden_pos hθ n
  have hx : 0 < (gaussOrbit θ n)⁻¹ := inv_pos.2 (gaussOrbit_pos hθ n)
  have hpb := (contsAux_b_le hθ n).1
  have hD : 0 < (qden (pq θ) n : ℝ) *
      ((gaussOrbit θ n)⁻¹ * qden (pq θ) n + ((GenContFract.of θ).contsAux n).b) := by positivity
  rw [abs_div, abs_of_pos hD, abs_pow, abs_neg, abs_one, one_pow]

/-! ### Persistence near a reduced fraction -/

theorem coprime_num_den (hθ : Irrational θ) (n : ℕ) {z : ℤ}
    (hz : (GenContFract.of θ).nums n = z) : Nat.Coprime z.natAbs (qden (pq θ) n) := by
  obtain ⟨⟨z', hz'⟩, hd'⟩ := nums_dens hθ (n + 1)
  have hd := (nums_dens hθ n).2
  have hdet := SimpContFract.determinant (s := SimpContFract.of θ) (n := n) (not_terminatedAt hθ n)
  change (GenContFract.of θ).nums n * (GenContFract.of θ).dens (n + 1) -
      (GenContFract.of θ).dens n * (GenContFract.of θ).nums (n + 1) = (-1) ^ (n + 1) at hdet
  rw [hz, hz', hd, hd'] at hdet
  have hdetZ : z * (qden (pq θ) (n + 1) : ℤ) - (qden (pq θ) n : ℤ) * z' = (-1) ^ (n + 1) := by
    exact_mod_cast hdet
  have hcop : IsCoprime z (qden (pq θ) n : ℤ) := by
    refine ⟨(-1) ^ (n + 1) * (qden (pq θ) (n + 1) : ℤ), -((-1) ^ (n + 1) * z'), ?_⟩
    have hsq : ((-1 : ℤ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1) ^ (n + 1) * (qden (pq θ) (n + 1) : ℤ) * z + -((-1) ^ (n + 1) * z') * (qden (pq θ) n)
        = (-1) ^ (n + 1) * (z * qden (pq θ) (n + 1) - qden (pq θ) n * z') := by ring
      _ = 1 := by rw [hdetZ, hsq]
  have := Int.isCoprime_iff_gcd_eq_one.1 hcop
  simpa [Int.gcd] using this

theorem persistent_of_near {N q p : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hco : Nat.Coprime p q) (hθ : Irrational θ)
    (h : |θ - p / q| < 1 / (q * ((N : ℝ) * Real.log N + 2 * q))) : Persistent N (pq θ) := by
  set X : ℝ := (N : ℝ) * Real.log N with hXdef
  have hX1 : 1 < X := one_lt_mul_log hN
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set r : ℚ := (p : ℚ) / q with hrdef
  have hrR : (r : ℝ) = (p : ℝ) / q := by rw [hrdef]; push_cast; rfl
  have hden : r.den = q := by
    have h1 := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
      (by simpa using hco)
    have h2 : (r.den : ℤ) = q := by
      simp only [Int.cast_natCast] at h1; rw [hrdef]; exact h1
    exact_mod_cast h2
  have hleg : |θ - r| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [hrR, hden]
    refine h.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent hleg
  obtain ⟨⟨z, hz⟩, hd⟩ := nums_dens hθ n
  have hqn : (0 : ℝ) < qden (pq θ) n := by exact_mod_cast qden_pos hθ n
  have hconvR : (GenContFract.of θ).convs n = (r : ℝ) := by
    rw [Real.convs_eq_convergent, ← hn]
  have hrz : r = (z : ℚ) / (qden (pq θ) n : ℚ) := by
    have : (r : ℝ) = (z : ℝ) / (qden (pq θ) n : ℝ) := by
      rw [← hconvR, conv_eq_num_div_den, hz, hd]
    exact_mod_cast this
  -- the denominator of the convergent is `q`
  have hqeq : qden (pq θ) n = q := by
    have h1 := Rat.den_div_eq_of_coprime (a := z) (b := (qden (pq θ) n : ℤ))
      (by exact_mod_cast qden_pos hθ n) (by simpa using coprime_num_den hθ n hz)
    have h2 : (r.den : ℤ) = qden (pq θ) n := by rw [hrz]; exact_mod_cast h1
    have h3 : r.den = qden (pq θ) n := by exact_mod_cast h2
    rw [← h3, hden]
  -- the exact error forces a large partial quotient
  have herr := abs_sub_convs_eq hθ n
  rw [hconvR, hrR, hqeq] at herr
  obtain ⟨hpb0, hpbq⟩ := contsAux_b_le hθ n
  rw [hqeq] at hpbq
  set pB := ((GenContFract.of θ).contsAux n).b
  set x := gaussOrbit θ n
  have hx : 0 < x := gaussOrbit_pos hθ n
  have hxa : x⁻¹ < (pq θ (n + 1) : ℝ) + 1 := by
    show x⁻¹ < ((⌊1 / gaussOrbit θ n⌋₊ : ℕ) : ℝ) + 1
    rw [one_div]; exact Nat.lt_floor_add_one _
  have hlt : 1 / ((q : ℝ) * (x⁻¹ * q + pB)) < 1 / (q * (X + 2 * q)) := herr ▸ h
  have hpos1 : 0 < (q : ℝ) * (x⁻¹ * q + pB) := by positivity
  have hpos2 : 0 < (q : ℝ) * (X + 2 * q) := by positivity
  rw [one_div_lt_one_div hpos1 hpos2] at hlt
  have hlt' : X + 2 * q < x⁻¹ * q + pB := lt_of_mul_lt_mul_left hlt (by positivity)
  refine ⟨n, hqeq ▸ hqN, ?_⟩
  rw [hqeq]; push_cast
  nlinarith

/-! ### Disjointness -/

/-- The interval around `p/q`, clipped to `(0,1)`. -/
def ival (X : ℝ) (q p : ℕ) : Set ℝ :=
  Metric.ball ((p : ℝ) / q) (1 / (q * (X + 2 * q))) ∩ Set.Ioo 0 1

theorem frac_sep {q p q' p' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hco : Nat.Coprime p q)
    (hco' : Nat.Coprime p' q') (hne : ¬(q = q' ∧ p = p')) :
    1 / ((q : ℝ) * q') ≤ |(p : ℝ) / q - p' / q'| := by
  have hne' : (p : ℤ) * q' - q * p' ≠ 0 := by
    intro h0
    apply hne
    have hN : p * q' = q * p' := by
      have : (p : ℤ) * q' = q * p' := by linarith
      exact_mod_cast this
    have h1 : q ∣ q' := by
      have : q ∣ q' * p := ⟨p', by rw [mul_comm q' p, hN]⟩
      exact hco.symm.dvd_of_dvd_mul_right this
    have h2 : q' ∣ q := by
      have : q' ∣ q * p' := ⟨p, by rw [← hN, mul_comm]⟩
      exact hco'.symm.dvd_of_dvd_mul_right this
    have hqq := Nat.dvd_antisymm h1 h2
    subst hqq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) (by linarith [hN] : p * q = p' * q)⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq'
  rw [div_sub_div _ _ hqR.ne' hqR'.ne', abs_div, abs_of_pos (mul_pos hqR hqR')]
  have : (1 : ℝ) ≤ |(((p : ℤ) * q' - q * p' : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne'
  push_cast at this
  exact div_le_div_of_nonneg_right this (mul_pos hqR hqR').le

theorem two_le_log {N : ℕ} (hN : 8 ≤ N) : 2 ≤ Real.log N := by
  have he : Real.exp 2 ≤ N := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [Real.exp_pos 1]
  calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
    _ ≤ Real.log N := Real.log_le_log (Real.exp_pos 2) he

theorem ival_disjoint {N q p q' p' : ℕ} (hN : 8 ≤ N) (hq : 1 ≤ q) (hq' : 1 ≤ q') (hqN : q ≤ N)
    (hqN' : q' ≤ N) (hco : Nat.Coprime p q) (hco' : Nat.Coprime p' q')
    (hne : ¬(q = q' ∧ p = p')) :
    Disjoint (ival ((N : ℝ) * Real.log N) q p) (ival ((N : ℝ) * Real.log N) q' p') := by
  set X : ℝ := (N : ℝ) * Real.log N with hXdef
  have hl := two_le_log hN
  have hNR : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : 0 < X := by positivity
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR' : (1 : ℝ) ≤ q' := by exact_mod_cast hq'
  have hqNR : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hqNR' : (q' : ℝ) ≤ N := by exact_mod_cast hqN'
  have key : (q : ℝ) + q' ≤ X := by rw [hXdef]; nlinarith
  refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left (Metric.ball_disjoint_ball ?_)
  rw [Real.dist_eq]
  calc 1 / ((q : ℝ) * (X + 2 * q)) + 1 / (q' * (X + 2 * q'))
      ≤ 1 / (q * X) + 1 / (q' * X) := by
        gcongr <;> nlinarith
    _ = (q + q') / (q * q' * X) := by field_simp; ring
    _ ≤ X / (q * q' * X) := by gcongr
    _ = 1 / (q * q') := by field_simp
    _ ≤ _ := frac_sep hq hq' hco hco' hne

/-! ### Summing the measures -/

/-- Reduced numerators `p ≤ q`. -/
def numers (q : ℕ) : Finset ℕ := (range (q + 1)).filter (fun p => Nat.Coprime p q)

theorem volume_ival_sum_ge {X : ℝ} (hX : 1 < X) {q : ℕ} (hq : 1 ≤ q) :
    ENNReal.ofReal (2 * (Nat.totient q : ℝ) * (1 / (q * (X + 2 * q)))) ≤
      ∑ p ∈ numers q, volume (ival X q p) := by
  have hX0 : 0 < X := by linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set ρ : ℝ := 1 / (q * (X + 2 * q)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρq : ρ ≤ 1 / q := by
    rw [hρ]; apply one_div_le_one_div_of_le (by positivity); nlinarith
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · obtain rfl : q = 1 := by omega
    have hn : numers 1 = {0, 1} := by decide
    have hρ1 : ρ < 1 := by
      rw [hρ]; rw [div_lt_one (by positivity)]; push_cast; linarith
    rw [hn, Finset.sum_pair (by norm_num)]
    have h0 : Set.Ioo 0 ρ ⊆ ival X 1 0 := by
      intro θ hθ
      refine ⟨?_, hθ.1, by linarith [hθ.2]⟩
      rw [Metric.mem_ball, Real.dist_eq]; push_cast
      rw [zero_div, sub_zero, abs_of_pos hθ.1]; simpa [hρ] using hθ.2
    have h1 : Set.Ioo (1 - ρ) 1 ⊆ ival X 1 1 := by
      intro θ hθ
      refine ⟨?_, by linarith [hθ.1], hθ.2⟩
      rw [Metric.mem_ball, Real.dist_eq]; push_cast
      rw [div_one, abs_lt]; constructor
      · simp only [hρ, Nat.cast_one, one_mul, mul_one] at hθ ⊢; linarith [hθ.1]
      · linarith [hθ.2]
    calc ENNReal.ofReal (2 * (Nat.totient 1 : ℝ) * ρ) = ENNReal.ofReal ρ + ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add hρ0.le hρ0.le]; congr 1; simp; ring
      _ ≤ volume (ival X 1 0) + volume (ival X 1 1) := by
          gcongr
          · calc ENNReal.ofReal ρ = volume (Set.Ioo 0 ρ) := by rw [Real.volume_Ioo, sub_zero]
              _ ≤ _ := measure_mono h0
          · calc ENNReal.ofReal ρ = volume (Set.Ioo (1 - ρ) 1) := by
                  rw [Real.volume_Ioo]; congr 1; ring
              _ ≤ _ := measure_mono h1
  · have hcard : (numers q).card = Nat.totient q := by
      rw [Nat.totient_eq_card_coprime]; congr 1; ext p
      simp only [numers, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hp, hc⟩
        refine ⟨?_, hc.symm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | rfl
        · exact h
        · have := (Nat.coprime_self _).1 hc; omega
      · rintro ⟨hp, hc⟩; exact ⟨by omega, hc.symm⟩
    have hball : ∀ p ∈ numers q, ENNReal.ofReal (2 * ρ) ≤ volume (ival X q p) := by
      intro p hp
      simp only [numers, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨hpq, hc⟩ := hp
      have hp1 : 1 ≤ p := by
        rcases Nat.eq_zero_or_pos p with rfl | h
        · have := (Nat.coprime_zero_left q).1 hc; omega
        · exact h
      have hpq' : p + 1 ≤ q := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hpq with h | rfl
        · omega
        · have := (Nat.coprime_self _).1 hc; omega
      have hsub : Metric.ball ((p : ℝ) / q) ρ ⊆ ival X q p := by
        intro θ hθ
        refine ⟨hθ, ?_⟩
        rw [Real.ball_eq_Ioo] at hθ
        have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp1
        have hpqR : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq'
        have hq0 : (0 : ℝ) < q := by linarith
        have a1 : 1 / (q : ℝ) ≤ p / q := by gcongr
        have a2 : (p : ℝ) / q + 1 / q ≤ 1 := by
          rw [← add_div, div_le_one hq0]; exact hpqR
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      calc ENNReal.ofReal (2 * ρ) = volume (Metric.ball ((p : ℝ) / q) ρ) :=
            (Real.volume_ball _ _).symm
        _ ≤ _ := measure_mono hsub
    calc ENNReal.ofReal (2 * (Nat.totient q : ℝ) * ρ)
        = ∑ _p ∈ numers q, ENNReal.ofReal (2 * ρ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := Finset.sum_le_sum hball

/-- **Lower bound.** -/
theorem measure_lower_proof : MeasureLower := by
  intro N hN
  set X : ℝ := (N : ℝ) * Real.log N with hXdef
  have hN2 : 2 ≤ N := by omega
  have hX1 : 1 < X := one_lt_mul_log hN2
  have hl := two_le_log hN
  have hNR : (8 : ℝ) ≤ N := by exact_mod_cast hN
  set s := (Finset.Icc 1 N).sigma numers with hs
  have hmem : ∀ x ∈ s, 1 ≤ x.1 ∧ x.1 ≤ N ∧ x.2 ≤ x.1 ∧ Nat.Coprime x.2 x.1 := by
    intro x hx
    simp only [hs, Finset.mem_sigma, Finset.mem_Icc, numers, Finset.mem_filter,
      Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, by omega, hx.2.2⟩
  -- the union is (up to rationals) inside the persistent set
  have hsub : (⋃ x ∈ s, ival X x.1 x.2) ⊆ persistentSet N ∪ {θ : ℝ | ¬ Irrational θ} := by
    intro θ hθ
    simp only [Set.mem_iUnion] at hθ
    obtain ⟨x, hx, hball, h01⟩ := hθ
    obtain ⟨hq1, hqN, -, hco⟩ := hmem x hx
    by_cases hirr : Irrational θ
    · left
      refine ⟨h01, persistent_of_near hN2 hq1 hqN hco hirr ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hball; exact hball
    · right; exact hirr
  have hdisj : (s : Set ((_ : ℕ) × ℕ)).PairwiseDisjoint (fun x => ival X x.1 x.2) := by
    rintro ⟨q, p⟩ hx ⟨q', p'⟩ hy hxy
    obtain ⟨hq1, hqN, -, hco⟩ := hmem _ hx
    obtain ⟨hq1', hqN', -, hco'⟩ := hmem _ hy
    refine ival_disjoint hN hq1 hq1' hqN hqN' hco hco' ?_
    rintro ⟨rfl, rfl⟩; exact hxy rfl
  have hmeas : ∀ x ∈ s, MeasurableSet (ival X x.1 x.2) := fun x _ =>
    measurableSet_ball.inter measurableSet_Ioo
  have hrat : volume {θ : ℝ | ¬ Irrational θ} = 0 := by
    have : {θ : ℝ | ¬ Irrational θ} = Set.range ((↑) : ℚ → ℝ) := by
      ext θ; simp [Irrational]
    rw [this]; exact (Set.countable_range _).measure_zero _
  have hfin : volume (persistentSet N) ≠ ⊤ := by
    refine ((measure_mono (fun θ (h : θ ∈ persistentSet N) => h.1)).trans_lt ?_).ne
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hnn : ∀ q ∈ Finset.Icc 1 N, 0 ≤ 2 * (Nat.totient q : ℝ) * (1 / (q * (X + 2 * q))) := by
    intro q _; positivity
  -- the real inequality between the two sums
  have hreal : 2 * totientSum N / ((N : ℝ) * (Real.log N + 2)) ≤
      ∑ q ∈ Finset.Icc 1 N, 2 * (Nat.totient q : ℝ) * (1 / (q * (X + 2 * q))) := by
    rw [totientSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.1 hq).1
    have hqN : (q : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hq).2
    have hX0 : 0 < X := by linarith
    have e : 2 * ((Nat.totient q : ℝ) / q) / ((N : ℝ) * (Real.log N + 2)) =
        2 * (Nat.totient q : ℝ) * (1 / (q * (X + 2 * N))) := by
      rw [hXdef]; field_simp
    rw [e]
    gcongr
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
  calc ENNReal.ofReal (2 * totientSum N / ((N : ℝ) * (Real.log N + 2)))
      ≤ ENNReal.ofReal (∑ q ∈ Finset.Icc 1 N, 2 * (Nat.totient q : ℝ) * (1 / (q * (X + 2 * q)))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∑ q ∈ Finset.Icc 1 N, ENNReal.ofReal (2 * (Nat.totient q : ℝ) * (1 / (q * (X + 2 * q)))) :=
        ENNReal.ofReal_sum_of_nonneg hnn
    _ ≤ ∑ q ∈ Finset.Icc 1 N, ∑ p ∈ numers q, volume (ival X q p) :=
        Finset.sum_le_sum fun q hq => volume_ival_sum_ge hX1 (Finset.mem_Icc.1 hq).1
    _ = ∑ x ∈ s, volume (ival X x.1 x.2) := Finset.sum_sigma' _ _ _
    _ = volume (⋃ x ∈ s, ival X x.1 x.2) := (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ volume (persistentSet N ∪ {θ : ℝ | ¬ Irrational θ}) := measure_mono hsub
    _ ≤ volume (persistentSet N) + volume {θ : ℝ | ¬ Irrational θ} := measure_union_le _ _
    _ = volume (persistentSet N) := by rw [hrat, add_zero]

end Principia.MathDB.P373701
