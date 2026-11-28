module

public import Benford373701.Asymptotic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Powers inherit persistence (`PowersInherit`)

`b ↦ b^p` multiplies `θ = log₁₀ b` by `p`. Write `X = N log N`, `g = gcd(q, p)`, and
`G(N) = ∑_{q ≤ N} φ(q) g / q`. For a prime `p` and `log N ≥ p + 1`:

* **Upper** (`powers_upper`): if `θ` is within `1/(qX)` of a reduced `a/q` and `pθ` is persistent,
  then `θ` is within `g/(pqX)` of `a/q`. (`pθ` is near some `z/q₀`; unless `a p q₀ = z q` the two
  fractions are `≥ 1/(pqq₀)` apart, forcing `X < pq₀ + q ≤ (p+1)N`; and `a p q₀ = z q` gives
  `q ∣ g q₀`.) So the measure is at most `2G/(pX)`.
* **Lower** (`powers_lower`): the ball of radius `g/(pq(X+2q))` around `a/q` is persistent, and so is
  `p` times it (around `(p/g)a / (q/g)`). These balls are disjoint, so the measure is at least
  `2G/(p(X+2N))`.
* **Sum** (`gcdSum_ratio_tendsto`): `G = S + (p-1)T`, `T(N) = ∑_{q ≤ N, p ∣ q} φ(q)/q`, and
  `T(N) = (1-1/p) S(N/p) + T(N/p)/p`; this contraction gives `T(N)/N → (6/π²)/(p+1)`, so
  `G/(pS) → 2/(p+1)`.
-/

namespace Principia.MathDB.P373701

open MeasureTheory Filter Topology Finset

/-- Persistent `θ` whose `p`-th multiple is also persistent. -/
def powSet (p N : ℕ) : Set ℝ :=
  {θ | θ ∈ persistentSet N ∧ Persistent N (pq (p * θ))}

/-- `G(N) = ∑_{q ≤ N} φ(q) gcd(q,p) / q`. -/
noncomputable def gcdSum (p N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, (Nat.totient q : ℝ) / q * (Nat.gcd q p : ℝ)

/-- `T(N) = ∑_{q ≤ N, p ∣ q} φ(q)/q`. -/
noncomputable def multSum (p N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, if p ∣ q then (Nat.totient q : ℝ) / q else 0

/-! ### The sums -/

theorem gcdSum_eq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    gcdSum p N = totientSum N + ((p : ℝ) - 1) * multSum p N := by
  rw [gcdSum, totientSum, multSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rw [Nat.gcd_eq_right h]; ring
  · have : Nat.gcd q p = 1 := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
    rw [this]; simp

theorem multSum_nonneg (p N : ℕ) : 0 ≤ multSum p N :=
  Finset.sum_nonneg fun q _ => by split_ifs <;> positivity

theorem multSum_le (p N : ℕ) : multSum p N ≤ totientSum N :=
  Finset.sum_le_sum fun q _ => by split_ifs <;> [exact le_rfl; positivity]

theorem totientSum_pos {N : ℕ} (hN : 1 ≤ N) : 0 < totientSum N := by
  have h := Finset.single_le_sum (f := fun q : ℕ => (Nat.totient q : ℝ) / q)
    (fun q _ => by positivity) (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h
  exact lt_of_lt_of_le one_pos h

theorem multSum_rec {p : ℕ} (hp : p.Prime) (N : ℕ) :
    multSum p N = (1 - 1 / (p : ℝ)) * totientSum (N / p) + 1 / (p : ℝ) * multSum p (N / p) := by
  have hp0 : 0 < p := hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  -- reindex `q = p m`
  have himg : (Icc 1 N).filter (p ∣ ·) = (Icc 1 (N / p)).image (p * ·) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | h
        · omega
        · exact h
      · rw [Nat.le_div_iff_mul_le hp0, mul_comm]; exact h2
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
      rw [Nat.le_div_iff_mul_le hp0] at h2; linarith
  have hT : multSum p N = ∑ m ∈ Icc 1 (N / p), (Nat.totient (p * m) : ℝ) / ((p * m : ℕ) : ℝ) := by
    rw [multSum, ← Finset.sum_filter, himg,
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
  rw [hT, totientSum, multSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmR : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
  split_ifs with h
  · rw [Nat.totient_mul_of_prime_of_dvd hp h]; push_cast; field_simp; ring
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp h, Nat.cast_mul, Nat.cast_sub hp.one_le]
    push_cast; field_simp; ring

/-- If `|e N| ≤ |r N| + |e (M N)|/4` eventually, `r → 0`, `M → ∞` and `e` is bounded, then `e → 0`. -/
theorem tendsto_zero_of_contract {e r : ℕ → ℝ} {M : ℕ → ℕ} {B : ℝ}
    (hM : Tendsto M atTop atTop) (hr : Tendsto r atTop (𝓝 0)) (hB : ∀ N, |e N| ≤ B)
    (h : ∀ᶠ N in atTop, |e N| ≤ |r N| + |e (M N)| / 4) : Tendsto e atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have key : ∀ k : ℕ, ∀ᶠ N in atTop, |e N| ≤ (B + 1) / 2 ^ k := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun N => by simpa using (hB N).trans (by linarith)
    | succ k ih =>
        set η : ℝ := (B + 1) / 2 ^ k with hη
        have hη0 : 0 < η := by positivity
        have h1 := hM.eventually ih
        have h2 := Metric.tendsto_nhds.1 hr (η / 4) (by positivity)
        filter_upwards [h, h1, h2] with N hN h1N h2N
        rw [Real.dist_eq, sub_zero] at h2N
        have : (B + 1) / 2 ^ (k + 1) = η / 2 := by rw [hη, pow_succ]; field_simp
        rw [this]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < B + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [key k] with N hN
  rw [Real.dist_eq, sub_zero]
  have e2 : (B + 1) / 2 ^ k = (B + 1) * (1 / 2) ^ k := by rw [one_div_pow]; ring
  rw [e2] at hN
  have := (mul_lt_mul_of_pos_left hk (by linarith : (0 : ℝ) < B + 1))
  rw [mul_div_cancel₀ _ (by linarith : (B + 1 : ℝ) ≠ 0)] at this
  linarith

theorem div_const_tendsto {p : ℕ} (hp : 0 < p) :
    Tendsto (fun N : ℕ => ((N / p : ℕ) : ℝ) / N) atTop (𝓝 (1 / (p : ℝ))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hlo : Tendsto (fun N : ℕ => 1 / (p : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (p : ℝ))) := by
    simpa using (tendsto_const_nhds (x := 1 / (p : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hdm := Nat.div_add_mod N p
    have hlt := Nat.mod_lt N hp
    have hc : (N : ℝ) = p * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hlt' : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hpR hNR]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_div_iff₀ hNR hpR, one_mul]
    have : ((N / p : ℕ) : ℝ) * p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
    linarith

theorem multSum_div_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun N : ℕ => multSum p N / N) atTop (𝓝 (6 / Real.pi ^ 2 / ((p : ℝ) + 1))) := by
  have hp0 := hp.pos
  have hp2 := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  set c : ℝ := 6 / Real.pi ^ 2 with hc
  set L : ℝ := c / ((p : ℝ) + 1) with hL
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hL0 : 0 ≤ L := by positivity
  have hL1 : L ≤ 1 := by
    rw [hL, div_le_one (by positivity)]; linarith
  have hM : Tendsto (fun N : ℕ => N / p) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b * p, fun N hN => (Nat.le_div_iff_mul_le hp0).2 hN⟩
  have hq := div_const_tendsto hp0
  set r : ℕ → ℝ := fun N => (1 - 1 / (p : ℝ)) * (totientSum (N / p) / ((N / p : ℕ) : ℝ)) *
    (((N / p : ℕ) : ℝ) / N) + (((N / p : ℕ) : ℝ) / N) * (L / p) - L with hr
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := 1 - 1 / (p : ℝ))).mul
      (totientSum_div_tendsto.comp hM)).mul hq).add (hq.mul (tendsto_const_nhds (x := L / p)))
    have h' := h.sub (tendsto_const_nhds (x := L))
    have hv : (1 - 1 / (p : ℝ)) * (6 / Real.pi ^ 2) * (1 / p) + 1 / p * (L / p) - L = 0 := by
      rw [hL, hc]; field_simp; ring
    rw [hv] at h'; exact h'
  have he : Tendsto (fun N : ℕ => multSum p N / N - L) atTop (𝓝 0) := by
    refine tendsto_zero_of_contract (B := 2) hM hr0 (fun N => ?_) ?_
    · have h0 : 0 ≤ multSum p N / N := div_nonneg (multSum_nonneg p N) (Nat.cast_nonneg _)
      have h1 : multSum p N / N ≤ 1 :=
        div_le_one_of_le₀ ((multSum_le p N).trans (totientSum_le N)) (Nat.cast_nonneg _)
      rw [abs_le]; constructor <;> linarith
    · filter_upwards [eventually_ge_atTop p] with N hN
      have hM1 : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp0).2 (by omega)
      have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hMR : (0 : ℝ) < ((N / p : ℕ) : ℝ) := by exact_mod_cast hM1
      have hMp : ((N / p : ℕ) : ℝ) * p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
      set m : ℝ := ((N / p : ℕ) : ℝ)
      have hid : multSum p N / N - L = r N + m / (p * N) * (multSum p (N / p) / m - L) := by
        rw [multSum_rec hp N, hr]; simp only [m]; field_simp; ring
      have hk0 : 0 ≤ m / (p * N) := by positivity
      have hk : m / (p * N) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [hid]
      calc |r N + m / (p * N) * (multSum p (N / p) / m - L)|
          ≤ |r N| + m / (p * N) * |multSum p (N / p) / m - L| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hk0]
        _ ≤ |r N| + 1 / 4 * |multSum p (N / p) / m - L| := by gcongr
        _ = _ := by ring
  simpa using he.add (tendsto_const_nhds (x := L))

theorem gcdSum_ratio_tendsto {p : ℕ} (hp : p.Prime) :
    Tendsto (fun N : ℕ => gcdSum p N / (p * totientSum N)) atTop (𝓝 (2 / ((p : ℝ) + 1))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hc0 : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have h := ((multSum_div_tendsto hp).div totientSum_div_tendsto hc0)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (p : ℝ) - 1)).mul h)).const_mul (1 / (p : ℝ))
  have hv : 1 / (p : ℝ) * (1 + ((p : ℝ) - 1) * (6 / Real.pi ^ 2 / ((p : ℝ) + 1) / (6 / Real.pi ^ 2)))
      = 2 / ((p : ℝ) + 1) := by field_simp; ring
  rw [hv] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hS := totientSum_pos hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Pi.div_apply]
  rw [gcdSum_eq hp]; field_simp

/-! ### The measure bounds -/

theorem powers_upper {p N : ℕ} (hp : p.Prime) (hN : 2 ≤ N) (hl : (p : ℝ) + 1 ≤ Real.log N) :
    (volume (powSet p N)).toReal ≤ 2 * gcdSum p N / (p * ((N : ℝ) * Real.log N)) := by
  set X : ℝ := (N : ℝ) * Real.log N with hXdef
  have hX1 : 1 < X := one_lt_mul_log hN
  have hX0 : 0 < X := by linarith
  have hp0 := hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hXN : ((p : ℝ) + 1) * N ≤ X := by rw [hXdef, mul_comm (N : ℝ)]; gcongr
  -- `g = gcd(q, p)` and the radius `g/(pqX) = 1/(q X')`, `X' = pX/g`
  have hg : ∀ q, 1 ≤ q → (0 : ℝ) < (Nat.gcd q p : ℝ) ∧ (Nat.gcd q p : ℝ) ≤ p := fun q hq =>
    ⟨by exact_mod_cast Nat.gcd_pos_of_pos_left _ hq, by exact_mod_cast Nat.gcd_le_right _ hp0⟩
  have hX' : ∀ q, 1 ≤ q → 1 < (p : ℝ) * X / (Nat.gcd q p) := fun q hq => by
    obtain ⟨g0, gp⟩ := hg q hq
    rw [lt_div_iff₀ g0]; nlinarith
  have hcover : powSet p N ⊆
      {θ : ℝ | ¬ Irrational θ} ∪ ⋃ q ∈ Finset.Icc 1 N, nbhd ((p : ℝ) * X / (Nat.gcd q p)) q := by
    rintro θ ⟨⟨h01, hP⟩, hP'⟩
    by_cases hθ : Irrational θ
    swap
    · left; exact hθ
    right
    obtain ⟨q, hq, -, a, haq, hco, hθa⟩ := mem_nbhd_of_persistent hN hθ h01 hP
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.1 hq
    refine Set.mem_biUnion hq ⟨h01, a, haq, hco, ?_⟩
    have hθp : Irrational ((p : ℝ) * θ) := hθ.natCast_mul hp.ne_zero
    obtain ⟨q₀, hq₀1, hq₀N, z, hz⟩ := approx_of_persistent hN hθp hP'
    rw [← hXdef] at hz hθa
    have hq0 : 0 < q := hq1
    have hq₀0 : 0 < q₀ := hq₀1
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hq₀R : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀1
    have hqNR : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have hq₀NR : (q₀ : ℝ) ≤ N := by exact_mod_cast hq₀N
    have e3 : θ - z / (p * q₀) = ((p : ℝ) * θ - z / q₀) / p := by field_simp
    have hnear : |θ - z / (p * q₀)| < 1 / (p * q₀ * X) := by
      rw [e3, abs_div, abs_of_pos hpR, div_lt_iff₀ hpR]
      calc |(p : ℝ) * θ - z / q₀| < 1 / (q₀ * X) := hz
        _ = 1 / (p * q₀ * X) * p := by field_simp
    -- the two fractions coincide
    have key : (a : ℤ) * (p * q₀) = z * q := by
      by_contra hne
      have hD : (1 : ℝ) ≤ |(((a : ℤ) * (p * q₀) - z * q : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have e1 : (a : ℝ) / q - z / (p * q₀) =
          (((a : ℤ) * (p * q₀) - z * q : ℤ) : ℝ) / (p * q * q₀) := by
        push_cast; field_simp
      have hlt : |(a : ℝ) / q - z / (p * q₀)| < (p * q₀ + q) / X * (1 / (p * q * q₀)) := by
        calc |(a : ℝ) / q - z / (p * q₀)| ≤ |(a : ℝ) / q - θ| + |θ - z / (p * q₀)| :=
              abs_sub_le _ _ _
          _ < 1 / (q * X) + 1 / (p * q₀ * X) := by
              rw [abs_sub_comm]; exact add_lt_add hθa hnear
          _ = _ := by field_simp
      have hge : 1 * (1 / ((p : ℝ) * q * q₀)) ≤ |(a : ℝ) / q - z / (p * q₀)| := by
        have hP3 : (0 : ℝ) < p * q * q₀ := by positivity
        rw [e1, abs_div, abs_of_pos hP3, one_mul]
        exact div_le_div_of_nonneg_right hD hP3.le
      have h1 : 1 < ((p : ℝ) * q₀ + q) / X :=
        lt_of_mul_lt_mul_right (hge.trans_lt hlt) (by positivity)
      rw [one_lt_div hX0] at h1
      nlinarith
    have hfrac : (z : ℝ) / (p * q₀) = a / q := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      have : ((a : ℤ) : ℝ) * (p * q₀) = z * q := by exact_mod_cast key
      push_cast at this; linarith
    -- `q ∣ g q₀`
    have hdvd : q ∣ Nat.gcd q p * q₀ := by
      have h1 : (q : ℤ) ∣ ((a * (p * q₀) : ℕ) : ℤ) := ⟨z, by push_cast; rw [key, mul_comm]⟩
      have h2 : q ∣ a * (p * q₀) := Int.natCast_dvd_natCast.1 h1
      have h3 : q ∣ p * q₀ := hco.symm.dvd_of_dvd_mul_left h2
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right _ _) h3
    have hqg : (q : ℝ) ≤ (Nat.gcd q p : ℝ) * q₀ := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hq1) hq₀1) hdvd
    obtain ⟨g0, -⟩ := hg q hq1
    rw [← hfrac]
    refine hnear.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    rw [mul_div_assoc', div_le_iff₀ g0]
    nlinarith [mul_le_mul_of_nonneg_left hqg (by positivity : (0 : ℝ) ≤ p * X)]
  have hrat : volume {θ : ℝ | ¬ Irrational θ} = 0 := by
    have : {θ : ℝ | ¬ Irrational θ} = Set.range ((↑) : ℚ → ℝ) := by
      ext θ; simp [Irrational]
    rw [this]; exact (Set.countable_range _).measure_zero _
  have hnn : ∀ q ∈ Finset.Icc 1 N,
      0 ≤ 2 * (Nat.totient q : ℝ) / q * (1 / ((p : ℝ) * X / (Nat.gcd q p))) := by
    intro q _; positivity
  have hbound : volume (powSet p N) ≤ ENNReal.ofReal (∑ q ∈ Finset.Icc 1 N,
      2 * (Nat.totient q : ℝ) / q * (1 / ((p : ℝ) * X / (Nat.gcd q p)))) := by
    calc volume (powSet p N)
        ≤ volume {θ : ℝ | ¬ Irrational θ} +
            volume (⋃ q ∈ Finset.Icc 1 N, nbhd ((p : ℝ) * X / (Nat.gcd q p)) q) :=
          (measure_mono hcover).trans (measure_union_le _ _)
      _ ≤ 0 + ∑ q ∈ Finset.Icc 1 N, volume (nbhd ((p : ℝ) * X / (Nat.gcd q p)) q) := by
          rw [hrat]; gcongr; exact measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 N, ENNReal.ofReal
            (2 * (Nat.totient q : ℝ) / q * (1 / ((p : ℝ) * X / (Nat.gcd q p)))) := by
          rw [zero_add]
          exact Finset.sum_le_sum fun q hq =>
            volume_nbhd_le (hX' q (Finset.mem_Icc.1 hq).1) (Finset.mem_Icc.1 hq).1
      _ = _ := (ENNReal.ofReal_sum_of_nonneg hnn).symm
  have hsum : ∑ q ∈ Finset.Icc 1 N, 2 * (Nat.totient q : ℝ) / q * (1 / ((p : ℝ) * X / (Nat.gcd q p)))
      = 2 * gcdSum p N / (p * X) := by
    rw [gcdSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := (hg q (Finset.mem_Icc.1 hq).1).1
    field_simp
  rw [hsum] at hbound
  exact ENNReal.toReal_le_of_le_ofReal (by unfold gcdSum; positivity) hbound

theorem powers_lower {p N : ℕ} (hp : p.Prime) (hN : 8 ≤ N) :
    2 * gcdSum p N / (p * ((N : ℝ) * (Real.log N + 2))) ≤ (volume (powSet p N)).toReal := by
  set X : ℝ := (N : ℝ) * Real.log N with hXdef
  have hN2 : 2 ≤ N := by omega
  have hX1 : 1 < X := one_lt_mul_log hN2
  have hX0 : 0 < X := by linarith
  have hl := two_le_log hN
  have hp0 := hp.pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hg : ∀ q, 1 ≤ q → (0 : ℝ) < (Nat.gcd q p : ℝ) ∧ (Nat.gcd q p : ℝ) ≤ p := fun q hq =>
    ⟨by exact_mod_cast Nat.gcd_pos_of_pos_left _ hq, by exact_mod_cast Nat.gcd_le_right _ hp0⟩
  -- the shrunken `X_q` with `1/(q(X_q + 2q)) = g/(pq(X+2q))`
  set Y : ℕ → ℝ := fun q => (p : ℝ) * (X + 2 * q) / (Nat.gcd q p) - 2 * q with hY
  have hYX : ∀ q, 1 ≤ q → X ≤ Y q := fun q hq => by
    obtain ⟨g0, gp⟩ := hg q hq
    have : X + 2 * q ≤ (p : ℝ) * (X + 2 * q) / (Nat.gcd q p) := by
      rw [le_div_iff₀ g0]; have : (0 : ℝ) ≤ q := Nat.cast_nonneg _; nlinarith
    simp only [hY]; linarith
  have hrad : ∀ q : ℕ, 1 ≤ q →
      1 / ((q : ℝ) * (Y q + 2 * q)) = (Nat.gcd q p : ℝ) / (p * q * (X + 2 * q)) := fun q hq => by
    have := (hg q hq).1
    have : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [hY]; rw [sub_add_cancel]; field_simp
  set s := (Finset.Icc 1 N).sigma numers with hs
  have hmem : ∀ x ∈ s, 1 ≤ x.1 ∧ x.1 ≤ N ∧ x.2 ≤ x.1 ∧ Nat.Coprime x.2 x.1 := by
    intro x hx
    simp only [hs, Finset.mem_sigma, Finset.mem_Icc, numers, Finset.mem_filter,
      Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, by omega, hx.2.2⟩
  have hshrink : ∀ x ∈ s, ival (Y x.1) x.1 x.2 ⊆ ival X x.1 x.2 := by
    intro x hx
    obtain ⟨hq1, -, -, -⟩ := hmem x hx
    have : (0 : ℝ) < x.1 := by exact_mod_cast hq1
    refine Set.inter_subset_inter_left _ (Metric.ball_subset_ball ?_)
    apply one_div_le_one_div_of_le (by positivity)
    have := hYX x.1 hq1; gcongr
  have hsub : (⋃ x ∈ s, ival (Y x.1) x.1 x.2) ⊆ powSet p N ∪ {θ : ℝ | ¬ Irrational θ} := by
    intro θ hθ
    simp only [Set.mem_iUnion] at hθ
    obtain ⟨⟨q, a⟩, hx, hball, h01⟩ := hθ
    obtain ⟨hq1, hqN, -, hco⟩ := hmem _ hx
    simp only at hq1 hqN hco hball
    by_cases hirr : Irrational θ
    swap
    · right; exact hirr
    left
    rw [Metric.mem_ball, Real.dist_eq, hrad q hq1] at hball
    obtain ⟨g0, gp⟩ := hg q hq1
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqNR : (q : ℝ) ≤ N := by exact_mod_cast hqN
    refine ⟨⟨h01, persistent_of_near hN2 hq1 hqN hco hirr ?_⟩, ?_⟩
    · refine hball.trans_le ?_
      rw [← hXdef, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < q * (X + 2 * q) := by positivity
      nlinarith
    · -- `pθ` is near `(p/g) a / (q/g)`
      set g := Nat.gcd q p with hgdef
      have hgq : g ∣ q := Nat.gcd_dvd_left q p
      have hgp : g ∣ p := Nat.gcd_dvd_right q p
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hq1
      have hc1 : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd hq1 hgq) hg0
      have hcq : q / g ≤ q := Nat.div_le_self _ _
      have hcop : Nat.Coprime (p / g * a) (q / g) := by
        refine Nat.Coprime.mul_left ?_ (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgq) hco)
        exact (Nat.coprime_div_gcd_div_gcd hg0).symm
      have hcR : ((q / g : ℕ) : ℝ) = q / g := Nat.cast_div hgq (by exact_mod_cast hg0.ne')
      have hpgR : ((p / g : ℕ) : ℝ) = p / g := Nat.cast_div hgp (by exact_mod_cast hg0.ne')
      refine persistent_of_near hN2 hc1 (hcq.trans hqN) hcop (hirr.natCast_mul hp.ne_zero) ?_
      have e : (p : ℝ) * θ - ((p / g * a : ℕ) : ℝ) / ((q / g : ℕ) : ℝ) = p * (θ - a / q) := by
        rw [Nat.cast_mul, hcR, hpgR]; field_simp
      rw [e, abs_mul, abs_of_pos hpR, ← hXdef]
      have hc1R : (1 : ℝ) ≤ ((q / g : ℕ) : ℝ) := by exact_mod_cast hc1
      have hcqR : ((q / g : ℕ) : ℝ) ≤ q := by exact_mod_cast hcq
      calc (p : ℝ) * |θ - a / q| < p * ((g : ℝ) / (p * q * (X + 2 * q))) := by gcongr
        _ = 1 / (((q / g : ℕ) : ℝ) * (X + 2 * q)) := by rw [hcR]; field_simp
        _ ≤ 1 / (((q / g : ℕ) : ℝ) * (X + 2 * ((q / g : ℕ) : ℝ))) := by gcongr
  have hdisj : (s : Set ((_ : ℕ) × ℕ)).PairwiseDisjoint (fun x => ival (Y x.1) x.1 x.2) := by
    rintro ⟨q, a⟩ hx ⟨q', a'⟩ hy hxy
    obtain ⟨hq1, hqN, -, hco⟩ := hmem _ hx
    obtain ⟨hq1', hqN', -, hco'⟩ := hmem _ hy
    refine Disjoint.mono (hshrink _ hx) (hshrink _ hy)
      (ival_disjoint hN hq1 hq1' hqN hqN' hco hco' ?_)
    rintro ⟨rfl, rfl⟩; exact hxy rfl
  have hmeas : ∀ x ∈ s, MeasurableSet (ival (Y x.1) x.1 x.2) := fun x _ =>
    measurableSet_ball.inter measurableSet_Ioo
  have hrat : volume {θ : ℝ | ¬ Irrational θ} = 0 := by
    have : {θ : ℝ | ¬ Irrational θ} = Set.range ((↑) : ℚ → ℝ) := by
      ext θ; simp [Irrational]
    rw [this]; exact (Set.countable_range _).measure_zero _
  have hfin : volume (powSet p N) ≠ ⊤ := by
    refine ((measure_mono (fun θ (h : θ ∈ powSet p N) => h.1.1)).trans_lt ?_).ne
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hnn : ∀ q ∈ Finset.Icc 1 N, 0 ≤ 2 * (Nat.totient q : ℝ) * (1 / (q * (Y q + 2 * q))) := by
    intro q hq
    rw [hrad q (Finset.mem_Icc.1 hq).1]
    have := (hg q (Finset.mem_Icc.1 hq).1).1
    positivity
  have hreal : 2 * gcdSum p N / (p * ((N : ℝ) * (Real.log N + 2))) ≤
      ∑ q ∈ Finset.Icc 1 N, 2 * (Nat.totient q : ℝ) * (1 / (q * (Y q + 2 * q))) := by
    rw [gcdSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.1 hq
    have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqNR : (q : ℝ) ≤ N := by exact_mod_cast hqN
    obtain ⟨g0, -⟩ := hg q hq1
    rw [hrad q hq1]
    have e : 2 * ((Nat.totient q : ℝ) / q * (Nat.gcd q p : ℝ)) / (p * ((N : ℝ) * (Real.log N + 2))) =
        2 * (Nat.totient q : ℝ) * ((Nat.gcd q p : ℝ) / (p * q * (X + 2 * N))) := by
      rw [hXdef]; field_simp
    rw [e]
    gcongr
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
  calc ENNReal.ofReal (2 * gcdSum p N / (p * ((N : ℝ) * (Real.log N + 2))))
      ≤ ENNReal.ofReal (∑ q ∈ Finset.Icc 1 N, 2 * (Nat.totient q : ℝ) * (1 / (q * (Y q + 2 * q)))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ∑ q ∈ Finset.Icc 1 N, ENNReal.ofReal (2 * (Nat.totient q : ℝ) * (1 / (q * (Y q + 2 * q)))) :=
        ENNReal.ofReal_sum_of_nonneg hnn
    _ ≤ ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ numers q, volume (ival (Y q) q a) :=
        Finset.sum_le_sum fun q hq => volume_ival_sum_ge
          (hX1.trans_le (hYX q (Finset.mem_Icc.1 hq).1)) (Finset.mem_Icc.1 hq).1
    _ = ∑ x ∈ s, volume (ival (Y x.1) x.1 x.2) := Finset.sum_sigma' _ _ _
    _ = volume (⋃ x ∈ s, ival (Y x.1) x.1 x.2) := (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ volume (powSet p N ∪ {θ : ℝ | ¬ Irrational θ}) := measure_mono hsub
    _ ≤ volume (powSet p N) + volume {θ : ℝ | ¬ Irrational θ} := measure_union_le _ _
    _ = volume (powSet p N) := by rw [hrat, add_zero]

/-! ### The limit -/

theorem powers_inherit_aux {p : ℕ} (hp : p.Prime) :
    Tendsto (fun N : ℕ => (volume (powSet p N)).toReal / (volume (persistentSet N)).toReal) atTop
      (𝓝 (2 / ((p : ℝ) + 1))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hG := gcdSum_ratio_tendsto hp
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => 2 / Real.log N) atTop (𝓝 0) := hlog.const_div_atTop 2
  have h2' : Tendsto (fun N : ℕ => 2 / (Real.log N + 2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 hlog).const_div_atTop 2
  have hlo := hG.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h2')
  have hhi := hG.mul ((tendsto_const_nhds (x := (1 : ℝ))).add h2)
  rw [sub_zero, mul_one] at hlo
  rw [add_zero, mul_one] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 8, hlog.eventually_ge_atTop ((p : ℝ) + 1)] with N hN hl
    have hl2 := two_le_log hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hS := totientSum_pos (by omega : 1 ≤ N)
    have hGp : 0 ≤ gcdSum p N := by unfold gcdSum; positivity
    have hBu := powers_upper hp (by omega) hl
    have hBl := powers_lower hp hN
    have hAu := measure_upper_proof N (by omega)
    have hAl := measure_lower_proof N hN
    have hAl0 : 0 < 2 * totientSum N / ((N : ℝ) * (Real.log N + 2)) := by positivity
    have hA0 : 0 < (volume (persistentSet N)).toReal := hAl0.trans_le hAl
  · calc gcdSum p N / (p * totientSum N) * (1 - 2 / (Real.log N + 2))
        = 2 * gcdSum p N / (p * ((N : ℝ) * (Real.log N + 2))) /
            (2 * totientSum N / ((N : ℝ) * Real.log N)) := by
          field_simp; ring
      _ ≤ 2 * gcdSum p N / (p * ((N : ℝ) * (Real.log N + 2))) /
            (volume (persistentSet N)).toReal := by gcongr
      _ ≤ _ := by gcongr
  · calc (volume (powSet p N)).toReal / (volume (persistentSet N)).toReal
        ≤ 2 * gcdSum p N / (p * ((N : ℝ) * Real.log N)) / (volume (persistentSet N)).toReal := by
          gcongr
      _ ≤ 2 * gcdSum p N / (p * ((N : ℝ) * Real.log N)) /
            (2 * totientSum N / ((N : ℝ) * (Real.log N + 2))) := by gcongr
      _ = _ := by field_simp

/-- **Powers inherit persistence**, against the statement constant. -/
theorem powers_inherit_proof : PowersInherit := fun _ hp => powers_inherit_aux hp

end Principia.MathDB.P373701
