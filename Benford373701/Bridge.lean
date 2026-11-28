module

public import Benford373701.Problem
public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# Bridge: our Gauss-map quotients `pq θ` and denominators `qden` agree with Mathlib's
`GenContFract.of θ` for irrational `θ`.

Consequence used by the measure bound (`approx_of_persistent`): a persistent irrational `θ` lies
within `1 / (q · N log N)` of some `p / q` with `1 ≤ q ≤ N`.
-/

namespace Principia.MathDB.P373701

open GenContFract

variable {θ : ℝ}

theorem gaussOrbit_irrational (hθ : Irrational θ) : ∀ k, Irrational (gaussOrbit θ k)
  | 0 => by
      show Irrational (Int.fract θ)
      exact hθ.sub_intCast ⌊θ⌋
  | k + 1 => by
      show Irrational (Int.fract (1 / gaussOrbit θ k))
      have h : Irrational (1 / gaussOrbit θ k) := by
        rw [one_div]; exact (gaussOrbit_irrational hθ k).inv
      exact h.sub_intCast _

theorem gaussOrbit_pos (hθ : Irrational θ) (k : ℕ) : 0 < gaussOrbit θ k := by
  have h0 : 0 ≤ gaussOrbit θ k := by cases k <;> exact Int.fract_nonneg _
  exact lt_of_le_of_ne h0 (gaussOrbit_irrational hθ k).ne_zero.symm

theorem gaussOrbit_lt_one (k : ℕ) : gaussOrbit θ k < 1 := by
  cases k <;> exact Int.fract_lt_one _

/-- Every quotient of an irrational is at least `1` (index `0` is the placeholder `1`). -/
theorem pq_pos (hθ : Irrational θ) : ∀ j, 1 ≤ pq θ j
  | 0 => le_rfl
  | k + 1 => by
      show 1 ≤ ⌊1 / gaussOrbit θ k⌋₊
      apply Nat.le_floor
      rw [Nat.cast_one, le_div_iff₀ (gaussOrbit_pos hθ k), one_mul]
      exact (gaussOrbit_lt_one k).le

theorem qden_pos (hθ : Irrational θ) (k : ℕ) : 1 ≤ qden (pq θ) k :=
  qden_mono _ (pq_pos hθ) (Nat.zero_le k)

/-- Mathlib's `IntFractPair` stream of `θ` carries our Gauss orbit as its fractional parts. -/
theorem stream_eq (hθ : Irrational θ) :
    ∀ k, ∃ b : ℤ, IntFractPair.stream θ k = some ⟨b, gaussOrbit θ k⟩
  | 0 => ⟨⌊θ⌋, by rw [IntFractPair.stream_zero]; rfl⟩
  | k + 1 => by
      obtain ⟨b, hb⟩ := stream_eq hθ k
      refine ⟨⌊(gaussOrbit θ k)⁻¹⌋, ?_⟩
      rw [IntFractPair.stream_succ_of_some hb (gaussOrbit_irrational hθ k).ne_zero]
      simp [IntFractPair.of, gaussOrbit, one_div]

/-- The `k`-th pair of `GenContFract.of θ` is `⟨1, pq θ (k+1)⟩`. -/
theorem s_get_eq (hθ : Irrational θ) (k : ℕ) :
    (GenContFract.of θ).s.get? k = some ⟨1, ((pq θ (k + 1) : ℕ) : ℝ)⟩ := by
  obtain ⟨b, hb⟩ := stream_eq hθ k
  rw [get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero hb
    (gaussOrbit_irrational hθ k).ne_zero]
  have hnn : 0 ≤ 1 / gaussOrbit θ k := (one_div_pos.2 (gaussOrbit_pos hθ k)).le
  simp only [pq, IntFractPair.of, Option.some.injEq]
  rw [natCast_floor_eq_intCast_floor hnn, one_div]

theorem not_terminatedAt (hθ : Irrational θ) (k : ℕ) : ¬(GenContFract.of θ).TerminatedAt k := by
  rw [terminatedAt_iff_s_none, s_get_eq hθ k]; simp

/-- Numerators are integers and denominators are our `qden`. -/
theorem nums_dens (hθ : Irrational θ) :
    ∀ k, (∃ z : ℤ, (GenContFract.of θ).nums k = z) ∧ (GenContFract.of θ).dens k = (qden (pq θ) k : ℝ)
  | 0 => ⟨⟨⌊θ⌋, by rw [zeroth_num_eq_h, of_h_eq_floor]⟩, by rw [zeroth_den_eq_one]; simp [qden]⟩
  | 1 => by
      have hs := s_get_eq hθ 0
      refine ⟨⟨(pq θ 1 : ℤ) * ⌊θ⌋ + 1, ?_⟩, ?_⟩
      · rw [first_num_eq hs, of_h_eq_floor]; push_cast; ring
      · rw [first_den_eq hs]; simp [qden]
  | k + 2 => by
      obtain ⟨⟨z0, hz0⟩, hd0⟩ := nums_dens hθ k
      obtain ⟨⟨z1, hz1⟩, hd1⟩ := nums_dens hθ (k + 1)
      have hs := s_get_eq hθ (k + 1)
      refine ⟨⟨(pq θ (k + 2) : ℤ) * z1 + z0, ?_⟩, ?_⟩
      · rw [nums_recurrence hs hz0 hz1]; push_cast; ring
      · rw [dens_recurrence hs hd0 hd1, qden_succ_succ]; push_cast; ring

/-- `a_{k+1} q_k ≤ q_{k+1}`. -/
theorem mul_qden_le_succ (a : ℕ → ℕ) : ∀ k, a (k + 1) * qden a k ≤ qden a (k + 1)
  | 0 => by simp [qden]
  | k + 1 => by rw [qden_succ_succ]; exact Nat.le_add_right _ _

/-- **Approximation.** A persistent irrational `θ` is within `1/(q N log N)` of some `p/q`,
`1 ≤ q ≤ N`. -/
theorem approx_of_persistent {N : ℕ} (hN : 2 ≤ N) (hθ : Irrational θ) (hP : Persistent N (pq θ)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ∧ ∃ p : ℤ, |θ - p / q| < 1 / (q * ((N : ℝ) * Real.log N)) := by
  obtain ⟨k, hkN, hbig⟩ := hP
  obtain ⟨⟨z, hz⟩, hd⟩ := nums_dens hθ k
  have hd1 := (nums_dens hθ (k + 1)).2
  have hq : (1 : ℝ) ≤ qden (pq θ) k := by exact_mod_cast qden_pos hθ k
  refine ⟨qden (pq θ) k, qden_pos hθ k, hkN, z, ?_⟩
  have hle := abs_sub_convs_le (not_terminatedAt hθ k)
  rw [conv_eq_num_div_den, hz, hd, hd1] at hle
  refine hle.trans_lt ?_
  have hnext : (N : ℝ) * Real.log N < qden (pq θ) (k + 1) :=
    hbig.trans_le (by exact_mod_cast mul_qden_le_succ (pq θ) k)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hpos : 0 < (N : ℝ) * Real.log N := mul_pos (by positivity) hlog
  apply one_div_lt_one_div_of_lt (by positivity)
  exact mul_lt_mul_of_pos_left hnext (by linarith)

end Principia.MathDB.P373701
