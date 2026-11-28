module

public import Benford373701.Lower

@[expose] public section

/-!
# Hyman's convergent class is empty; bounded quotients never persist

* `ConvergentEmpty`: at the last convergent with `q_k ≤ N < q_{k+1}`,
  `q_{k+1} = a_{k+1} q_k + q_{k-1} ≤ 2 a_{k+1} q_k`, so `a_{k+1} q_k > N/2 ≥ N / log N` once
  `log N ≥ 2`.
* `BoundedNeverPersistent`: `a_{k+1} q_k ≤ A N ≤ N log N`.
-/

namespace Principia.MathDB.P373701

/-- `q_{k+1} ≤ 2 a_{k+1} q_k` when every quotient is `≥ 1`. -/
theorem qden_succ_le_two_mul (a : ℕ → ℕ) (hpos : ∀ j, 1 ≤ a j) :
    ∀ k, qden a (k + 1) ≤ 2 * (a (k + 1) * qden a k)
  | 0 => by simp [qden]; omega
  | m + 1 => by
      rw [qden_succ_succ]
      have h1 := qden_le_succ a hpos m
      have h2 := hpos (m + 2)
      nlinarith [Nat.zero_le (qden a (m + 1))]

/-- `q_k ≥ k`, so the denominators eventually exceed any `N`. -/
theorem le_qden (a : ℕ → ℕ) (hpos : ∀ j, 1 ≤ a j) : ∀ k, k ≤ qden a k
  | 0 => Nat.zero_le _
  | 1 => by simpa [qden] using hpos 1
  | m + 2 => by
      rw [qden_succ_succ]
      have h1 := le_qden a hpos (m + 1)
      have h0 : 1 ≤ qden a m := (qden_mono a hpos (Nat.zero_le m)).trans' (by simp [qden])
      nlinarith [hpos (m + 2)]

theorem convergent_empty_proof : ConvergentEmpty := by
  intro N hN θ hθ hconv
  have hpos := pq_pos hθ
  have hex : ∃ m, N < qden (pq θ) m := ⟨N + 1, by have := le_qden _ hpos (N + 1); omega⟩
  set m := Nat.find hex with hm
  have hmN : N < qden (pq θ) m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hmN; simp [qden] at hmN; omega
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hkN : qden (pq θ) k ≤ N := by
    have := Nat.find_min hex (show k < m by omega)
    omega
  rw [hk] at hmN
  have h2 := qden_succ_le_two_mul _ hpos k
  have hC := hconv k hkN
  have hl := two_le_log hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hbig : (N : ℝ) < 2 * ((pq θ (k + 1) * qden (pq θ) k : ℕ) : ℝ) := by
    exact_mod_cast (show N < 2 * (pq θ (k + 1) * qden (pq θ) k) by omega)
  have : (N : ℝ) / Real.log N ≤ N / 2 := div_le_div_of_nonneg_left hN0.le (by norm_num) hl
  linarith

theorem bounded_never_persistent_proof : BoundedNeverPersistent := by
  rintro N A θ hA hlog ⟨k, hkN, hbig⟩
  have h1 : pq θ (k + 1) * qden (pq θ) k ≤ A * N :=
    Nat.mul_le_mul (hA (k + 1)) hkN
  have h1' : ((pq θ (k + 1) * qden (pq θ) k : ℕ) : ℝ) ≤ (A : ℝ) * N := by exact_mod_cast h1
  have h2 : (A : ℝ) * N ≤ N * Real.log N := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
  linarith

end Principia.MathDB.P373701
