module

public import Benford373701.Problem

@[expose] public section

/-!
# Module A, step 1: the persistent interval `J₊ = (A/(A+1), 1)` for real `θ`

The development proves `persistent_of_cylinder_plus` for an abstract quotient sequence.
Here we connect it to the real Gauss-map quotients `pq θ`: every `θ ∈ (N²/(N²+1), 1)` is persistent.
-/

namespace Principia.MathDB.P373701

/-- On `(1/2, 1)` the first quotient is `1` and the next Gauss iterate is `(1-θ)/θ`. -/
theorem gauss_step_of_half_lt {θ : ℝ} (h0 : 1 / 2 < θ) (h1 : θ < 1) :
    pq θ 1 = 1 ∧ gaussOrbit θ 1 = (1 - θ) / θ := by
  have hθpos : 0 < θ := by linarith
  have hfract : Int.fract θ = θ := Int.fract_eq_self.mpr ⟨hθpos.le, h1⟩
  have hinv1 : 1 < 1 / θ := by rw [lt_div_iff₀ hθpos]; linarith
  have hinv2 : 1 / θ < 2 := by rw [div_lt_iff₀ hθpos]; linarith
  have hfl : ⌊1 / θ⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · show ⌊1 / gaussOrbit θ 0⌋₊ = 1
    simp only [gaussOrbit, hfract]
    rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  · show Int.fract (1 / gaussOrbit θ 0) = (1 - θ) / θ
    simp only [gaussOrbit, hfract]
    rw [Int.fract, hfl]; field_simp; push_cast; ring

/-- On `(A/(A+1), 1)` with `A ≥ 1`, the second quotient is at least `A`. -/
theorem pq_two_ge {A : ℕ} (hA : 1 ≤ A) {θ : ℝ} (h0 : (A : ℝ) / (A + 1) < θ) (h1 : θ < 1) :
    A ≤ pq θ 2 := by
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hhalf : 1 / 2 < θ := by
    have : (1 : ℝ) / 2 ≤ (A : ℝ) / (A + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  obtain ⟨-, hg⟩ := gauss_step_of_half_lt hhalf h1
  have hθpos : 0 < θ := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  show A ≤ ⌊1 / gaussOrbit θ 1⌋₊
  rw [hg, one_div_div]
  apply Nat.le_floor
  rw [le_div_iff₀ h1θ]
  rw [div_lt_iff₀ (by linarith)] at h0
  nlinarith

/-- **Every `θ ∈ (N²/(N²+1), 1)` is persistent at depth `N`.** -/
theorem persistent_of_mem_Jplus {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (h0 : ((N ^ 2 : ℕ) : ℝ) / ((N ^ 2 : ℕ) + 1) < θ) (h1 : θ < 1) : Persistent N (pq θ) := by
  have hA : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN
  have hhalf : 1 / 2 < θ := by
    have hA' : (1 : ℝ) ≤ ((N ^ 2 : ℕ) : ℝ) := by exact_mod_cast hA
    have : (1 : ℝ) / 2 ≤ ((N ^ 2 : ℕ) : ℝ) / ((N ^ 2 : ℕ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  exact persistent_of_cylinder_plus N (pq θ) hN (gauss_step_of_half_lt hhalf h1).1
    (pq_two_ge hA h0 h1)

end Principia.MathDB.P373701
