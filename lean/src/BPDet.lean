import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-! Determinants and first variations at a rank-one perturbation of the identity. -/

namespace BP

/-- The same entrywise differentiation works over the real and rational fields. -/
theorem dot_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜] {d : ℕ}
    (x y u v : Fin d → 𝕜) :
    HasDerivAt (fun t : 𝕜 => (x + t • u) ⬝ᵥ (y + t • v))
      (u ⬝ᵥ y + x ⬝ᵥ v) 0 := by
  have line (a b : 𝕜) : HasDerivAt (fun t : 𝕜 => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : 𝕜)).mul_const b).const_add a
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum ?_
  intro i _
  simpa using (line (x i) (u i)).fun_mul (line (y i) (v i))

theorem det_rank_one {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    (Matrix.of fun i j : ι => (if i = j then (1 : ℝ) else 0) + c).det =
      1 + (Fintype.card ι : ℝ) * c := by
  have h : (Matrix.of fun i j : ι => (if i = j then (1 : ℝ) else 0) + c) =
      1 + Matrix.replicateCol Unit (fun _ : ι => c) *
        Matrix.replicateRow Unit (fun _ : ι => (1 : ℝ)) := by
    ext i j
    simp [Matrix.one_apply, Matrix.mul_apply]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, nsmul_eq_mul]

-- Deleting one factor in the product rule still leaves a moved index.
private theorem moved_outside {ι : Type} {σ : Equiv.Perm ι} (hσ : σ ≠ 1) (i : ι) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := not_forall.mp (fun h => hσ (Equiv.ext h))
  by_cases h : j = i
  · subst j
    exact ⟨σ i, hj, σ.injective.ne hj⟩
  · exact ⟨j, h, hj⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem det_deriv_one (H : ℝ → Matrix ι ι ℝ) (D : Matrix ι ι ℝ)
    (hH : H 0 = 1) (hD : ∀ i j, HasDerivAt (fun t => H t i j) (D i j) 0) :
    HasDerivAt (fun t => (H t).det) (∑ i, D i i) 0 := by
  have term (σ : Equiv.Perm ι) :
      HasDerivAt (fun t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, H t (σ i) i)
        (if σ = 1 then ∑ i, D i i else 0) 0 := by
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i t => H t (σ i) i) (f' := fun i => D (σ i) i) (fun i _ => hD (σ i) i)
    by_cases hσ : σ = 1
    · subst σ
      simpa [hH] using hp
    · have hz (i : ι) : ∏ j ∈ Finset.univ.erase i, H 0 (σ j) j = 0 := by
        obtain ⟨j, hji, hj⟩ := moved_outside hσ i
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        simp [hH, hj]
      simpa [hσ, hz] using hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  simpa [Matrix.det_apply'] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => term σ)

-- Normalize by a fixed left inverse, then restore the determinant factor.
private theorem det_deriv_of_left_inverse (G : ℝ → Matrix ι ι ℝ) (D P : Matrix ι ι ℝ)
    (hP : P * G 0 = 1) (hD : ∀ i j, HasDerivAt (fun t => G t i j) (D i j) 0) :
    HasDerivAt (fun t => (G t).det) ((G 0).det * ∑ i, (P * D) i i) 0 := by
  have hPD (i j : ι) : HasDerivAt (fun t => (P * G t) i j) ((P * D) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (hD k j).const_mul (P i k)
  have hdet (t : ℝ) : (G 0).det * (P * G t).det = (G t).det := by
    rw [Matrix.det_mul, ← mul_assoc, mul_comm (G 0).det, ← Matrix.det_mul,
      hP, Matrix.det_one, one_mul]
  simpa only [hdet] using
    (det_deriv_one (fun t => P * G t) (P * D) hP hPD).const_mul (G 0).det

theorem gram_deriv (G : ℝ → Matrix ι ι ℝ) (c : ℝ) (s : ι → ℝ) (x : ι → ι → ℝ)
    (hx : ∀ i, x i i = 0) (hc : 0 < 1 + (Fintype.card ι : ℝ) * c)
    (hG : ∀ i j, G 0 i j = (if i = j then 1 else 0) + c)
    (hD : ∀ i j, HasDerivAt (fun t => G t i j) ((s i + s j - x i j) / 2) 0) :
    HasDerivAt (fun t => (G t).det) ((∑ i, s i) + c / 2 * ∑ i, ∑ j, x i j) 0 := by
  let D : Matrix ι ι ℝ := Matrix.of fun i j => (s i + s j - x i j) / 2
  let q := c / (1 + (Fintype.card ι : ℝ) * c)
  let P : Matrix ι ι ℝ := 1 - Matrix.of fun _ _ => q
  have entry (M : Matrix ι ι ℝ) (i j : ι) :
      (P * M) i j = M i j - q * ∑ k, M k j := by
    unfold P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Finset.mul_sum]
    rfl
  have hP : P * G 0 = 1 := by
    ext i j
    rw [entry]
    simp [hG, Matrix.one_apply, Finset.sum_add_distrib, nsmul_eq_mul, q, div_mul_cancel₀ _ hc.ne']
  have hdet : (G 0).det = 1 + (Fintype.card ι : ℝ) * c := by
    have h0 : G 0 = Matrix.of fun i j : ι => (if i = j then 1 else 0) + c := Matrix.ext hG
    rw [h0, det_rank_one]
  have hdiag : (∑ i, D i i) = ∑ i, s i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [D, Matrix.of_apply, hx]
    ring
  have htotal : (∑ i, ∑ j, D i j) =
      (Fintype.card ι : ℝ) * (∑ i, s i) - (∑ i, ∑ j, x i j) / 2 := by
    simp only [D, Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have h := det_deriv_of_left_inverse G D P hP hD
  simp only [hdet, entry, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiag] at h
  rw [Finset.sum_comm (f := fun i j => D j i), htotal, mul_sub, ← mul_assoc,
    show (1 + (Fintype.card ι : ℝ) * c) * q = c from mul_div_cancel₀ _ hc.ne'] at h
  convert h using 1
  ring

end BP
