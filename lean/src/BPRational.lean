import BPDet
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rational first variation of a two-vector Gram determinant and a four-cycle flex. -/

namespace BP

theorem rational_gram_derivative (x y u v : Fin 4 → ℚ) :
    HasDerivAt (fun t : ℚ =>
      let a := x + t • u
      let b := y + t • v
      Matrix.det !![a ⬝ᵥ a, a ⬝ᵥ b; b ⬝ᵥ a, b ⬝ᵥ b])
      (2 * ((x ⬝ᵥ u) * (y ⬝ᵥ y) + (x ⬝ᵥ x) * (y ⬝ᵥ v) -
        (x ⬝ᵥ y) * (u ⬝ᵥ y + x ⬝ᵥ v))) 0 := by
  simp only [Matrix.det_fin_two_of]
  refine (((dot_derivative x x u u).mul (dot_derivative y y v v)).sub
    ((dot_derivative x y u v).mul (dot_derivative y x v u))).congr_deriv ?_
  simp only [zero_smul, add_zero, dotProduct_comm u x, dotProduct_comm v y,
    dotProduct_comm y x, dotProduct_comm v x, dotProduct_comm y u]
  ring

-- If the two legs have squared length m and the base has squared length 2,
-- the three squared-length rates enter the determinant with weights 1, 1, m - 1.
private theorem isosceles_variation (x y u v : Fin 4 → ℚ) (m : ℚ)
    (hx : x ⬝ᵥ x = m) (hy : y ⬝ᵥ y = m) (hb : (x - y) ⬝ᵥ (x - y) = 2) :
    2 * ((x ⬝ᵥ u) * (y ⬝ᵥ y) + (x ⬝ᵥ x) * (y ⬝ᵥ v) -
      (x ⬝ᵥ y) * (u ⬝ᵥ y + x ⬝ᵥ v)) =
    2 * (x ⬝ᵥ u) + 2 * (y ⬝ᵥ v) + (m - 1) * (2 * ((x - y) ⬝ᵥ (u - v))) := by
  have hxy : x ⬝ᵥ y = m - 1 := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm y x] at hb
    linarith
  rw [hx, hy, hxy, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y u]
  ring

theorem rational_four_cycle :
    let X : Fin 4 → Fin 4 → ℚ :=
      ![![0, 1, 0, -1], ![1, 0, -1, 0], ![0, -1, 0, 1], ![-1, 0, 1, 0]]
    let p : (Fin 4 ⊕ Bool) → Fin 4 → ℚ := Sum.elim
      (fun i k => (if i = k then 1 else 0) - 1 / 4)
      (fun b _ => if b then 1 / 4 else -1 / 4)
    let v : (Fin 4 ⊕ Bool) → Fin 4 → ℚ := Sum.elim
      (fun i k => -X i k / 4) (fun _ _ => 0)
    (∀ (o : Fin 4 ⊕ Bool) (i j : Fin 4), i ≠ j → o ≠ .inl i → o ≠ .inl j →
      HasDerivAt (fun t : ℚ =>
        let a := p (.inl i) - p o + t • (v (.inl i) - v o)
        let b := p (.inl j) - p o + t • (v (.inl j) - v o)
        Matrix.det !![a ⬝ᵥ a, a ⬝ᵥ b; b ⬝ᵥ a, b ⬝ᵥ b]) 0 0) ∧
    HasDerivAt (fun t : ℚ =>
      let a := p (.inl 0) - p (.inl 1) + t • (v (.inl 0) - v (.inl 1))
      a ⬝ᵥ a) 1 0 := by
  intro X p v
  let m : (Fin 4 ⊕ Bool) → ℚ := Sum.elim (fun _ => 2) (fun _ => 1)
  let s : (Fin 4 ⊕ Bool) → Fin 4 → ℚ := Sum.elim X (fun _ _ => 0)
  have edge (o : Fin 4 ⊕ Bool) (i : Fin 4) (hi : o ≠ .inl i) :
      (p (.inl i) - p o) ⬝ᵥ (p (.inl i) - p o) = m o ∧
      2 * ((p (.inl i) - p o) ⬝ᵥ (v (.inl i) - v o)) = s o i := by
    cases o with
    | inl k =>
      revert hi
      fin_cases k <;> fin_cases i <;>
        norm_num [p, v, m, s, X, dotProduct, Fin.sum_univ_succ]
    | inr b =>
      cases b <;> fin_cases i <;>
        norm_num [p, v, m, s, X, dotProduct, Fin.sum_univ_succ]
  constructor
  · intro o i j hij hi hj
    have hbase := edge (.inl j) i (by simp [hij.symm])
    have hsum : s o i + s o j + (m o - 1) * s (.inl j) i = 0 := by
      cases o with
      | inr b => simp [m, s]
      | inl k =>
        have cycle : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
            X a b + X a c + X c b = 0 := by
          norm_num [Fin.forall_fin_succ, X]
        norm_num [s, m]
        exact cycle k i j (by simpa using hi) (by simpa using hj) hij
    refine (rational_gram_derivative (p (.inl i) - p o) (p (.inl j) - p o)
      (v (.inl i) - v o) (v (.inl j) - v o)).congr_deriv ?_
    rw [isosceles_variation _ _ _ _ (m o) (edge o i hi).1 (edge o j hj).1
      (by rw [sub_sub_sub_cancel_right]; exact hbase.1),
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, (edge o i hi).2,
      (edge o j hj).2, hbase.2]
    exact hsum
  · let x := p (.inl 0) - p (.inl 1)
    let u := v (.inl 0) - v (.inl 1)
    refine (dot_derivative x x u u).congr_deriv ?_
    rw [dotProduct_comm u x, ← two_mul]
    exact (edge (.inl 1) 0 (by decide)).2

end BP
