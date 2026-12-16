import BPQuotient
import Mathlib.Tactic.FinCases

/-! The alternating four-cycle as a genuine real flex of the six-vertex polytope. -/
namespace BP

theorem real_four_cycle :
    let X : Fin 4 → Fin 4 → ℝ :=
      ![![0, 1, 0, -1], ![1, 0, -1, 0], ![0, -1, 0, 1], ![-1, 0, 1, 0]]
    let p : (Fin 4 ⊕ Bool) → Fin 4 → ℝ := Sum.elim
      (fun i k => (if i = k then 1 else 0) - 1 / 4)
      (fun b _ => if b then 1 / 4 else -1 / 4)
    let v : (Fin 4 ⊕ Bool) → Fin 4 → ℝ := Sum.elim
      (fun i k => -X i k / 4) (fun _ _ => 0)
    ∃ F E : Submodule ℝ ((Fin 4 ⊕ Bool) → Fin 4 → ℝ),
      (∀ u, u ∈ F ↔
        ∀ i j : Fin 4, i ≠ j → ∀ o : Fin 4 ⊕ Bool, o = .inl i ∨ (∃ b, o = .inr b) →
          let T := (Finset.univ.erase i).erase j
          let w := fun (t : ℝ) (k : T) =>
            (p (.inl k.val) - p o) + t • (u (.inl k.val) - u o)
          HasDerivAt (fun t : ℝ =>
            Real.sqrt (Matrix.of fun k l : T => w t k ⬝ᵥ w t l).det / 2) 0 0) ∧
      (∀ u, u ∈ E ↔ ∃ (t : Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ i j, A i j = - A j i) ∧ ∀ i, u i = t + A.mulVec (p i)) ∧
      E < F ∧ Module.finrank ℝ (F ⧸ E.comap F.subtype) = 2 ∧
      v ∈ F ∧ v ∉ E ∧
      HasDerivAt (fun t : ℝ =>
        let w := p (.inl 0) - p (.inl 1) + t • (v (.inl 0) - v (.inl 1))
        w ⬝ᵥ w) 1 0 := by
  intro X p v
  let a : Bool → ℝ := fun b => if b then 1 / 4 else -1 / 4
  have ha (b : Bool) : a b ≠ 0 := by cases b <;> norm_num [a]
  have ht (b : Bool) : offset 4 a b = 0 := by cases b <;> norm_num [offset, a]
  have hp : p = pos a := by
    funext i k
    cases i <;> norm_num [p, pos, a]
  have hX : X ∈ balanced 4 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i <;> norm_num [X, Fin.sum_univ_succ]
  have hv : v = liftStrain X := by funext i k; cases i <;> rfl
  have hr : base p v = X ∧ spoke p v = 0 := by rw [hp, hv]; exact lift_rates a X hX
  refine ⟨resonantSpace p, motions p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have he : u ∈ resonantSpace p ↔ stationary p u := by
      rw [resonant_mem, hp, stationary_iff (by decide)]
      simp [ht]
    have hfac : ((4 - 2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    unfold stationary at he
    rw [hfac] at he
    exact he
  · intro u
    rw [motions_mem, hp]
    exact motion_iff (by decide) a ha u
  · rw [hp]
    exact proper_inclusion (by decide) a
  · rw [hp]
    exact quotient_dimension (by decide : 4 ≤ 4) a
  · exact (resonant_mem p v).mpr ⟨hr.1.symm ▸ hX, hr.2⟩
  · intro h
    have hzero := ((motions_mem _ _).mp h).1
    rw [hr.1] at hzero
    exact one_ne_zero (congrFun (congrFun hzero 0) 1 : (1 : ℝ) = 0)
  · let x := p (.inl 0) - p (.inl 1)
    let u := v (.inl 0) - v (.inl 1)
    refine (dot_derivative x x u u).congr_deriv ?_
    rw [dotProduct_comm u x, ← two_mul]
    exact congrFun (congrFun hr.1 0) 1

end BP
