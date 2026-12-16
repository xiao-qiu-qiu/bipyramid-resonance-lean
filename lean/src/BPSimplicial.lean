import BPFaces
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Logic.Equiv.Option

/-! Each apex together with the entire base forms a full-dimensional simplex. -/
namespace BP

variable {d : ℕ}

private def simplexVertex (b : Bool) : Option (Fin d) → Vertex d
  | none => .inr b
  | some i => .inl i

private theorem spokes_independent (hd : 4 ≤ d) (a : Bool → ℝ)
    (ha : a false * a true < 0) (b : Bool) :
    LinearIndependent ℝ (fun i : Fin d =>
      (pos a (.inl i) - pos a (.inr b) : Fin d → ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hb : a b ≠ 0 := by
    cases b
    · exact left_ne_zero_of_mul ha.ne
    · exact right_ne_zero_of_mul ha.ne
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  -- Summing the coordinate equations cancels the centered base contributions.
  have hcoord (j : Fin d) :
      c j - (∑ k, c k) / d - (∑ k, c k) * a b = 0 := by
    simpa [Finset.sum_apply, pos, mul_sub, Finset.sum_sub_distrib, mul_ite,
      ← Finset.sum_mul, div_eq_mul_inv] using congrFun hc j
  have hsum : (∑ k, c k) = 0 := by
    have h := Finset.sum_eq_zero (s := Finset.univ) (fun j _ => hcoord j)
    simpa [Finset.sum_sub_distrib, nsmul_eq_mul, mul_div_cancel₀ _ hdR, hdR, hb] using h
  intro j
  simpa [hsum] using hcoord j

private theorem simplex_independent (hd : 4 ≤ d) (a : Bool → ℝ)
    (ha : a false * a true < 0) (b : Bool) :
    AffineIndependent ℝ ((pos a : Field d) ∘ simplexVertex b) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ none]
  let e : Fin d ≃ {v : Option (Fin d) // v ≠ none} :=
    Equiv.optionSubtype none ⟨Equiv.refl _, rfl⟩
  refine (linearIndependent_equiv' e ?_).mp (spokes_independent hd a ha b)
  funext i
  simp [e, simplexVertex, vsub_eq_sub]

theorem full_span {d : ℕ} (hd : 4 ≤ d) (a : Bool → ℝ) (ha : a false * a true < 0) :
    affineSpan ℝ (Set.range (pos a : Field d)) = ⊤ := by
  have h := (simplex_independent hd a ha false).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp)
  apply top_unique
  rw [← h]
  exact affineSpan_mono ℝ (Set.range_comp_subset_range _ _)

theorem face_independent {d : ℕ} (hd : 4 ≤ d) (a : Bool → ℝ) (ha : a false * a true < 0)
    (S : Set (Vertex d)) (hs : ∃ (i : Fin d) (b : Bool), Sum.inl i ∉ S ∧ Sum.inr b ∉ S) :
    AffineIndependent ℝ (fun v : S => pos a v.val) := by
  obtain ⟨_, b, _, hb⟩ := hs
  -- Omitting b alone suffices to embed S in the simplex with apex !b.
  let f : S → Option (Fin d) := fun v => Sum.elim some (fun _ => none) v.val
  have hf (v : S) : simplexVertex (!b) (f v) = v.val := by
    rcases v with ⟨i | c, hv⟩
    · rfl
    · have hcb : c ≠ b := by
        rintro rfl
        exact hb hv
      exact congrArg Sum.inr (Bool.eq_not_iff.mpr hcb).symm
  have hinj : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    rw [← hf v, ← hf w, h]
  have hi := (simplex_independent hd a ha (!b)).comp_embedding (⟨f, hinj⟩ : S ↪ Option (Fin d))
  simpa only [Function.comp_def, Function.Embedding.coeFn_mk, hf] using hi

end BP
