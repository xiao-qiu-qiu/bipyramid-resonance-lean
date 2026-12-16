import BPConvex
import BPFour
import BPRational

/-!
`BP.bipyramid_resonance` gives the exact quotient for arbitrary positive heights.
`BP.convex_bipyramid` certifies the facet and ridge description. Here we specialize
to the canonical normal, exhibiting counterexamples in every dimension in range.
-/
namespace BP

theorem tuned_witness (d : ℕ) (hd : 4 ≤ d) :
    let h := 1 / Real.sqrt (d : ℝ)
    let n : Fin d → ℝ := fun _ => h
    let p : (Fin d ⊕ Bool) → Fin d → ℝ :=
      Sum.elim (fun i k => (if i = k then 1 else 0) - 1 / (d : ℝ))
        (fun b => if b then h • n else (-h) • n)
    0 < h ∧ h^2 = 1 / (d : ℝ) ∧ n ⬝ᵥ n = 1 ∧
    (∀ w : Fin d → ℝ, (∑ k, w k) = 0 → n ⬝ᵥ w = 0) ∧
    affineSpan ℝ (Set.range p) = ⊤ ∧
    ∃ v : (Fin d ⊕ Bool) → Fin d → ℝ,
      (∀ i j : Fin d, i ≠ j → ∀ o : Fin d ⊕ Bool, o = .inl i ∨ (∃ b, o = .inr b) →
        let T := (Finset.univ.erase i).erase j
        let w := fun (t : ℝ) (u : T) =>
          (p (.inl u.val) - p o) + t • (v (.inl u.val) - v o)
        HasDerivAt (fun t : ℝ =>
          Real.sqrt (Matrix.of fun u k : T => w t u ⬝ᵥ w t k).det / (d - 2).factorial) 0 0) ∧
      ¬ ∃ (t : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
        (∀ i j, A i j = - A j i) ∧ ∀ i, v i = t + A.mulVec (p i) := by
  intro h n p
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh : 0 < h := by unfold h; positivity
  have hh2 : h^2 = 1 / (d : ℝ) := by
    unfold h
    rw [div_pow, one_pow, Real.sq_sqrt hd'.le]
  have hn : n ⬝ᵥ n = 1 := by
    simp [dotProduct, n, ← pow_two, hh2, hd'.ne']
  have hp (w : Fin d → ℝ) (hw : ∑ k, w k = 0) : n ⬝ᵥ w = 0 := by
    simp [dotProduct, n, ← Finset.mul_sum, hw]
  obtain ⟨F, E, hF, hE, _, hres, _⟩ := bipyramid_resonance d hd n hn hp h h hh hh
  refine ⟨hh, hh2, hn, hp, (convex_bipyramid d hd n hn hp h h hh hh).1, ?_⟩
  by_contra! hall
  apply (hres ⟨hh2, hh2⟩).1.not_ge
  intro v hv
  exact (hE v).mpr (hall v ((hF v).mp hv))

end BP
