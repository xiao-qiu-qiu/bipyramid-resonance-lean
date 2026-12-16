import BPResonance
import BPRidges
import BPSimplicial

/-! Geometric certification of the measurement list in `bipyramid_resonance`. -/
namespace BP

theorem convex_bipyramid (d : ℕ) (hd : 4 ≤ d)
    (n : Fin d → ℝ) (hn : n ⬝ᵥ n = 1)
    (hperp : ∀ w : Fin d → ℝ, (∑ k, w k) = 0 → n ⬝ᵥ w = 0)
    (hPlus hMinus : ℝ) (hp : 0 < hPlus) (hm : 0 < hMinus) :
    let p : (Fin d ⊕ Bool) → Fin d → ℝ :=
      Sum.elim (fun i k => (if i = k then 1 else 0) - 1 / (d : ℝ))
        (fun b => if b then hPlus • n else (-hMinus) • n)
    let face := fun S : Set (Fin d ⊕ Bool) =>
      ∃ (z : Fin d → ℝ) (r : ℝ), (∀ x ∈ convexHull ℝ (Set.range p), z ⬝ᵥ x ≤ r) ∧
        ∀ v, v ∈ S ↔ z ⬝ᵥ p v = r
    affineSpan ℝ (Set.range p) = ⊤ ∧
    (∀ S : Set (Fin d ⊕ Bool), S ≠ Set.univ →
      (face S ↔ ∃ (i : Fin d) (b : Bool), Sum.inl i ∉ S ∧ Sum.inr b ∉ S) ∧
      (face S → AffineIndependent ℝ (fun v : S => p v.val))) ∧
    (∀ S : Finset (Fin d ⊕ Bool), (S.card = d - 1 ∧ face ↑S) ↔
      ∃ (i j : Fin d) (o : Fin d ⊕ Bool), i ≠ j ∧
        (o = .inl i ∨ ∃ b, o = .inr b) ∧
        S = insert o (((Finset.univ.erase i).erase j).image Sum.inl)) := by
  obtain ⟨a, he, ha, _⟩ := coordinates_of_normal hd n hn hperp hPlus hMinus hp hm
  have hs := full_span hd a ha
  rw [← he] at hs
  refine ⟨hs, ?_, ?_⟩
  · intro S hS
    have hf := supported_iff hd a ha S hS
    have hi := face_independent hd a ha S
    rw [← he] at hf hi
    exact ⟨hf, fun h => hi (hf.mp h)⟩
  · intro S
    have h := ridges_iff hd a ha S
    rw [← he] at h
    exact h

end BP
