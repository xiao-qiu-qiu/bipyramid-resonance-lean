import BPQuotient

/-! The two heights are ordinary Euclidean distances to the base hyperplane. -/
noncomputable section
namespace BP

def normalized {d : ℕ} (n : Fin d → ℝ) (hPlus hMinus : ℝ) : Field d :=
  Sum.elim (fun i k => (if i = k then 1 else 0) - 1 / (d : ℝ))
    (fun b => if b then hPlus • n else (-hMinus) • n)

lemma coordinates_of_normal {d : ℕ} (hd : 4 ≤ d) (n : Fin d → ℝ) (hn : n ⬝ᵥ n = 1)
    (hperp : ∀ w : Fin d → ℝ, (∑ k, w k) = 0 → n ⬝ᵥ w = 0)
    (hPlus hMinus : ℝ) (hp : 0 < hPlus) (hm : 0 < hMinus) :
    ∃ a : Bool → ℝ, normalized n hPlus hMinus = pos a ∧ a false * a true < 0 ∧
      (∀ b, a b ≠ 0) ∧
      ((hPlus^2 = 1 / (d : ℝ) ∧ hMinus^2 = 1 / (d : ℝ)) ↔ ∀ b, offset d a b = 0) := by
  obtain ⟨r, hr, hr2⟩ := normal_form hd n hn hperp
  have hr0 : r ≠ 0 := by intro he; simp [he] at hr2
  let a : Bool → ℝ := fun b => if b then hPlus * r else -hMinus * r
  have hc (h : ℝ) : (d : ℝ) * (h * r)^2 = h^2 := by
    rw [mul_pow, mul_left_comm, hr2, mul_one]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · funext v k
    rcases v with i | b
    · rfl
    · cases b <;> simp [normalized, pos, a, hr]
  · change -hMinus * r * (hPlus * r) < 0
    rw [show -hMinus * r * (hPlus * r) = -(hMinus * hPlus * r^2) by ring]
    exact neg_lt_zero.mpr (mul_pos (mul_pos hm hp) (sq_pos_of_ne_zero hr0))
  · intro b
    cases b <;> simp [a, hp.ne', hm.ne', hr0]
  · simp only [Bool.forall_bool, offset, a, Bool.false_eq_true, ↓reduceIte, hc, neg_sq,
      sub_eq_zero]
    exact and_comm

/-- Infinitesimal `(d-2)`-volume rigidity for the entire two-height family.
`F` consists of all stationary velocities, and `E` of all skew-affine ones. -/
theorem bipyramid_resonance (d : ℕ) (hd : 4 ≤ d)
    (n : Fin d → ℝ) (hn : n ⬝ᵥ n = 1)
    (hperp : ∀ w : Fin d → ℝ, (∑ k, w k) = 0 → n ⬝ᵥ w = 0)
    (hPlus hMinus : ℝ) (hp : 0 < hPlus) (hm : 0 < hMinus) :
    let p : (Fin d ⊕ Bool) → Fin d → ℝ :=
      Sum.elim (fun i k => (if i = k then 1 else 0) - 1 / (d : ℝ))
        (fun b => if b then hPlus • n else (-hMinus) • n)
    ∃ F E : Submodule ℝ ((Fin d ⊕ Bool) → Fin d → ℝ),
      (∀ v, v ∈ F ↔
        ∀ i j : Fin d, i ≠ j → ∀ o : Fin d ⊕ Bool, o = .inl i ∨ (∃ b, o = .inr b) →
          let T := (Finset.univ.erase i).erase j
          let w := fun (t : ℝ) (u : T) =>
            (p (.inl u.val) - p o) + t • (v (.inl u.val) - v o)
          HasDerivAt (fun t : ℝ =>
            Real.sqrt (Matrix.of fun u k : T => w t u ⬝ᵥ w t k).det / (d - 2).factorial) 0 0) ∧
      (∀ v, v ∈ E ↔ ∃ (t : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
        (∀ i j, A i j = - A j i) ∧ ∀ i, v i = t + A.mulVec (p i)) ∧
      E ≤ F ∧
      (hPlus^2 = 1 / (d : ℝ) ∧ hMinus^2 = 1 / (d : ℝ) →
        E < F ∧ Module.finrank ℝ (F ⧸ E.comap F.subtype) = d * (d - 3) / 2) ∧
      (hPlus^2 ≠ 1 / (d : ℝ) ∨ hMinus^2 ≠ 1 / (d : ℝ) → F = E) := by
  obtain ⟨a, he, _, ha, ht⟩ := coordinates_of_normal hd n hn hperp hPlus hMinus hp hm
  obtain ⟨F, E, hF, hE, hle, hdim, hoff⟩ := dichotomy hd a ha _ ht
  rw [← he] at hF hE
  exact ⟨F, E, hF, hE, hle, hdim, fun h => hoff fun ⟨h₁, h₂⟩ => h.elim (· h₁) (· h₂)⟩

end BP
