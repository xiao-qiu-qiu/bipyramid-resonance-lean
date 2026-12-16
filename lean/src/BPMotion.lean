import BPBasic

/-! The common kernel of the base and spoke variations consists of Euclidean motions. -/
noncomputable section
namespace BP

open Matrix

variable {d : ℕ}

private def radialRows (a : Bool → ℝ) (b : Bool) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i => pos a (.inl i) - pos a (.inr b)

/-- The rows are `eᵢ - (1/d + a b) 1`. Each column sums to `-d * a b`. -/
private theorem radial_left_inverse (hd : (d : ℝ) ≠ 0) (a : Bool → ℝ) (b : Bool)
    (hb : a b ≠ 0) :
    ∃ S : Matrix (Fin d) (Fin d) ℝ, S * radialRows a b = 1 := by
  have hsum (j : Fin d) : ∑ k, radialRows a b k j = -((d : ℝ) * a b) := by
    simp [radialRows, pos, Finset.sum_sub_distrib, nsmul_eq_mul, hd]
  let c := (1 / (d : ℝ) + a b) / ((d : ℝ) * a b)
  refine ⟨Matrix.of fun i => Pi.single i 1 - c • (1 : Fin d → ℝ), ?_⟩
  ext i j
  change (Pi.single i 1 - c • (1 : Fin d → ℝ)) ⬝ᵥ (fun k => radialRows a b k j) = _
  rw [sub_dotProduct, single_one_dotProduct, smul_dotProduct, one_dotProduct, hsum,
    smul_eq_mul, mul_neg, Matrix.one_apply]
  dsimp only [radialRows, Matrix.of_apply, Pi.sub_apply, pos, c]
  rw [div_mul_cancel₀ _ (mul_ne_zero hd hb)]
  ring

/-- Recover the skew map from the polarized edge equations in the radial frame. -/
private theorem skew_of_radial {R W S : Matrix (Fin d) (Fin d) ℝ} (hS : S * R = 1)
    (h : ∀ i j, R i ⬝ᵥ W j = -(R j ⬝ᵥ W i)) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, Aᵀ = -A ∧ ∀ i, W i = A *ᵥ R i := by
  have hgram : R * Wᵀ = -(W * Rᵀ) := by
    ext i j
    change R i ⬝ᵥ W j = -(W i ⬝ᵥ R j)
    rw [h i j, dotProduct_comm (R j)]
  have hmap : Wᵀ = -(S * W) * Rᵀ := by
    calc
      Wᵀ = S * (R * Wᵀ) := by rw [← Matrix.mul_assoc, hS, Matrix.one_mul]
      _ = -(S * W) * Rᵀ := by rw [hgram, mul_neg, ← Matrix.mul_assoc, neg_mul]
  refine ⟨-(S * W), ?_, fun i => congrArg (fun M => M.col i) hmap⟩
  rw [transpose_neg, transpose_mul, hmap, Matrix.mul_assoc, ← transpose_mul, hS,
    transpose_one, Matrix.mul_one]

private theorem skew_dot_zero {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (x : Fin d → ℝ) : x ⬝ᵥ A *ᵥ x = 0 := by
  have h := dotProduct_transpose_mulVec A x x
  rw [hA, neg_mulVec, dotProduct_neg] at h
  linarith only [h]

theorem motion_iff {d : ℕ} (hd : 4 ≤ d) (a : Bool → ℝ) (ha : ∀ b, a b ≠ 0) (v : Field d) :
    (base (pos a) v = 0 ∧ spoke (pos a) v = 0) ↔
      ∃ (t : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
        (∀ i j, A i j = - A j i) ∧ ∀ i, v i = t + A.mulVec (pos a i) := by
  constructor
  · rintro ⟨hb, hs⟩
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrad (b : Bool) (i : Fin d) :
        radialRows a b i ⬝ᵥ (v (.inl i) - v (.inr b)) = 0 := by
      have h : rate (pos a) v (.inl i) (.inr b) = 0 := by
        rw [rate_symm]
        exact congrFun (congrFun hs b) i
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    -- Use the true apex as the origin for the simplex of base vertices.
    let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i => v (.inl i) - v (.inr true)
    have hdiag (i : Fin d) : radialRows a true i ⬝ᵥ W i = 0 := hrad true i
    have hpair (i j : Fin d) :
        radialRows a true i ⬝ᵥ W j = -(radialRows a true j ⬝ᵥ W i) := by
      have h : 2 * ((radialRows a true i - radialRows a true j) ⬝ᵥ (W i - W j)) = 0 := by
        change 2 * (((pos a (.inl i) - pos a (.inr true)) -
          (pos a (.inl j) - pos a (.inr true))) ⬝ᵥ
          ((v (.inl i) - v (.inr true)) - (v (.inl j) - v (.inr true)))) = 0
        rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
        exact congrFun (congrFun hb i) j
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hdiag, hdiag] at h
      linarith only [h]
    obtain ⟨S, hS⟩ := radial_left_inverse hd' a true (ha true)
    obtain ⟨A, hA, hW⟩ := skew_of_radial hS hpair
    let t := v (.inr true) - A *ᵥ pos a (.inr true)
    have hbase (i : Fin d) : v (.inl i) = t + A *ᵥ pos a (.inl i) := by
      have h : v (.inl i) - v (.inr true) = A *ᵥ (pos a (.inl i) - pos a (.inr true)) := hW i
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub, sub_eq_iff_eq_add] at h
      exact h
    refine ⟨t, A, fun i j => congrArg (fun M => M j i) hA, ?_⟩
    rintro (i | b)
    · exact hbase i
    -- At either apex the residual is orthogonal to every radial row.
    obtain ⟨T, hT⟩ := radial_left_inverse hd' a b (ha b)
    apply sub_eq_zero.mp
    suffices h : radialRows a b *ᵥ (v (.inr b) - (t + A *ᵥ pos a (.inr b))) = 0 by
      have h' := congrArg (T *ᵥ ·) h
      rwa [mulVec_mulVec, hT, one_mulVec, mulVec_zero] at h'
    funext i
    change radialRows a b i ⬝ᵥ (v (.inr b) - (t + A *ᵥ pos a (.inr b))) = 0
    have he : A *ᵥ radialRows a b i = v (.inl i) - (t + A *ᵥ pos a (.inr b)) := by
      change A *ᵥ (pos a (.inl i) - pos a (.inr b)) = _
      rw [mulVec_sub, hbase, add_sub_add_left_eq_sub]
    rw [← sub_sub_sub_cancel_left _ _ (v (.inl i)), dotProduct_sub, ← he, skew_dot_zero hA,
      hrad, sub_zero]
  · rintro ⟨t, A, hA, hv⟩
    have hAt : Aᵀ = -A := Matrix.ext fun i j => hA j i
    have hz (i j : Vertex d) : rate (pos a) v i j = 0 := by
      rw [rate, hv i, hv j, add_sub_add_left_eq_sub, ← mulVec_sub, skew_dot_zero hAt, mul_zero]
    exact ⟨funext fun i => funext fun j => hz (.inl i) (.inl j),
      funext fun b => funext fun i => hz (.inr b) (.inl i)⟩

end BP
