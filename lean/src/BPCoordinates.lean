import BPBasic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The two Gram matrices and a right inverse to the base-edge differential. -/
noncomputable section
namespace BP

variable {d : ℕ}

def offset (d : ℕ) (a : Bool → ℝ) (b : Bool) := (d : ℝ) * (a b)^2 - 1 / d

lemma dot_base (a : Bool → ℝ) (i : Fin d) (w : Fin d → ℝ) :
    pos a (.inl i) ⬝ᵥ w = w i - 1 / (d : ℝ) * ∑ k, w k := by
  simp [dotProduct, pos, sub_mul, ite_mul, Finset.sum_sub_distrib, Finset.mul_sum]

lemma dot_apex (a : Bool → ℝ) (b : Bool) (w : Fin d → ℝ) :
    pos a (.inr b) ⬝ᵥ w = a b * ∑ k, w k := by
  simp [dotProduct, pos, Finset.mul_sum]

lemma base_sum_zero (a : Bool → ℝ) (i : Fin d) : ∑ k, pos a (.inl i) k = 0 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))
  simp [pos, Finset.sum_sub_distrib, hd]

lemma gram_base (a : Bool → ℝ) (i u w : Fin d) (hu : u ≠ i) (hw : w ≠ i) :
    (pos a (.inl u) - pos a (.inl i)) ⬝ᵥ (pos a (.inl w) - pos a (.inl i)) =
      (if u = w then 1 else 0) + 1 := by
  rw [sub_dotProduct, dot_base, dot_base]
  simp only [Pi.sub_apply, pos, ite_eq_right hu.symm, ite_eq_right hw, ↓reduceIte]
  rw [show (if w = u then (1 : ℝ) else 0) = (if u = w then 1 else 0) by simp [eq_comm]]
  ring

lemma gram_apex (a : Bool → ℝ) (b : Bool) (u w : Fin d) :
    (pos a (.inl u) - pos a (.inr b)) ⬝ᵥ (pos a (.inl w) - pos a (.inr b)) =
      (if u = w then 1 else 0) + offset d a b := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le u.val |>.trans_lt u.isLt))
  rw [sub_dotProduct, dot_base, dot_apex]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, base_sum_zero]
  simp only [pos, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, offset]
  rw [show (if w = u then (1 : ℝ) else 0) = (if u = w then 1 else 0) by simp [eq_comm]]
  field_simp
  ring

lemma rest_card (i j : Fin d) (hij : i ≠ j) : (rest i j).card = d - 2 := by
  rw [rest, Finset.card_erase_of_mem (by simp [hij.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

lemma offset_pos (hd : 4 ≤ d) (a : Bool → ℝ) (b : Bool) :
    0 < 1 + ((d - 2 : ℕ) : ℝ) * offset d a b := by
  have hd' : 4 ≤ (d : ℝ) := by exact_mod_cast hd
  have hpos : 0 < (d : ℝ) := by linarith
  have he : 1 + ((d - 2 : ℕ) : ℝ) * offset d a b =
      2 / (d : ℝ) + ((d - 2 : ℕ) : ℝ) * d * (a b)^2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat, offset]
    field_simp
    ring
  rw [he]
  positivity

/-- Keep both apices fixed. The base velocities are the rows of `-x / 4`. -/
def liftStrain (x : Strain d) : Field d
  | .inl i => fun k => -x i k / 4
  | .inr _ => 0

theorem lift_rates (a : Bool → ℝ) (x : Strain d) (hx : x ∈ balanced d) :
    base (pos a) (liftStrain x) = x ∧ spoke (pos a) (liftStrain x) = 0 := by
  obtain ⟨hs, hz, hr⟩ := hx
  constructor
  · funext i j
    unfold base rate
    rw [sub_dotProduct, dot_base, dot_base]
    simp only [Pi.sub_apply, liftStrain, hz, hs j i]
    ring
  · funext b i
    unfold spoke rate
    rw [sub_dotProduct, dot_apex, dot_base]
    simp [liftStrain, hz, ← Finset.sum_div, Finset.sum_neg_distrib, hr]

/-- Every unit normal to the zero-sum hyperplane is constant in these coordinates. -/
theorem normal_form (hd : 4 ≤ d) (n : Fin d → ℝ) (hn : n ⬝ᵥ n = 1)
    (hperp : ∀ w : Fin d → ℝ, (∑ k, w k) = 0 → n ⬝ᵥ w = 0) :
    ∃ t : ℝ, (∀ i, n i = t) ∧ (d : ℝ) * t^2 = 1 := by
  let j : Fin d := ⟨0, by omega⟩
  have h (i : Fin d) : n i = n j := by
    have hsub := hperp (Pi.single i 1 - Pi.single j 1) (by
      simp [Finset.sum_sub_distrib, Pi.single_apply])
    rwa [dotProduct_sub, dotProduct_single_one, dotProduct_single_one, sub_eq_zero] at hsub
  refine ⟨n j, h, ?_⟩
  have he : n = fun _ => n j := funext h
  calc
    _ = (fun _ : Fin d => n j) ⬝ᵥ (fun _ : Fin d => n j) := by simp [dotProduct, pow_two]
    _ = 1 := by rw [← he, hn]

end BP
