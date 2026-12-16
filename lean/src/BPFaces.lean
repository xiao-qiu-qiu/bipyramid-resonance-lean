import BPBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Classification of proper faces of a bipyramid by supporting hyperplanes. -/
namespace BP

variable {d : ℕ}

private theorem base_value (a : Bool → ℝ) (z : Fin d → ℝ) (i : Fin d) :
    z ⬝ᵥ pos a (.inl i) = z i - (∑ k, z k) / d := by
  simp [dotProduct, pos, mul_sub, Finset.sum_sub_distrib, mul_ite, div_eq_mul_inv,
    ← Finset.sum_mul]

private theorem apex_value (a : Bool → ℝ) (z : Fin d → ℝ) (b : Bool) :
    z ⬝ᵥ pos a (.inr b) = (∑ k, z k) * a b := by
  simp [dotProduct, pos, Finset.sum_mul]

private theorem apex_product (a : Bool → ℝ) (ha : a false * a true < 0)
    (b : Bool) (t : ℝ) (ht : t ≠ 0) : (t * a b) * (t * a (!b)) < 0 := by
  have h : a b * a (!b) < 0 := by
    cases b
    · exact ha
    · exact (mul_comm (a true) (a false)).trans_lt ha
  rw [show t * a b * (t * a (!b)) = t ^ 2 * (a b * a (!b)) by ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) h

-- Prescribing the sum of the coordinates controls both apex values.
private theorem support_apices (a : Bool → ℝ) (ha : a false * a true < 0)
    (S : Set (Vertex d)) (b : Bool) (hb : Sum.inr b ∉ S) (r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, ∀ c : Bool, t * a c ≤ r ∧ (Sum.inr c ∈ S ↔ t * a c = r) := by
  have cases_b (c : Bool) : c = b ∨ c = !b := by cases b <;> cases c <;> simp
  by_cases hc : Sum.inr (!b) ∈ S
  · have hn : a (!b) ≠ 0 := by
      have h := apex_product a ha b 1 one_ne_zero
      intro he
      simp [he] at h
    let t := r / a (!b)
    have he : t * a (!b) = r := div_mul_cancel₀ _ hn
    have hp := apex_product a ha b t (div_ne_zero hr.ne' hn)
    rw [he] at hp
    have hl : t * a b < r := (neg_of_mul_neg_left hp hr.le).trans hr
    refine ⟨t, fun c => ?_⟩
    rcases cases_b c with rfl | rfl
    · exact ⟨hl.le, iff_of_false hb hl.ne⟩
    · exact ⟨he.le, iff_of_true hc he⟩
  · refine ⟨0, fun c => ?_⟩
    have h : Sum.inr c ∉ S := by rcases cases_b c with rfl | rfl <;> assumption
    rw [zero_mul]
    exact ⟨hr.le, iff_of_false h hr.ne⟩

theorem faces_iff {d : ℕ} (hd : 4 ≤ d) (a : Bool → ℝ) (ha : a false * a true < 0)
    (S : Set (Vertex d)) (hS : S ≠ Set.univ) :
    (∃ (z : Fin d → ℝ) (r : ℝ), (∀ i : Vertex d, z ⬝ᵥ pos a i ≤ r) ∧
      ∀ i : Vertex d, i ∈ S ↔ z ⬝ᵥ pos a i = r) ↔
    (∃ (i : Fin d) (b : Bool), Sum.inl i ∉ S ∧ Sum.inr b ∉ S) := by
  have hd' : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd'
  constructor
  · rintro ⟨z, r, hle, heq⟩
    have hsum : ∑ i : Fin d, z ⬝ᵥ pos a (.inl i) = 0 := by
      simp [base_value, Finset.sum_sub_distrib, nsmul_eq_mul, mul_div_cancel₀ _ hdR.ne']
    have ht (h : (∑ k, z k) ≠ 0) :
        (z ⬝ᵥ pos a (.inr false)) * (z ⬝ᵥ pos a (.inr true)) < 0 := by
      rw [apex_value, apex_value]
      exact apex_product a ha false _ h
    have hr : 0 < r := by
      by_contra! hr
      have hz : (∑ k, z k) = 0 := by
        by_contra hn
        exact (ht hn).not_ge (mul_nonneg_of_nonpos_of_nonpos
          ((hle _).trans hr) ((hle _).trans hr))
      have hr0 : r = 0 := by
        have h := hle (.inr false)
        rw [apex_value, hz, zero_mul] at h
        exact le_antisymm hr h
      subst r
      apply hS
      apply Set.eq_univ_of_forall
      intro v
      apply (heq v).2
      cases v with
      | inl i =>
        exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hle (.inl j))).mp
          hsum i (Finset.mem_univ _)
      | inr b => rw [apex_value, hz, zero_mul]
    have hbase : ∃ i : Fin d, Sum.inl i ∉ S := by
      by_contra! hall
      have h (i : Fin d) := (heq (.inl i)).mp (hall i)
      simp [h, nsmul_eq_mul, hdR.ne', hr.ne'] at hsum
    have hapex : ∃ b : Bool, Sum.inr b ∉ S := by
      by_contra! hall
      have h (b : Bool) := (heq (.inr b)).mp (hall b)
      have hn : (∑ k, z k) ≠ 0 := by
        intro hz
        have he := h false
        rw [apex_value, hz, zero_mul] at he
        exact hr.ne he
      have hp := ht hn
      rw [h, h] at hp
      exact hp.not_ge (mul_self_nonneg _)
    obtain ⟨i, hi⟩ := hbase
    obtain ⟨b, hb⟩ := hapex
    exact ⟨i, b, hi, hb⟩
  · classical
    rintro ⟨i, b, hi, hb⟩
    -- The missing base vertex makes the mean of the weights strictly negative.
    let w : Fin d → ℝ := fun j => if Sum.inl j ∈ S then 0 else -1
    have hw : (∑ j, w j) < 0 := by
      apply Finset.sum_neg'
      · intro j _
        unfold w
        split <;> simp
      · exact ⟨i, Finset.mem_univ _, by simp [w, hi]⟩
    let r := -(∑ j, w j) / (d : ℝ)
    have hr : 0 < r := div_pos (neg_pos.mpr hw) hdR
    obtain ⟨t, ht⟩ := support_apices a ha S b hb r hr
    let z : Fin d → ℝ := fun j => w j + (t - ∑ k, w k) / d
    have hz : ∑ j, z j = t := by
      simp [z, Finset.sum_add_distrib, nsmul_eq_mul, mul_div_cancel₀ _ hdR.ne']
    have hs (v : Vertex d) : z ⬝ᵥ pos a v ≤ r ∧ (v ∈ S ↔ z ⬝ᵥ pos a v = r) := by
      cases v with
      | inl j =>
        have he : z ⬝ᵥ pos a (.inl j) = w j + r := by
          rw [base_value, hz]
          unfold z r
          ring
        rw [he]
        by_cases hj : Sum.inl j ∈ S
        · simp [w, hj]
        · have hl : -1 + r < r := by linarith
          simp [w, hj, hl.le, hl.ne]
      | inr c =>
        rw [apex_value, hz]
        exact ht c
    exact ⟨z, r, fun v => (hs v).1, fun v => (hs v).2⟩

end BP
