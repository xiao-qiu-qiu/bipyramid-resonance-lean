import BPCoordinates
import BPFaces
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.Convex.Hull

/-! Match the support sets of the convex hull to the actual Gram indices. -/
namespace BP
open Finset

variable {d : ℕ}

def supported (p : Field d) (S : Set (Vertex d)) : Prop :=
  ∃ (z : Fin d → ℝ) (r : ℝ), (∀ x ∈ convexHull ℝ (Set.range p), z ⬝ᵥ x ≤ r) ∧
    ∀ v, v ∈ S ↔ z ⬝ᵥ p v = r

theorem supported_iff (hd : 4 ≤ d) (a : Bool → ℝ) (ha : a false * a true < 0)
    (S : Set (Vertex d)) (hS : S ≠ Set.univ) :
    supported (pos a) S ↔ (∃ (i : Fin d) (b : Bool), Sum.inl i ∉ S ∧ Sum.inr b ∉ S) := by
  rw [← faces_iff hd a ha S hS]
  constructor
  · rintro ⟨z, r, h, he⟩
    exact ⟨z, r, fun v => h _ (subset_convexHull ℝ _ (Set.mem_range_self v)), he⟩
  · rintro ⟨z, r, h, he⟩
    have hl : IsLinearMap ℝ (fun x => z ⬝ᵥ x) :=
      ⟨fun _ _ => dotProduct_add _ _ _, fun c x => dotProduct_smul c z x⟩
    refine ⟨z, r, convexHull_min ?_ (convex_halfSpace_le hl r), he⟩
    rintro _ ⟨v, rfl⟩
    exact h v

def ridgeSet (i j : Fin d) (o : Vertex d) : Finset (Vertex d) :=
  insert o ((rest i j).image Sum.inl)

lemma ridge_data (hd : 4 ≤ d) (i j : Fin d) (hij : i ≠ j) (o : Vertex d)
    (ho : o = .inl i ∨ ∃ b, o = .inr b) :
    (ridgeSet i j o).card = d - 1 ∧
      ∃ b : Bool, Sum.inl j ∉ ridgeSet i j o ∧ Sum.inr b ∉ ridgeSet i j o := by
  constructor
  · have hnot : o ∉ (rest i j).image Sum.inl := by
      rcases ho with rfl | ⟨b, rfl⟩ <;> simp [rest]
    rw [ridgeSet, card_insert_of_notMem hnot, card_image_of_injective _ Sum.inl_injective,
      rest_card i j hij]
    omega
  · rcases ho with rfl | ⟨b, rfl⟩
    · exact ⟨false, by simp [ridgeSet, rest, hij.symm]⟩
    · exact ⟨!b, by simp [ridgeSet, rest]⟩

-- After removing a missing base point and a missing apex, just one more label
-- must be removed from the remaining d labels.
lemma ridge_of_missing (hd : 4 ≤ d) (S : Finset (Vertex d)) (hs : S.card = d - 1)
    (j : Fin d) (b : Bool) (hj : Sum.inl j ∉ S) (hb : Sum.inr b ∉ S) :
    ∃ (i j : Fin d) (o : Vertex d), i ≠ j ∧
      (o = .inl i ∨ ∃ b, o = .inr b) ∧ S = ridgeSet i j o := by
  let A := ((univ : Finset (Vertex d)).erase (.inl j)).erase (.inr b)
  have hA : S ⊆ A := by
    intro v hv
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hv hb, mem_erase.mpr
      ⟨ne_of_mem_of_not_mem hv hj, mem_univ _⟩⟩
  have hcard : A.card = d := by
    unfold A
    rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨v, hv⟩ := card_eq_one.mp (show (A \ S).card = 1 by
    rw [card_sdiff_of_subset hA, hcard, hs]
    omega)
  have hvA : v ∈ A := (mem_sdiff.mp (show v ∈ A \ S by rw [hv]; simp)).1
  have he : S = A.erase v := by
    rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self hA]
  rw [he]
  cases v with
  | inl i =>
    have hij : i ≠ j := by simpa [A] using hvA
    refine ⟨i, j, .inr (!b), hij, .inr ⟨_, rfl⟩, ?_⟩
    ext (k | c)
    · simp [A, ridgeSet, rest, and_comm]
    · cases c <;> cases b <;> simp [A, ridgeSet]
  | inr c =>
    have hcb : c ≠ b := by simpa [A] using hvA
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨i, hij⟩ := exists_ne j
    refine ⟨i, j, .inl i, hij, .inl rfl, ?_⟩
    ext (k | e)
    · by_cases hki : k = i
      · simp [A, ridgeSet, hki, hij]
      · simp [A, ridgeSet, rest, hki]
    · have he' : e = b ∨ e = c := by cases b <;> cases c <;> cases e <;> simp_all
      rcases he' with rfl | rfl <;> simp [A, ridgeSet]

theorem ridges_iff (hd : 4 ≤ d) (a : Bool → ℝ) (ha : a false * a true < 0)
    (S : Finset (Vertex d)) :
    (S.card = d - 1 ∧ supported (pos a : Field d) (S : Set (Vertex d))) ↔
      ∃ (i j : Fin d) (o : Vertex d), i ≠ j ∧
        (o = .inl i ∨ ∃ b, o = .inr b) ∧ S = ridgeSet i j o := by
  constructor
  · rintro ⟨hs, h⟩
    have hS : (S : Set (Vertex d)) ≠ Set.univ := by
      intro he
      have hEq : S = univ := coe_injective (he.trans coe_univ.symm)
      rw [hEq, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hs
      omega
    obtain ⟨j, b, hj, hb⟩ := (supported_iff hd a ha S hS).mp h
    exact ridge_of_missing hd S hs j b hj hb
  · rintro ⟨i, j, o, hij, ho, rfl⟩
    obtain ⟨hc, b, hj, hb⟩ := ridge_data hd i j hij o ho
    have hS : (ridgeSet i j o : Set (Vertex d)) ≠ Set.univ :=
      fun he => hj (show .inl j ∈ (ridgeSet i j o : Set (Vertex d)) by rw [he]; trivial)
    exact ⟨hc, (supported_iff hd a ha _ hS).mpr ⟨j, b, hj, hb⟩⟩

end BP
