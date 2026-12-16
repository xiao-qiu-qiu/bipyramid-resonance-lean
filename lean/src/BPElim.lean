import BPBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elimination of the base and apex ridge equations. -/

namespace BP

open Finset

def equations {d : ℕ} (c : Bool → ℝ) (x : Strain d) (s : Bool → Fin d → ℝ) : Prop :=
  ∀ i j : Fin d, i ≠ j →
    ((∑ u ∈ rest i j, x i u) +
      (1 : ℝ) / 2 * (∑ u ∈ rest i j, ∑ w ∈ rest i j, x u w) = 0) ∧
    (∀ b, (∑ u ∈ rest i j, s b u) +
      c b / 2 * (∑ u ∈ rest i j, ∑ w ∈ rest i j, x u w) = 0)

variable {d : ℕ}

private theorem sum_rest {i j : Fin d} (hij : i ≠ j) (f : Fin d → ℝ) :
    (∑ u ∈ rest i j, f u) = (∑ u, f u) - f i - f j := by
  rw [rest, sum_erase_eq_sub (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
    sum_erase_eq_sub (mem_univ i)]

-- Removing two rows and columns subtracts the two off-diagonal corners twice.
private theorem sum_rest_square (x : Strain d) (hsymm : ∀ i j, x i j = x j i)
    (hdiag : ∀ i, x i i = 0) {i j : Fin d} (hij : i ≠ j) :
    (∑ u ∈ rest i j, ∑ w ∈ rest i j, x u w) =
      (∑ u, ∑ w, x u w) - 2 * (∑ w, x i w) - 2 * (∑ w, x j w) + 2 * x i j := by
  have col (v : Fin d) : (∑ u, x u v) = ∑ u, x v u :=
    sum_congr rfl fun u _ => hsymm u v
  simp_rw [sum_rest hij]
  rw [sum_sub_distrib, sum_sub_distrib, col i, col j, hdiag, hdiag, hsymm j i]
  ring

-- Used with k = 2 for the row sums and k = 1 for each apex.
private theorem zero_of_total_eq_mul (f : Fin d → ℝ) {k : ℝ} (hk : k ≠ 0)
    (hkd : k < d) (h : ∀ i, (∑ j, f j) = k * f i) : ∀ i, f i = 0 := by
  have hsum : (∑ _i : Fin d, ∑ j, f j) = ∑ i, k * f i :=
    sum_congr rfl fun i _ => h i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hsum
  have hz : ((d : ℝ) - k) * (∑ j, f j) = 0 := by rw [sub_mul, hsum, sub_self]
  have htotal := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hkd.ne')
  exact fun i => (mul_eq_zero.mp ((h i).symm.trans htotal)).resolve_left hk

private theorem apex_zero (hd : (4 : ℝ) ≤ d) (x : Strain d) (hdiag : ∀ i, x i i = 0)
    (rows : ∀ i, ∑ j, x i j = 0) (a : ℝ) (f : Fin d → ℝ)
    (h : ∀ i j, i ≠ j → (∑ u, f u) - f i - f j + a * x i j = 0) :
    ∀ i, f i = 0 := by
  apply zero_of_total_eq_mul f one_ne_zero (by linarith)
  intro i
  have hsum : (∑ j ∈ univ.erase i, ((∑ u, f u) - f i - f j + a * x i j)) = 0 :=
    sum_eq_zero fun j hj => h i j (mem_erase.mp hj).1.symm
  rw [sum_erase_eq_sub (mem_univ i), sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, rows i, hdiag i] at hsum
  have hz : ((d : ℝ) - 2) * ((∑ u, f u) - f i) = 0 := by linarith only [hsum]
  rw [one_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by linarith))

theorem equations_iff {d : ℕ} (hd : 4 ≤ d) (c : Bool → ℝ) (x : Strain d)
    (s : Bool → Fin d → ℝ) (hsymm : ∀ i j, x i j = x j i) (hdiag : ∀ i, x i i = 0) :
    equations c x s ↔ x ∈ balanced d ∧ s = 0 ∧ ((∀ b, c b = 0) ∨ x = 0) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have base_iff (i j : Fin d) (hij : i ≠ j) :
      (∑ u ∈ rest i j, x i u) +
        (1 : ℝ) / 2 * (∑ u ∈ rest i j, ∑ w ∈ rest i j, x u w) = 0 ↔
      (∑ u, ∑ w, x u w) = 2 * (∑ w, x j w) := by
    rw [sum_rest hij, hdiag, sum_rest_square x hsymm hdiag hij]
    constructor <;> intro h <;> linarith only [h]
  have reduced (rows : ∀ i, ∑ j, x i j = 0) :
      equations c x s ↔
        ∀ i j, i ≠ j → ∀ b, (∑ u, s b u) - s b i - s b j + c b * x i j = 0 := by
    unfold equations
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
    rw [base_iff i j hij, sum_rest_square x hsymm hdiag hij]
    simp only [rows, sum_const_zero, mul_zero, sub_zero, zero_add, true_and]
    refine forall_congr' fun b => ?_
    rw [sum_rest hij, show c b / 2 * (2 * x i j) = c b * x i j by ring]
  constructor
  · intro h
    have rows : ∀ i, ∑ j, x i j = 0 := by
      apply zero_of_total_eq_mul (fun i => ∑ j, x i j) (k := 2) (by norm_num) (by linarith)
      intro j
      have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨i, hij⟩ := exists_ne j
      exact (base_iff i j hij).mp (h i j hij).1
    have hr := (reduced rows).mp h
    have hs : s = 0 := by
      funext b
      exact funext (apex_zero hd' x hdiag rows (c b) (s b) fun i j hij => hr i j hij b)
    refine ⟨⟨hsymm, hdiag, rows⟩, hs, ?_⟩
    by_cases hc : ∀ b, c b = 0
    · exact Or.inl hc
    right
    obtain ⟨b, hb⟩ := not_forall.mp hc
    funext i j
    by_cases hij : i = j
    · subst j
      exact hdiag i
    have hmul : c b * x i j = 0 := by simpa [hs] using hr i j hij b
    exact (mul_eq_zero.mp hmul).resolve_left hb
  · rintro ⟨hx, hs, hc⟩
    apply (reduced hx.2.2).mpr
    intro i j _ b
    rcases hc with hc | hx0
    · simp [hs, hc]
    · simp [hs, hx0]

end BP
