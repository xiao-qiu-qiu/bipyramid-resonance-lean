import BPCoordinates
import BPDet
import BPElim
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Ridge volumes along a straight velocity path. The origin `o` is either the base
point `i` (so that only `j` is missing), or an apex (both `i` and `j` missing).
-/
noncomputable section
namespace BP

variable {d : ℕ}

def displacement (p v : Field d) (o u : Vertex d) (t : ℝ) : Fin d → ℝ :=
  (p u - p o) + t • (v u - v o)

def gram (p v : Field d) (i j : Fin d) (o : Vertex d) (t : ℝ) :
    Matrix (rest i j) (rest i j) ℝ :=
  Matrix.of fun u w =>
    displacement p v o (.inl u.val) t ⬝ᵥ displacement p v o (.inl w.val) t

def stationary (p v : Field d) : Prop :=
  ∀ i j : Fin d, i ≠ j → ∀ o : Vertex d, o = .inl i ∨ (∃ b, o = .inr b) →
    HasDerivAt (fun t : ℝ => Real.sqrt (gram p v i j o t).det / (d - 2).factorial) 0 0

lemma gram_entry_deriv (p v : Field d) (i j : Fin d) (o : Vertex d) (u w : rest i j) :
    HasDerivAt (fun t => gram p v i j o t u w)
      ((rate p v o (.inl u.val) + rate p v o (.inl w.val) - base p v u.val w.val) / 2) 0 := by
  have h := dot_derivative (p (.inl u.val) - p o) (p (.inl w.val) - p o)
    (v (.inl u.val) - v o) (v (.inl w.val) - v o)
  rw [dotProduct_comm (v (.inl u.val) - v o)] at h
  have he : (rate p v o (.inl u.val) + rate p v o (.inl w.val) -
      base p v u.val w.val) / 2 =
      (p (.inl w.val) - p o) ⬝ᵥ (v (.inl u.val) - v o) +
      (p (.inl u.val) - p o) ⬝ᵥ (v (.inl w.val) - v o) := by
    simp only [base, rate, sub_dotProduct, dotProduct_sub]
    ring
  rw [he]
  exact h

def coefficient (d : ℕ) (a : Bool → ℝ) : Vertex d → ℝ
  | .inl _ => 1
  | .inr b => offset d a b

lemma gram_initial (a : Bool → ℝ) (v : Field d) (i j : Fin d) (o : Vertex d)
    (ho : o = .inl i ∨ (∃ b, o = .inr b)) (u w : rest i j) :
    gram (pos a) v i j o 0 u w = (if u = w then 1 else 0) + coefficient d a o := by
  simp only [gram, Matrix.of_apply, displacement, zero_smul, add_zero]
  rw [show (if u = w then (1 : ℝ) else 0) = (if u.val = w.val then 1 else 0)
    by simp]
  rcases ho with rfl | ⟨b, rfl⟩
  · exact gram_base a i u.val w.val (Finset.mem_erase.mp (Finset.mem_erase.mp u.property).2).1
      (Finset.mem_erase.mp (Finset.mem_erase.mp w.property).2).1
  · exact gram_apex a b u.val w.val

lemma gram_regular (hd : 4 ≤ d) (a : Bool → ℝ) (v : Field d)
    (i j : Fin d) (hij : i ≠ j) (o : Vertex d) (ho : o = .inl i ∨ (∃ b, o = .inr b)) :
    (gram (pos a) v i j o 0).det = 1 + (Fintype.card (rest i j) : ℝ) * coefficient d a o ∧
    0 < 1 + (Fintype.card (rest i j) : ℝ) * coefficient d a o := by
  constructor
  · have he : gram (pos a) v i j o 0 =
        Matrix.of fun u w : rest i j => (if u = w then 1 else 0) + coefficient d a o :=
      Matrix.ext (gram_initial a v i j o ho)
    rw [he, det_rank_one]
  · rw [Fintype.card_coe, rest_card i j hij]
    rcases ho with rfl | ⟨b, rfl⟩
    · simp only [coefficient]
      positivity
    · exact offset_pos hd a b

lemma ridge_deriv (hd : 4 ≤ d) (a : Bool → ℝ) (v : Field d)
    (i j : Fin d) (hij : i ≠ j) (o : Vertex d) (ho : o = .inl i ∨ (∃ b, o = .inr b)) :
    HasDerivAt (fun t => (gram (pos a) v i j o t).det)
      ((∑ u ∈ rest i j, rate (pos a) v o (.inl u)) +
       coefficient d a o / 2 * ∑ u ∈ rest i j, ∑ w ∈ rest i j, base (pos a) v u w) 0 := by
  have h := gram_deriv (gram (pos a) v i j o) (coefficient d a o)
    (fun u => rate (pos a) v o (.inl u.val)) (fun u w => base (pos a) v u.val w.val)
    (fun _ => rate_self _ _ _) (gram_regular hd a v i j hij o ho).2
    (gram_initial a v i j o ho) (gram_entry_deriv (pos a) v i j o)
  rw [← Finset.sum_coe_sort (rest i j) (fun u => rate (pos a) v o (.inl u)),
      ← Finset.sum_coe_sort (rest i j) (fun u => ∑ w ∈ rest i j, base (pos a) v u w)]
  simpa only [Finset.sum_coe_sort] using h

private theorem volume_zero_iff {f : ℝ → ℝ} {r : ℝ} (m : ℕ) (h : 0 < f 0)
    (hf : HasDerivAt f r 0) :
    HasDerivAt (fun t => Real.sqrt (f t) / m.factorial) 0 0 ↔ r = 0 := by
  have hv := (hf.sqrt h.ne').div_const (m.factorial : ℝ)
  have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hs : 2 * Real.sqrt (f 0) ≠ 0 := by positivity
  constructor
  · intro hz
    simpa [div_eq_zero_iff, hfac, hs] using hv.unique hz
  · rintro rfl
    simpa using hv

theorem stationary_iff (hd : 4 ≤ d) (a : Bool → ℝ) (v : Field d) :
    stationary (pos a) v ↔
      base (pos a) v ∈ balanced d ∧ spoke (pos a) v = 0 ∧
      ((∀ b, offset d a b = 0) ∨ base (pos a) v = 0) := by
  rw [← equations_iff hd (offset d a) (base (pos a) v) (spoke (pos a) v)
    (fun i j => rate_symm _ _ _ _) (fun i => rate_self _ _ _)]
  unfold stationary equations
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
  have he (o : Vertex d) (ho : o = .inl i ∨ (∃ b, o = .inr b)) :=
    volume_zero_iff (d - 2) (show 0 < (gram (pos a) v i j o 0).det from
      (gram_regular hd a v i j hij o ho).1.symm ▸ (gram_regular hd a v i j hij o ho).2)
      (ridge_deriv hd a v i j hij o ho)
  constructor
  · intro h
    exact ⟨(he (.inl i) (.inl rfl)).mp (h _ (.inl rfl)), fun b =>
      (he (.inr b) (.inr ⟨b, rfl⟩)).mp (h _ (.inr ⟨b, rfl⟩))⟩
  · rintro ⟨hbase, hapex⟩ o ho
    apply (he o ho).mpr
    rcases ho with rfl | ⟨b, rfl⟩
    · exact hbase
    · exact hapex b

end BP
