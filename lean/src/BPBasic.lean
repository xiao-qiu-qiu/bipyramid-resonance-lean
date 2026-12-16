import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Coordinates, squared-edge variations and the space of balanced strains. -/
noncomputable section
namespace BP

abbrev Vertex (d : ℕ) := Fin d ⊕ Bool
abbrev Field (d : ℕ) := Vertex d → Fin d → ℝ
abbrev Strain (d : ℕ) := Fin d → Fin d → ℝ

variable {d : ℕ}

def pos (a : Bool → ℝ) : Field d
  | .inl i => fun k => (if i = k then 1 else 0) - 1 / (d : ℝ)
  | .inr b => fun _ => a b

def rate (p v : Field d) (i j : Vertex d) : ℝ :=
  2 * ((p i - p j) ⬝ᵥ (v i - v j))

def base (p v : Field d) : Strain d :=
  fun i j => rate p v (.inl i) (.inl j)

def spoke (p v : Field d) (b : Bool) (i : Fin d) : ℝ :=
  rate p v (.inr b) (.inl i)

def balanced (d : ℕ) : Submodule ℝ (Strain d) where
  carrier := {x | (∀ i j, x i j = x j i) ∧ (∀ i, x i i = 0) ∧ (∀ i, ∑ j, x i j = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hxx, hxs⟩ ⟨hy, hyy, hys⟩
    exact ⟨fun i j => congrArg₂ (· + ·) (hx i j) (hy i j),
      fun i => by simp [hxx, hyy], fun i => by simp [Finset.sum_add_distrib, hxs, hys]⟩
  smul_mem' := by
    rintro c x ⟨hx, hxx, hxs⟩
    exact ⟨fun i j => congrArg (c * ·) (hx i j), fun i => by simp [hxx],
      fun i => by simp [← Finset.mul_sum, hxs]⟩

@[simp] theorem rate_self (p v : Field d) (i : Vertex d) : rate p v i i = 0 := by
  simp [rate]

theorem rate_symm (p v : Field d) (i j : Vertex d) : rate p v i j = rate p v j i := by
  unfold rate
  rw [← neg_sub (p j), ← neg_sub (v j), neg_dotProduct, dotProduct_neg, neg_neg]

def rest (i j : Fin d) := (Finset.univ.erase i).erase j

end BP
