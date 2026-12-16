import BPVolume
import BPMotion
import BPDimension

/-! The quotient here is a quotient of actual vertex velocity fields. -/
noncomputable section
namespace BP

variable {d : ℕ}

private lemma rate_add (p v w : Field d) (i j : Vertex d) :
    rate p (v + w) i j = rate p v i j + rate p w i j := by
  simp only [rate, Pi.add_apply, add_sub_add_comm, dotProduct_add, mul_add]

private lemma rate_smul (p v : Field d) (r : ℝ) (i j : Vertex d) :
    rate p (r • v) i j = r * rate p v i j := by
  simp only [rate, Pi.smul_apply, ← smul_sub, dotProduct_smul, smul_eq_mul]
  ring

def baseMap (p : Field d) : Field d →ₗ[ℝ] Strain d where
  toFun := base p
  map_add' v w := funext fun i => funext fun j => rate_add p v w (.inl i) (.inl j)
  map_smul' r v := funext fun i => funext fun j => rate_smul p v r (.inl i) (.inl j)

def spokeMap (p : Field d) : Field d →ₗ[ℝ] (Bool → Fin d → ℝ) where
  toFun := spoke p
  map_add' v w := funext fun b => funext fun i => rate_add p v w (.inr b) (.inl i)
  map_smul' r v := funext fun b => funext fun i => rate_smul p v r (.inr b) (.inl i)

def motions (p : Field d) : Submodule ℝ (Field d) :=
  LinearMap.ker (baseMap p) ⊓ LinearMap.ker (spokeMap p)

def resonantSpace (p : Field d) : Submodule ℝ (Field d) :=
  (balanced d).comap (baseMap p) ⊓ LinearMap.ker (spokeMap p)

theorem motions_mem (p v : Field d) :
    v ∈ motions p ↔ base p v = 0 ∧ spoke p v = 0 := Iff.rfl

theorem resonant_mem (p v : Field d) :
    v ∈ resonantSpace p ↔ base p v ∈ balanced d ∧ spoke p v = 0 := Iff.rfl

lemma motions_le (p : Field d) : motions p ≤ resonantSpace p := by
  intro v hv
  obtain ⟨hb, hs⟩ := (motions_mem p v).mp hv
  exact (resonant_mem p v).mpr ⟨hb.symm ▸ (balanced d).zero_mem, hs⟩

/-- Restriction of the differential to the resonant velocity space. -/
def restriction (p : Field d) : resonantSpace p →ₗ[ℝ] Strain d :=
  (baseMap p).comp (resonantSpace p).subtype

lemma restriction_ker (p : Field d) :
    LinearMap.ker (restriction p) = (motions p).comap (resonantSpace p).subtype := by
  ext v
  change base p v.val = 0 ↔ v.val ∈ motions p
  rw [motions_mem]
  exact ⟨fun h => ⟨h, ((resonant_mem _ _).mp v.property).2⟩, And.left⟩

lemma restriction_range (a : Bool → ℝ) :
    LinearMap.range (restriction (pos a : Field d)) = balanced d := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ((resonant_mem _ _).mp v.property).1
  · intro hx
    obtain ⟨hb, hs⟩ := lift_rates a x hx
    exact ⟨⟨liftStrain x, (resonant_mem _ _).mpr ⟨hb.symm ▸ hx, hs⟩⟩, hb⟩

theorem quotient_dimension (hd : 4 ≤ d) (a : Bool → ℝ) :
    let p : Field d := pos a
    Module.finrank ℝ (resonantSpace p ⧸ (motions p).comap (resonantSpace p).subtype) =
      d * (d - 3) / 2 := by
  dsimp only
  rw [← restriction_ker, (restriction _).quotKerEquivRange.finrank_eq,
    restriction_range, balanced_finrank hd]

lemma proper_inclusion (hd : 4 ≤ d) (a : Bool → ℝ) :
    motions (pos a : Field d) < resonantSpace (pos a) := by
  refine lt_of_le_not_ge (motions_le _) fun h => ?_
  have he : (balanced d) = ⊥ := by
    rw [← restriction_range a]
    apply le_bot_iff.mp
    rintro x ⟨v, rfl⟩
    exact ((motions_mem _ _).mp (h v.property)).1
  have hn := balanced_finrank hd
  rw [he, finrank_bot] at hn
  have hle : 4 * 1 ≤ d * (d - 3) := Nat.mul_le_mul hd (by omega)
  omega

theorem dichotomy (hd : 4 ≤ d) (a : Bool → ℝ) (ha : ∀ b, a b ≠ 0)
    (T : Prop) (ht : T ↔ ∀ b, offset d a b = 0) :
    ∃ F E : Submodule ℝ (Field d),
      (∀ v, v ∈ F ↔ stationary (pos a) v) ∧
      (∀ v, v ∈ E ↔ ∃ (t : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ),
        (∀ i j, A i j = - A j i) ∧ ∀ i, v i = t + A.mulVec (pos a i)) ∧
      E ≤ F ∧
      (T → E < F ∧ Module.finrank ℝ (F ⧸ E.comap F.subtype) = d * (d - 3) / 2) ∧
      (¬T → F = E) := by
  have hm (v : Field d) := (motions_mem (pos a) v).trans (motion_iff hd a ha v)
  by_cases h : T
  · refine ⟨resonantSpace (pos a), motions (pos a), ?_, hm, motions_le _,
      fun _ => ⟨proper_inclusion hd a, quotient_dimension hd a⟩, fun hn => (hn h).elim⟩
    intro v
    rw [resonant_mem, stationary_iff hd, ← ht]
    simp [h]
  · refine ⟨motions (pos a), motions (pos a), ?_, hm, le_rfl, fun ht' => (h ht').elim,
      fun _ => rfl⟩
    intro v
    rw [motions_mem, stationary_iff hd, ← ht, or_iff_right h]
    exact ⟨fun ⟨hb, hs⟩ => ⟨hb.symm ▸ (balanced d).zero_mem, hs, hb⟩,
      fun ⟨_, hs, hb⟩ => ⟨hb, hs⟩⟩

end BP
