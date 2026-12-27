module

public import FirstBit
public import Theorem8Statement

/-! Deletion of a parity coordinate identifies the odd-address family with a
Hamming ball. Both maps preserve covers at every dimension and size budget. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Finset Module
noncomputable section

variable {ι κ I : Type}

/-- Binary vectors of Hamming weight at most `B`. -/
def weightBall (κ : Type) [Fintype κ] (B : ℕ) : Set (Vec κ) :=
  {v | (univ.filter fun j => v j ≠ 0).card ≤ B}

private theorem transfer [Fintype ι] [Fintype κ] {S : Set (Vec ι)} {T : Set (Vec κ)}
    (L : Vec ι →ₗ[ZMod 2] Vec κ) (c : Vec κ)
    (h : ∀ y ∈ T, ∃ x ∈ S, L x + c = y) {q n : ℕ} (hc : Covered S q n) :
    Covered T q n := by
  obtain ⟨F,hd,hcov⟩ := hc
  refine ⟨fun i => (L (F i).1 + c, (F i).2.map L), fun i => ?_, ?_⟩
  · exact (Submodule.finrank_map_le L (F i).2).trans (hd i)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h y hy
    obtain ⟨i,hi⟩ := hcov x hx
    exact ⟨i, _, hi, by simp only [map_sub, add_sub_add_right_eq_sub]⟩

variable [Fintype κ] (e : Option κ ≃ ι)

/-- `none` indexes the deleted coordinate. -/
def deleteParity : Vec ι →ₗ[ZMod 2] Vec κ :=
  LinearMap.pi fun j => LinearMap.proj (e (some j))

def completeLinear : Vec κ →ₗ[ZMod 2] Vec ι :=
  LinearMap.pi fun i => match e.symm i with
    | none => -∑ j : κ, (LinearMap.proj j : Vec κ →ₗ[ZMod 2] ZMod 2)
    | some j => LinearMap.proj j

/-- Fill the missing bit so that the sum of the coordinates is `B` mod two. -/
def completeParity (B : ℕ) (v : Vec κ) : Vec ι :=
  completeLinear e v + fun i => if (e.symm i).isNone then (B : ZMod 2) else 0

variable [Fintype ι] [DecidableEq ι] [Fintype I]

theorem completeParity_oddVec (x : I → ι) :
    completeParity e (Fintype.card I) (deleteParity e (oddVec x)) = oddVec x := by
  have h : (Fintype.card I : ZMod 2) = ∑ i, oddVec x i := by
    simpa [dotProduct] using sum_lookup_eq x (fun _ => 1)
  rw [← Equiv.sum_comp e, Fintype.sum_option] at h
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | none =>
    simp only [completeParity, completeLinear, deleteParity, Pi.add_apply, LinearMap.pi_apply,
      e.symm_apply_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      Option.isNone_none, ↓reduceIte, h]
    abel
  | some j => simp [completeParity, completeLinear, deleteParity]

omit [Fintype ι] in
private theorem delete_mem (x : I → ι) :
    deleteParity e (oddVec x) ∈ weightBall κ (Fintype.card I) := by
  let f (j : κ) := e (some j)
  have hf : Function.Injective f := fun _ _ h => Option.some.inj (e.injective h)
  let s := univ.filter fun j => oddVec x (f j) ≠ 0
  have hs : s.image f ⊆ univ.image x := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    by_contra h
    have he : (univ.filter fun k => x k = f j) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun hk => h (mem_image.mpr ⟨k,mem_univ _,hk⟩)
    exact (mem_filter.mp hj).2 (by simp [oddVec, he])
  change s.card ≤ Fintype.card I
  rw [← card_image_of_injective _ hf]
  exact (card_le_card hs).trans (card_image_le.trans card_univ.le)

/-- List the nonzero coordinates once and pad the tuple at the deleted label. -/
private theorem lift_mem (I : Type) [Fintype I] (v : Vec κ)
    (hv : v ∈ weightBall κ (Fintype.card I)) :
    ∃ x : I → ι, deleteParity e (oddVec x) = v := by
  classical
  let s := univ.filter fun j => v j ≠ 0
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s) (β := I)
    (by rw [Fintype.card_coe]; exact hv)
  let x := Function.extend f (fun j => e (some j.val)) (fun _ => e none)
  refine ⟨x, ?_⟩
  funext j
  let g : Vec ι := Pi.single (e (some j)) 1
  have h : ∑ z : ↥s, g (e (some z.val)) = ∑ i, g (x i) := by
    apply Fintype.sum_of_injective f f.injective
    · intro i hi
      change ¬∃ z, f z = i at hi
      simp [x, hi, g]
    · intro z
      rw [show x (f z) = e (some z.val) from f.injective.extend_apply _ _ _]
  rw [sum_lookup_eq x g] at h
  change oddVec x (e (some j)) = v j
  have he : oddVec x ⬝ᵥ g = oddVec x (e (some j)) := by simp [g, dotProduct, Pi.single_apply]
  rw [← he, ← h]
  change ∑ z ∈ s.attach, g (e (some z.val)) = v j
  rw [Finset.sum_attach s (fun k => g (e (some k)))]
  rcases FirstBit.zmod2_cases (v j) with hj | hj <;>
    simp [g, Pi.single_apply, s, hj]

include e
/-- Projection and affine parity completion preserve the number of flats
and the upper bound on their dimensions, even for an empty tuple. -/
theorem covered_oddVec_iff_ball (I : Type) [Fintype I] (q n : ℕ) :
    Covered (Set.range (oddVec : (I → ι) → Vec ι)) q n ↔
      Covered (weightBall κ (Fintype.card I)) q n := by
  constructor
  · apply transfer (deleteParity e) 0
    intro v hv
    obtain ⟨x,hx⟩ := lift_mem e I v hv
    exact ⟨_, ⟨x,rfl⟩, (add_zero _).trans hx⟩
  · apply transfer (completeLinear e)
      (fun i => if (e.symm i).isNone then (Fintype.card I : ZMod 2) else 0)
    rintro _ ⟨x,rfl⟩
    exact ⟨_, delete_mem e x, completeParity_oddVec e x⟩

theorem affineCover_oddVec_eq_ball (I : Type) [Fintype I] (q : ℕ) :
    affineCover (Set.range (oddVec : (I → ι) → Vec ι)) q =
      affineCover (weightBall κ (Fintype.card I)) q := by
  unfold affineCover
  congr 1
  ext n
  exact covered_oddVec_iff_ball e I q n

end
end SelectiveLookup.Feedback

namespace SelectiveLookup.ReadPrice
open Feedback

/-- Theorem 10's ball reduction, including `b = 0` and `B = 0`. -/
theorem theorem10_ball (b B q : ℕ) :
    affineCover (Set.range (oddVec : Tuple b B → Vec (Word b))) q =
      affineCover (weightBall (Fin (2 ^ b - 1)) B) q := by
  let e : Option (Fin (2 ^ b - 1)) ≃ Word b := Fintype.equivOfCardEq (by
    rw [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel (Nat.one_le_pow b 2 (by decide))]
    simp [Word])
  simpa only [Fintype.card_fin] using affineCover_oddVec_eq_ball e (Fin B) q

end SelectiveLookup.ReadPrice

#print axioms SelectiveLookup.Feedback.covered_oddVec_iff_ball
#print axioms SelectiveLookup.Feedback.affineCover_oddVec_eq_ball
#print axioms SelectiveLookup.ReadPrice.theorem10_ball
