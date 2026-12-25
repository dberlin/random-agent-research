module

public import SlackInteriorSplit
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Classical Finset Module Submodule

variable {m t q l : ℕ} {I V X Y Z K : Type} [Field K] {A : Finset I}
  [Fintype X] [Fintype Y]

/-- A rank bound is on the coefficient matrix itself, not an assumed
factorization. The expansion uses a basis of its column space. -/
def RankTest (C : Dual K (X → Y → K)) (l : ℕ) : Prop :=
  ∃ D : Matrix X Y K, D.rank ≤ l ∧ ∀ M, C M = ∑ x, ∑ y, D x y * M x y

private theorem expand_rank {C : Dual K (X → Y → K)} (test : RankTest C l) :
    ∃ r ≤ l, ∃ (a : Fin r → X → K) (b : Fin r → Y → K),
      ∀ M, C M = ∑ i, ∑ x, ∑ y, a i x * b i y * M x y := by
  obtain ⟨D,size,repr⟩ := test
  let S := span K (Set.range D.col)
  let d := finBasis K S
  let v (y : Y) : S := ⟨D.col y,subset_span ⟨y,rfl⟩⟩
  let a i := (d i).val
  let b i y := d.repr (v y) i
  rw [Matrix.rank_eq_finrank_span_cols] at size
  have entry (x : X) (y : Y) : D x y = ∑ i, a i x * b i y := by
    have h := congrArg (fun w : S => w.val x) (d.sum_repr (v y))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul] at h
    exact h.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  refine ⟨_,size,a,b,fun M => ?_⟩
  rw [repr, sum_comm (f := fun i x => ∑ y, a i x * b i y * M x y)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (f := fun i y => a i x * b i y * M x y)]
  simp only [entry, sum_mul]

namespace Layout
variable (B : Layout I V X Y Z m) (G : System A V K t)

/-- A single high system for the entire multiplier space. Index it by
(nonlocal generator, rank-one piece); local generators contribute no terms. -/
theorem contract_system {C : Dual K (X → Y → K)} (size : t ≤ q)
    (kill : C ∈ (B.localPair G).dualAnnihilator) (test : RankTest C l) :
    ∃ n ≤ l * q, ∃ H : System (univ : Finset (Fin m)) Z K n,
      (∀ k, ∃ a, a ∉ H.D k) ∧
      ∀ T ∈ G.space, (fun z => C (B.fibre T z)) ∈ H.space := by
  obtain ⟨r,small,a,b,rep⟩ := expand_rank test
  let loc (j : Fin t) := ∀ i, i ∈ B.free (G.D j)
  let R := {j : Fin t // ¬loc j}
  let N := R × Fin r
  let n := Fintype.card N
  let e := (Fintype.equivFin N).symm
  have bound : n ≤ l * q := by
    have h := Fintype.card_le_of_injective (fun j : R => j.val) Subtype.val_injective
    rw [Fintype.card_fin] at h
    unfold n N
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]
    exact Nat.mul_le_mul small (h.trans size)
  choose f hf act using fun p : N => B.contract_term (G.depends p.1.val) (a p.2) (b p.2)
  let H : System (univ : Finset (Fin m)) Z K n :=
    { D := fun k => B.free (G.D (e k).1.val)
      sub := fun _ => subset_univ _
      g := fun k => f (e k)
      depends := fun k z z' same => hf (e k) z z' fun a ha =>
        same a (by simpa only [mem_sdiff] using ha) }
  refine ⟨n,bound,H,fun k => not_forall.mp (e k).1.property,?_⟩
  intro T mem
  obtain ⟨u,hu,rfl⟩ := (G.mem _).mp mem
  choose v hv eval using fun p : N => act p (u p.1.val) (hu p.1.val)
  refine (H.mem _).mpr ⟨fun k => v (e k), fun k => hv (e k), ?_⟩
  funext z
  let w (j : Fin t) := C (B.fibre (G.g j * u j) z)
  have local_zero (j : {j // loc j}) : w j.val = 0 :=
    (mem_dualAnnihilator C).mp kill _ (subset_span ⟨j.val,j.property,u j,hu j,z,rfl⟩)
  have split : B.fibre (∑ j, G.g j * u j) z = ∑ j, B.fibre (G.g j * u j) z := by
    funext x y
    simp only [fibre, Finset.sum_apply]
  have s := Fintype.sum_subtype_add_sum_subtype loc w
  rw [sum_eq_zero (fun j _ => local_zero j), zero_add] at s
  rw [split, map_sum, ← s, Finset.sum_apply]
  change (∑ j : R, w j.val) = ∑ k : Fin n, f (e k) z * v (e k) z
  rw [Equiv.sum_comp e (fun p => f p z * v p z), Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  unfold w
  rw [rep]
  exact sum_congr rfl fun i _ => eval (j,i) z

#check contract_system
#print axioms contract_system
end Layout
end SliceCore.Block.SlackInterior
