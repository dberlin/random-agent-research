module

public import JointChart

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Classical Finset Joint

variable {m t b : ℕ} {V K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {idx : Fin m → V → ℕ} {G : System (univ : Finset (Fin m)) V K t} {e : (Fin m → V) ≃ J}

/-- One fixed high axis per generator suffices. A pivot above `b` in every
coordinate would allow arbitrary interpolation on a cube of side `b+1`, but
its free multiplier data have strictly smaller cardinality than the cube. -/
theorem pivot_boundary (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ b) (fixed : ∀ j, ∃ a, a ∉ G.D j)
    (down : Down idx (pivots G e)) {z : Fin m → V} (hz : z ∈ pivots G e) :
    ∃ a, idx a (z a) ≤ b := by
  by_contra! high
  let H := b + 1
  have pos : 0 < H := Nat.succ_pos _
  have letters (a : Fin m) (i : Fin H) : ∃ w, idx a w = i.val + 1 :=
    gap a (z a) _ (Nat.succ_pos _) ((Nat.succ_le_of_lt i.isLt).trans (high a))
  choose letter hletter using letters
  let emb (y : Fin m → Fin H) := fun a => letter a (y a)
  have inj : Function.Injective emb := by
    intro y y' h
    funext a
    have eq := congrArg (idx a) (congrFun h a)
    simp only [emb, hletter] at eq
    exact Fin.ext (Nat.succ.inj eq)
  have full (y) : emb y ∈ pivots G e := by
    refine down z hz _ fun a => ?_
    rw [show emb y a = _ from rfl, hletter]
    exact (Nat.succ_le_of_lt (y a).isLt).trans (high a)
  let C := Σ j : Fin t, (↥(G.D j) → Fin H)
  let L : (C → K) →ₗ[K] ((Fin m → Fin H) → K) :=
    { toFun := fun c y => ∑ j, G.g j (emb y) * c ⟨j, fun a => y a.val⟩
      map_add' := by
        intro c d
        funext y
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := by
        intro r c
        funext y
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm] }
  have onto : Function.Surjective L := by
    intro v
    let f := Function.extend emb v (fun _ => 0)
    obtain ⟨g, hg⟩ := pivotRestriction_surjective (reading e) G.space (fun j => f (e.symm j.val))
    obtain ⟨u, hu, repr⟩ := (G.mem _).mp g.property
    let c (p : C) := u p.1 (fun a => letter a (if h : a ∈ G.D p.1 then p.2 ⟨a,h⟩ else ⟨0,pos⟩))
    refine ⟨c, ?_⟩
    funext y
    have hit := congrFun hg ⟨e (emb y), full y⟩
    change g.val (e.symm (e (emb y))) = f (e.symm (e (emb y))) at hit
    rw [Equiv.symm_apply_apply] at hit
    refine Eq.trans ?_ (hit.trans (inj.extend_apply v (fun _ => 0) y))
    rw [repr, Finset.sum_apply (M := fun _ => K) (emb y) univ (fun j => G.g j * u j)]
    change (∑ j, G.g j (emb y) * c ⟨j, fun a => y a.val⟩) = ∑ j, G.g j (emb y) * u j (emb y)
    refine sum_congr rfl fun j _ => congrArg (G.g j (emb y) * ·) ?_
    dsimp only [c]
    apply hu j
    intro a ha
    simp only [dite_eq_left ha, emb]
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [C, Module.finrank_pi, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at dim
  have cap (j : Fin t) : (G.D j).card + 1 ≤ m := by
    obtain ⟨a,ha⟩ := fixed j
    have h := card_le_univ (insert a (G.D j))
    rwa [card_insert_of_notMem ha, Fintype.card_fin] at h
  apply lt_irrefl (H ^ m * H)
  calc
    H ^ m * H ≤ (∑ j, H ^ (G.D j).card) * H := Nat.mul_le_mul_right H dim
    _ = ∑ j, H ^ ((G.D j).card + 1) := by simp only [sum_mul, pow_succ]
    _ ≤ ∑ _ : Fin t, H ^ m := sum_le_sum fun j _ => Nat.pow_le_pow_right pos (cap j)
    _ = H ^ m * t := by simp [Nat.mul_comm]
    _ < H ^ m * H := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le size) (pow_pos pos _)

/-- Vanishing on the retained boundary kills the entire high table, not only
its pivot entries. This also covers an empty system and zero high axes. -/
theorem boundary_zero (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ b) (fixed : ∀ j, ∃ a, a ∉ G.D j)
    (down : Down idx (pivots G e)) {T : Table (Fin m) V K} (mem : T ∈ G.space)
    (zero : ∀ z, (∃ a, idx a (z a) ≤ b) → T z = 0) : T = 0 := by
  have inj : Function.Injective (fun v => fun j => reading (K := K) e j v) := by
    intro v w h
    funext z
    obtain ⟨j,rfl⟩ := e.symm.surjective z
    exact congrFun h j
  suffices h : (⟨T,mem⟩ : G.space) = 0 from congrArg Subtype.val h
  apply (pivotRestriction_bijective _ inj G.space).1
  rw [map_zero]
  funext j
  apply zero
  apply pivot_boundary gap size fixed down
  change e (e.symm j.val) ∈ probePivots (reading e) G.space
  rw [Equiv.apply_symm_apply]
  exact j.property

#check pivot_boundary
#print axioms pivot_boundary
#check boundary_zero
#print axioms boundary_zero
end SliceCore.Block.SlackInterior
