module

public import JointChart
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t q : ℕ} {V K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {idx : Fin m → V → ℕ} {G : System (univ : Finset (Fin m)) V K t} {e : (Fin m → V) ≃ J}

/-- On a cube of pivots, the restricted multipliers must supply enough
coefficients to interpolate every table on the cube. -/
private theorem pivot_cube_bound {H : ℕ} (hH : 0 < H)
    (fixed : ∀ j, (G.D j).card + 2 ≤ m) (letter : Fin m → Fin H → V)
    (inj : Function.Injective (fun y : Fin m → Fin H => fun a => letter a (y a)))
    (full : ∀ y : Fin m → Fin H, (fun a => letter a (y a)) ∈ pivots G e) :
    H ^ m ≤ t * H ^ (m - 2) := by
  let emb := fun y : Fin m → Fin H => fun a => letter a (y a)
  let L : ((Σ j : Fin t, (↥(G.D j) → Fin H)) → K) →ₗ[K] ((Fin m → Fin H) → K) :=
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
    let c := fun p : Σ j : Fin t, (↥(G.D j) → Fin H) =>
      u p.1 (fun a => letter a (if h : a ∈ G.D p.1 then p.2 ⟨a, h⟩ else ⟨0, hH⟩))
    refine ⟨c, ?_⟩
    funext y
    have hit := congrFun hg ⟨e (emb y), full y⟩
    change g.val (e.symm (e (emb y))) = f (e.symm (e (emb y))) at hit
    rw [Equiv.symm_apply_apply] at hit
    refine Eq.trans ?_ (hit.trans (inj.extend_apply v (fun _ => 0) y))
    rw [repr, Finset.sum_apply (M := fun _ => K) (emb y) univ (fun j => G.g j * u j)]
    change (∑ j, G.g j (emb y) * c ⟨j, fun a => y a.val⟩) =
      ∑ j, G.g j (emb y) * u j (emb y)
    apply sum_congr rfl
    intro j _
    apply congrArg (G.g j (emb y) * ·)
    dsimp only [c]
    apply hu j
    intro a ha
    simp only [dite_eq_left ha, emb]
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  simp only [Module.finrank_pi, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at dim
  calc
    H ^ m ≤ ∑ j, H ^ (G.D j).card := dim
    _ ≤ ∑ _ : Fin t, H ^ (m - 2) :=
      sum_le_sum fun j _ => Nat.pow_le_pow_right hH (Nat.le_sub_of_add_le (fixed j))
    _ = t * H ^ (m - 2) := by simp

/-- Every pivot has a coordinate at or below the square-root threshold. -/
theorem root_axis (hm : 2 ≤ m)
    (gap : ∀ a v i, 0 < i → i ≤ idx a v → ∃ w, idx a w = i)
    (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ m)
    (down : Down idx (pivots G e)) {x : Fin m → V} (hx : x ∈ pivots G e) :
    ∃ a, idx a (x a) ≤ Nat.sqrt q := by
  by_contra! high
  let H := Nat.sqrt q + 1
  have hH : 0 < H := Nat.succ_pos _
  have letters (a : Fin m) (i : Fin H) : ∃ w, idx a w = i.val + 1 :=
    gap a (x a) _ (Nat.succ_pos _) ((Nat.succ_le_of_lt i.isLt).trans (high a))
  choose letter hletter using letters
  have bound : H ^ m ≤ t * H ^ (m - 2) := by
    refine pivot_cube_bound (e := e) hH fixed letter ?_ ?_
    · intro y z eq
      funext a
      have h := congrArg (idx a) (congrFun eq a)
      change idx a (letter a (y a)) = idx a (letter a (z a)) at h
      rw [hletter, hletter] at h
      exact Fin.ext (Nat.succ.inj h)
    · intro y
      apply down x hx
      intro a
      rw [hletter]
      exact (Nat.succ_le_of_lt (y a).isLt).trans (high a)
  apply bound.not_gt
  calc
    t * H ^ (m - 2) < H ^ 2 * H ^ (m - 2) :=
      Nat.mul_lt_mul_of_pos_right (size.trans_lt (Nat.lt_succ_sqrt' q)) (pow_pos hH _)
    _ = H ^ m := by rw [← pow_add, Nat.add_sub_of_le hm]

#check root_axis
#print axioms root_axis
end SliceCore.Block.Joint
