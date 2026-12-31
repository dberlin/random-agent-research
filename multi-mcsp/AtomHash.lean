module

public import AtomEvaluate
public import Mathlib.Data.Finset.Prod
import all AtomEvaluate
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Finset Classical

lemma positive (v m : ℕ) : 0 < modulus v m := (modulus_spec v m).2.1.pos

def hash (v m : ℕ) (a : Fin (modulus v m)) (x : Fin v) : Fin (modulus v m) :=
  ⟨residue _ a.val x.val (Nat.clog 2 v),residue_lt (positive _ _) _ _ _⟩

private lemma separate {v p m : ℕ} (prime : p.Prime) (gt : floorPrime v m < p)
    (S : Finset (Fin v)) (small : S.card ≤ m) :
    ∃ a : Fin p, Set.InjOn (fun x : Fin v => residue p a.val x.val (Nat.clog 2 v)) (S : Set (Fin v)) := by
  let : Fact p.Prime := ⟨prime⟩
  let L := Nat.clog 2 v
  let f := fun x : Fin v => binPoly p L x.val
  let bad := fun r : Fin v × Fin v => (f r.1 - f r.2).roots.toFinset
  let pairs := (S ×ˢ S).filter (fun r => r.1 < r.2)
  have price (r : Fin v × Fin v) : (bad r).card ≤ L :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_binPoly_le _ _ _) (natDegree_binPoly_le _ _ _))))
  have bound : (pairs.biUnion bad).card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    calc
      _ ≤ ∑ _r ∈ pairs, L := card_biUnion_le.trans (sum_le_sum fun r _ => price r)
      _ = S.card.choose 2 * L := by
        rw [sum_const,nsmul_eq_mul]
        exact congrArg (· * L) (show pairs.card = S.card.choose 2 from card_product_filter_lt)
      _ ≤ m.choose 2 * L := Nat.mul_le_mul_right _ (Nat.choose_le_choose _ small)
      _ < p := lt_of_le_of_lt (le_max_right _ _) gt
  have smaller : (pairs.biUnion bad).card < (univ : Finset (ZMod p)).card := by
    rw [card_univ]; exact bound
  obtain ⟨a,_,avoid⟩ := exists_mem_notMem_of_card_lt_card smaller
  have size (x : Fin v) : x.val < 2^L := x.isLt.trans_le (Nat.le_pow_clog (by decide) _)
  have diff (x y : Fin v) (hx : x ∈ S) (hy : y ∈ S) (xy : x < y)
      (eq : residue p a.val x.val L = residue p a.val y.val L) : False := by
    have ne : f x - f y ≠ 0 := fun e => xy.ne
      (Fin.ext (binPoly_inj_on prime.two_le (size x) (size y) (sub_eq_zero.mp e)))
    apply avoid
    refine mem_biUnion.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,xy⟩,?_⟩
    change a ∈ (f x - f y).roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ne,Polynomial.IsRoot.def,Polynomial.eval_sub]
    have e := congrArg (fun i : ℕ => (i : ZMod p)) eq
    rw [cast_residue,cast_residue,ZMod.natCast_zmod_val] at e
    exact sub_eq_zero.mpr e
  refine ⟨⟨a.val,ZMod.val_lt a⟩,fun x hx y hy e => ?_⟩
  exact le_antisymm (le_of_not_gt fun h => diff y x hy hx h e.symm)
    (le_of_not_gt fun h => diff x y hx hy h e)

theorem injects {v m : ℕ} (S : Finset (Fin v)) (small : S.card ≤ m) :
    ∃ a, Set.InjOn (hash v m a) (S : Set (Fin v)) := by
  obtain ⟨a,h⟩ := separate (modulus_spec v m).2.1 (modulus_spec v m).1 S small
  exact ⟨a,fun _ hx _ hy e => h hx hy (congrArg Fin.val e)⟩

end Multi.UnorderedGap.Atoms
