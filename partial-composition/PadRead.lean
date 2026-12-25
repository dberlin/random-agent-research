module
public import RankParity

@[expose] public section
namespace PartialComposition.Secret.Linear.RecoveryBound
open Finset

theorem read_parity {N : ℕ} (v : Finset (Fin (labels N))) (a b : Group N → Bool)
    (agree : ∀ j : Group N, (∏ i ∈ v, sgn (greedyColumns (Equiv.refl (Fin (labels N)))
      (groups N) j i)) = -1 → a j = b j) :
    (∏ i ∈ v, sgn (signs (labels N) (reader N a) i)) =
      ∏ i ∈ v, sgn (signs (labels N) (reader N b) i) := by
  let H := greedyColumns (Equiv.refl (Fin (labels N))) (groups N)
  have expand (x : Group N → Bool) :
      (∏ i ∈ v, sgn (signs (labels N) (reader N x) i)) =
        ∏ j, ∏ i ∈ v, if x j then sgn (H j i) else 1 := by
    simp_rw [reader, readBits, Equiv.apply_symm_apply, parity_sign]
    exact prod_comm
  rw [expand, expand]
  refine prod_congr rfl fun j _ => ?_
  have sq : (∏ i ∈ v, sgn (H j i)) ^ 2 = 1 := by
    rw [← prod_pow]
    simp [sgn_sq]
  rcases sq_eq_one_iff.mp sq with pos | neg
  · cases a j <;> cases b j <;> simp [pos]
  · rw [agree j neg]

theorem read_one {N : ℕ} (i : Fin (labels N)) (v : Finset (Fin (labels N)))
    (a b : Group N → Bool) (out : i ∉ v)
    (agree : ∀ j : Group N, (∏ k ∈ insert i v, sgn (greedyColumns (Equiv.refl (Fin (labels N)))
      (groups N) j k)) = -1 → a j = b j)
    (pad : ∀ j ∈ v, (reader N a).val.testBit j.val = (reader N b).val.testBit j.val) :
    (reader N a).val.testBit i.val = (reader N b).val.testBit i.val := by
  have h := read_parity (insert i v) a b agree
  have bit (x : Group N → Bool) (j : Fin (labels N)) :
      signs (labels N) (reader N x) j = !( (reader N x).val.testBit j.val) := by
    rw [← word_bit]
    rfl
  rw [prod_insert out, prod_insert out] at h
  simp_rw [bit] at h
  let f (x : Group N → Bool) (j : Fin (labels N)) := sgn (!( (reader N x).val.testBit j.val))
  have eq : (∏ j ∈ v, f a j) = ∏ j ∈ v, f b j := by
    exact prod_congr rfl fun j hj => by simp only [f, pad j hj]
  change f a i * (∏ j ∈ v, f a j) = f b i * (∏ j ∈ v, f b j) at h
  rw [eq] at h
  have nz : (∏ j ∈ v, f b j) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    unfold f sgn
    split <;> norm_num
  have e := mul_right_cancel₀ nz h
  unfold f at e
  cases ha : (reader N a).val.testBit i.val <;> cases hb : (reader N b).val.testBit i.val <;>
    first | rfl | norm_num [ha, hb, sgn] at e

#check read_parity
#print axioms read_parity
#check read_one
#print axioms read_one
end PartialComposition.Secret.Linear.RecoveryBound
