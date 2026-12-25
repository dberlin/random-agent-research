module
public import RankOrder
public import RankParity
public import PathDecode

@[expose] public section
namespace PartialComposition.Secret.Linear
namespace OrderedFiber
open Finset
variable {N : ℕ}

/-- The numerical word selected by the original directory, without reordering. -/
def bucket (v : Valid N) (a i : ℕ) : ℕ :=
  let s := Fin.ofNat (2^labels N) a
  let r := Fin.ofNat (2^(groups N-labels N)) i
  ((word (groups N)).symm (selectPattern (reader N) s (v.count s) v.le r).val).val

theorem bucket_lt (v : Valid N) (a i : ℕ) : bucket v a i < 2^groups N := Fin.isLt _

private theorem increasing {k m : ℕ} (read : (Fin k → Bool) → Fin (2^m)) (s : Fin (2^m))
    (count : Fintype.card {b // read b = s} * 2^m = 2^k) (le : m ≤ k) :
    StrictMono fun i => ((word k).symm (selectPattern read s count le i).val).val := by
  let V := univ.filter (fun i => read (word k i) = s)
  have sz : V.card = 2^(k-m) := by
    let map : V ≃ {b // read b = s} := Equiv.subtypeEquiv (word k) (fun _ => by simp [V])
    rw [← Fintype.card_coe, Fintype.card_congr map]
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^m)
      (count.trans (Nat.pow_sub_mul_pow 2 le).symm)
  intro i j h
  change ((word k).symm (word k (V.orderIsoOfFin sz i).val)).val <
    ((word k).symm (word k (V.orderIsoOfFin sz j).val)).val
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (V.orderIsoOfFin sz).strictMono h

private theorem bucket_inc (v : Valid N) (a i j : ℕ) (h : i < j)
    (hj : j < 2^(groups N-labels N)) : bucket v a i < bucket v a j := by
  apply increasing (reader N) _ (v.count _) v.le
  simp only [Fin.lt_def, Fin.val_ofNat, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (h.trans hj), h]

private theorem bucket_read (v : Valid N) (a i : ℕ) :
    reader N (word (groups N) ⟨bucket v a i, bucket_lt v a i⟩) = Fin.ofNat _ a := by
  unfold bucket
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact (selectPattern (reader N) (Fin.ofNat _ a) (v.count _) v.le (Fin.ofNat _ i)).property

private theorem bucket_hit (v : Valid N) (a : ℕ) (x : Fin (2^groups N))
    (hx : reader N (word (groups N) x) = Fin.ofNat _ a) :
    ∃ r < 2^(groups N-labels N), bucket v a r = x.val := by
  obtain ⟨r,hr⟩ := (selectPattern (reader N) _ (v.count _) v.le).surjective ⟨_,hx⟩
  exact ⟨r.val,r.isLt,by simp only [bucket, Fin.ofNat_val_eq_self, hr, Equiv.symm_apply_apply]⟩

/-- Addition of both the label and the numerical rank is bitwise XOR. -/
theorem bucket_add (v : Valid N) (a b i j : ℕ)
    (hi : i < 2^(groups N-labels N)) (hj : j < 2^(groups N-labels N)) :
    bucket v (a ^^^ b) (i ^^^ j) = bucket v a i ^^^ bucket v b j := by
  refine ranked (bucket v) (fun c l _ => bucket_lt v c l) (bucket_inc v) ?_ a b i j hi hj
    (Nat.xor_lt_two_pow hi hj)
  intro c d x y _ _
  let u : Fin (2^groups N) := ⟨_,bucket_lt v c x⟩
  let w : Fin (2^groups N) := ⟨_,bucket_lt v d y⟩
  let z : Fin (2^groups N) := ⟨_,Nat.xor_lt_two_pow u.isLt w.isLt⟩
  apply bucket_hit v (c ^^^ d) z
  apply Fin.ext
  rw [word_add u w z rfl, reader_add, show reader N (word _ u) = _ from bucket_read v c x,
    show reader N (word _ w) = _ from bucket_read v d y, Fin.val_ofNat, Fin.val_ofNat,
    Fin.val_ofNat, Nat.xor_mod_two_pow]

#check bucket_add
#print axioms bucket_add
end OrderedFiber
end PartialComposition.Secret.Linear
