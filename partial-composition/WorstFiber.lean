module

public import WorstPin

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset
open scoped Classical
variable {m k : ℕ} {X : Table m k}

lemma raw_all (h : Separated X) {J : Finset (Fin k)} {i : Fin m}
    (hi : line X {i} ⊆ J) : raw X (fun j => decide (j ∈ J)) i = true := by
  have t := row_test i J hi
  have o := Nat.odd_iff.mpr (h.odd i)
  rw [o.neg_one_pow] at t
  cases e : raw X (fun j => decide (j ∈ J)) i
  · rw [e] at t; norm_num [sgn] at t
  rfl

/-- If the required row is blocked, a common flip on all the blocked
    positions gives that row a one. No second row can be blocked. -/
lemma common (h : Separated X) {J : Finset (Fin k)} (small : 100*J.card < 42*k)
    (y : Col m) {i : Fin m} (hi : line X {i} ⊆ J) (yi : y i = true) :
    ∃ z, raw X z = y ∧ ∀ j ∈ J, z j = true := by
  let w := fun j => decide (j ∈ J)
  obtain ⟨z,hz,zero⟩ := pinned h small (fun a => y a ^^ raw X w a) (by
    intro a ha
    rw [only_one h J small ha hi,yi,show raw X w i = true from raw_all h hi,Bool.xor_self])
  refine ⟨fun j => z j ^^ w j,?_,fun j hj => by simp [zero j hj,w,hj]⟩
  funext a
  rw [raw_add,hz,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

lemma onto (h : Separated X) (hk : 0 < k) (y : Col m) : ∃ z, raw X z = y := by
  obtain ⟨z,e,_⟩ := pinned h (J:=∅) (by simp [hk]) y (by
    intro i hi
    have c := card_le_card hi
    have := h.lower i
    rw [card_empty] at c
    omega)
  exact ⟨z,e⟩

lemma fiber_count (h : Separated X) (hk : 0 < k) (y : Col m) :
    Fintype.card {z // raw X z = y} * 2^m = 2^k := by
  choose w hw using onto h hk
  let tr (a : Col m) (z : Cube (Fin k)) := fun j => z j ^^ w a j ^^ w y j
  have shift (a) (z : Cube (Fin k)) : raw X (tr a z) = fun i => raw X z i ^^ a i ^^ y i := by
    funext i
    simp only [tr,raw_add,hw]
  have inv (a z) : tr a (tr a z) = z := by
    funext j
    exact (by decide : ∀ b c d : Bool, (b ^^ c ^^ d ^^ c ^^ d) = b) (z j) (w a j) (w y j)
  let e : Cube (Fin k) ≃ {z // raw X z = y} × Col m := {
    toFun z := (⟨tr (raw X z) z,by rw [shift]; simp⟩,raw X z)
    invFun p := tr p.2 p.1.val
    left_inv z := inv _ _
    right_inv := by
      rintro ⟨⟨z,hz⟩,a⟩
      have p : raw X (tr a z) = a := by
        funext i
        rw [shift,hz]
        exact (by decide : ∀ b c : Bool, (b ^^ c ^^ b) = c) _ _
      exact Prod.ext (Subtype.ext (by change tr (raw X (tr a z)) (tr a z) = z; rw [p,inv])) p }
  simpa only [Fintype.card_prod,Col,Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    using (Fintype.card_congr e).symm

end PartialComposition.Secret.Linear.Worst
