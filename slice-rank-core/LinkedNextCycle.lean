module
public import LinkedNextData
public import Mathlib.Data.Nat.ModEq
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset

/-- Cycling the last index fastest gives a surjection, with no repetition
within a batch provided the alphabet has at least one batch of letters. -/
theorem cycle {B V : Type} [Fintype B] [Fintype V] [Nonempty V] {n : ℕ}
    (short : n ≤ Fintype.card V) (room : Fintype.card V ≤ Fintype.card B * n) :
    ∃ f : B → Fin n → V, (∀ b, Function.Injective (f b)) ∧ ∀ w, ∃ b r, f b r = w := by
  let L := Fintype.card V
  have pos : 0 < L := Fintype.card_pos
  let f (b : B) (r : Fin n) := (Fintype.equivFin V).symm
    ⟨((Fintype.equivFin B b).val * n + r.val) % L,Nat.mod_lt _ pos⟩
  refine ⟨f,?_,?_⟩
  · intro b r s h
    have eq : (Fintype.equivFin B b).val * n + r.val ≡
        (Fintype.equivFin B b).val * n + s.val [MOD L] :=
      congrArg Fin.val ((Fintype.equivFin V).symm.injective h)
    have he : r.val % L = s.val % L := Nat.ModEq.add_left_cancel' _ eq
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le r.isLt short),Nat.mod_eq_of_lt (lt_of_lt_of_le s.isLt short)] at he
    exact Fin.ext he
  · intro w
    let j := (Fintype.equivFin V) w
    obtain ⟨⟨b,r⟩,h⟩ := finProdFinEquiv.surjective (Fin.castLE room j)
    have eq : b.val * n + r.val = j.val := by
      simpa [finProdFinEquiv,add_comm,mul_comm] using congrArg Fin.val h
    refine ⟨(Fintype.equivFin B).symm b,r,?_⟩
    apply (Fintype.equivFin V).injective
    simp only [f,Equiv.apply_symm_apply]
    exact Fin.ext (show (b.val * n + r.val) % L = j.val by rw [eq,Nat.mod_eq_of_lt j.isLt])

/-- All three later alphabets fit independently into the doubly fresh slots. -/
theorem capacity {k t : ℕ} (hk : 2 ≤ k) (ht : t = k*k) :
    t ≤ 2*t*k+2*t+1 ∧ 2*t*k+2*t+1 ≤ 4*t^3 ∧
    t ≤ t^2+t*k+2 ∧ t^2+t*k+2 ≤ 4*t^3 ∧ t ≤ t^3+1 ∧ t^3+1 ≤ 4*t^3 := by
  have lo : 4 ≤ t := by rw [ht]; exact Nat.mul_le_mul hk hk
  have kt : k ≤ t := by rw [ht]; exact Nat.le_mul_of_pos_right _ (by omega)
  have x := Nat.mul_le_mul_left t kt
  have y : t*4 ≤ t*t := Nat.mul_le_mul_left _ lo
  have z : t*t ≤ t^3 := by rw [pow_succ,sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc 2 t k,sq]
  omega

#check cycle
#print axioms cycle
#check capacity
#print axioms capacity
end SliceCore.Block.Joint.TwoList.Linked.Next
