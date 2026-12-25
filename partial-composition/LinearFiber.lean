module
public import LinearCircuit

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {T A S : Type} [Fintype A]
    (e : A ≃ Bool × Fin (Fintype.card A / 2))
    (read : (T → Bool) → S) (decode : (T → A) → S)
    (hb : ∀ x, decode x = read (fun i => (e (x i)).1))

/-- A decoded word is a valid binary pattern with one independent digit per letter. -/
def binaryFiberEquiv (s : S) :
    ({b : T → Bool // read b = s} × (T → Fin (Fintype.card A / 2))) ≃
      {x : T → A // decode x = s} where
  toFun p := ⟨fun i => e.symm (p.1.1 i, p.2 i), by
    rw [hb]
    simpa only [Equiv.apply_symm_apply] using p.1.2⟩
  invFun x := (⟨fun i => (e (x.1 i)).1, (hb x.1).symm.trans x.2⟩, fun i => (e (x.1 i)).2)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact congrArg Prod.fst (e.apply_symm_apply (p.1.1 i, p.2 i))
    · funext i
      exact congrArg Prod.snd (e.apply_symm_apply (p.1.1 i, p.2 i))
  right_inv x := by
    apply Subtype.ext
    funext i
    exact e.symm_apply_apply (x.1 i)

@[simp] theorem binaryFiberEquiv_apply (s : S)
    (p : {b : T → Bool // read b = s} × (T → Fin (Fintype.card A / 2))) (i : T) :
    (binaryFiberEquiv e read decode hb s p).1 i = e.symm (p.1.1 i, p.2 i) := rfl

open scoped Classical in
include hb in
theorem uniform_binary_patterns [Fintype T] [Fintype S] [DecidableEq S]
    (pos : 0 < Fintype.card A / 2)
    (h : ∀ s, Fintype.card {x : T → A // decode x = s} * Fintype.card S =
      Fintype.card A ^ Fintype.card T) (s : S) :
    Fintype.card {b : T → Bool // read b = s} * Fintype.card S = 2 ^ Fintype.card T := by
  have fiber := Fintype.card_congr (binaryFiberEquiv e read decode hb s)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at fiber
  have alphabet := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at alphabet
  apply Nat.eq_of_mul_eq_mul_right (pow_pos pos (Fintype.card T))
  rw [Nat.mul_right_comm, fiber, h, ← mul_pow, ← alphabet]
#check binaryFiberEquiv
#check binaryFiberEquiv_apply
#check uniform_binary_patterns
#print axioms binaryFiberEquiv
#print axioms binaryFiberEquiv_apply
#print axioms uniform_binary_patterns
end PartialComposition.Secret.Linear
