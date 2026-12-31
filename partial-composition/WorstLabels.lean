module

public import WorstFiber
public import ParityProduct

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open LocalRead Signal ParityPrice RecoveryBound
open scoped Classical
variable {N : ℕ}

/-- Complete the designated rows to a triangular basis by using the same
    offset throughout. At nonroot targets this is the first slot bit. -/
def liftBits (N : ℕ) (x : Col (labels N)) (i : Fin (labels N)) :=
  x i ^^ (if h : i.val + bits N + 1 < labels N then x ⟨_,h⟩ else false)

lemma lift_injective (N : ℕ) : Function.Injective (liftBits N) := by
  intro x y h
  have aux (t : ℕ) (i : Fin (labels N)) (hi : labels N ≤ i.val + t) : x i = y i := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      have e := congrFun h i
      unfold liftBits at e
      split at e
      · rename_i u
        have old := ih ⟨_,u⟩ (by dsimp; omega)
        rw [old] at e
        exact (by decide : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b) _ _ _ e
      simpa using e
  exact funext fun i => aux (labels N) i (Nat.le_add_left _ _)

def rowEquiv (N : ℕ) : Label N ≃ Col (labels N) :=
  (word _).trans (Equiv.ofBijective (liftBits N)
    ⟨lift_injective N,Finite.surjective_of_injective (lift_injective N)⟩)

def encode (N x : ℕ) := rowEquiv N (Fin.ofNat (2^labels N) x)

lemma encode_bit (x : ℕ) (hx : x < 2^labels N) (i : Fin (labels N)) :
    encode N x i = (x.testBit i.val ^^ x.testBit (i.val+bits N+1)) := by
  change liftBits N (word _ (Fin.ofNat _ x)) i = _
  unfold liftBits
  split
  · simp only [word_bit,Fin.val_ofNat,Nat.mod_eq_of_lt hx]
  · rename_i e
    have u := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_gt e)))
    simp only [word_bit,Fin.val_ofNat,Nat.mod_eq_of_lt hx,u]

lemma encode_add (x y : ℕ) (hx : x < 2^labels N) (hy : y < 2^labels N) :
    encode N (x ^^^ y) = fun i => encode N x i ^^ encode N y i := by
  funext i
  rw [encode_bit _ (Nat.xor_lt_two_pow hx hy),encode_bit _ hx,encode_bit _ hy,
    Nat.testBit_xor,Nat.testBit_xor]
  exact (by decide : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d))) _ _ _ _

lemma encode_inj {x y : ℕ} (hx : x < 2^labels N) (hy : y < 2^labels N)
    (h : encode N x = encode N y) : x = y := by
  have e := congrArg Fin.val ((rowEquiv N).injective h)
  rwa [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at e

abbrev Board (N : ℕ) := Table (labels N) (groups N)

def read (X : Board N) (z : Group N → Bool) := (rowEquiv N).symm (raw X z)

lemma read_encode (X : Board N) (z : Group N → Bool) : encode N (read X z).val = raw X z := by
  rw [encode,Fin.ofNat_val_eq_self,read,Equiv.apply_symm_apply]

lemma read_add (X : Board N) (a b : Group N → Bool) :
    (read X (fun j => a j ^^ b j)).val = (read X a).val ^^^ (read X b).val := by
  apply encode_inj (read X _).isLt (Nat.xor_lt_two_pow (read X a).isLt (read X b).isLt)
  rw [encode_add _ _ (read X a).isLt (read X b).isLt,read_encode,read_encode,read_encode]
  exact funext (raw_add X a b)

lemma read_count {X : Board N} (h : Separated X) (s : Label N) :
    Fintype.card {z // read X z = s} * 2^labels N = 2^groups N := by
  let e : {z // read X z = s} ≃ {z // raw X z = rowEquiv N s} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun _ => (rowEquiv N).symm_apply_eq
  rw [Fintype.card_congr e]
  exact fiber_count h (by unfold groups; positivity) _

end PartialComposition.Secret.Linear.Worst
