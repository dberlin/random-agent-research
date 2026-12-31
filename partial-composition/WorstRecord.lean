module

public import WorstLocal

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open LocalRead Signal ParityPrice
variable {N : ℕ} {X : Board N}

lemma enough (N : ℕ) : labels N ≤ groups N :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans (Nat.le_pow_clog (by decide) _)

abbrev Rank (N : ℕ) := Fin (2^(groups N-labels N))

def directory (h : Separated X) (x : ℕ) :=
  selectPattern (read X) (Fin.ofNat (2^labels N) x) (read_count h _) (enough N)

/-- The complete ordered occurrence vector with the actual physical fields,
    using numerical rank within each new syndrome fiber. -/
def key (h : Separated X) : (l : List ℕ) → Choices N l → Place N l → ℕ
  | [], c, _ => Bool.toNat c
  | t::l, c, p =>
    let a := c.2 p.1
    let z := directory h (key h l c.1 p.1) a.2.1
    finish t l p.2 a.1.val (a.2.2 p.2).val (z.val p.2)

lemma key_bound (h : Separated X) (l : List ℕ) (c : Choices N l) (p : Place N l) :
    key h l c p < inputs N l := by
  cases l with
  | nil => exact Bool.toNat_lt _
  | cons t l =>
    rw [key]
    exact finish_lt' _ _ _ _ _ _
where
  finish_lt' (t : ℕ) (l : List ℕ) (j : Group N) (s a : ℕ) (b : Bool) :
      finish t l j s a b < inputs N (t::l) := by
    unfold finish
    exact Fin.isLt _

lemma rank_pair (h : Separated X) {x y : ℕ} (hx : x < 2^labels N) (hy : y < 2^labels N)
    (z : Group N → Bool) (hz : raw X z = encode N (x ^^^ y)) :
    ∃ u v : Rank N, ∀ j, ((directory h x u).val j ^^ (directory h y v).val j) = z j := by
  let a := (directory h x 0).val
  have ha : (read X a).val = x :=
    (congrArg Fin.val (directory h x 0).property).trans (Nat.mod_eq_of_lt hx)
  have hz' : (read X z).val = x ^^^ y :=
    encode_inj (read X z).isLt (Nat.xor_lt_two_pow hx hy) ((read_encode X z).trans hz)
  let b (j) := a j ^^ z j
  have hb : read X b = Fin.ofNat (2^labels N) y := by
    apply Fin.ext
    rw [show (read X b).val = _ from read_add X a z,ha,hz',← Nat.xor_assoc,Nat.xor_self,
      Nat.zero_xor,Fin.val_ofNat,Nat.mod_eq_of_lt hy]
  obtain ⟨v,hv⟩ := (directory h y).surjective ⟨b,hb⟩
  refine ⟨0,v,fun j => ?_⟩
  rw [hv]
  change (a j ^^ (a j ^^ z j)) = z j
  rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

lemma pack_pair (t : ℕ) (l : List ℕ) (j : Group N) (a : ℕ) (b c e : Bool) :
    finish t l j 0 0 b ^^^ finish t l j e.toNat a c = diff N (t::l) (b ^^ c) e a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor,diff,node,point,finish_bit]
  split_ifs <;> simp [first]

end PartialComposition.Secret.Linear.Worst
