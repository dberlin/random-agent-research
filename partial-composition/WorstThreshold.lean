module

public import WorstProjection
public import WorstDistance

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset LocalRead Signal RecoveryBound
open scoped Classical
variable {N : ℕ} {X : Board N}

private lemma child (h : Separated X) (t : ℕ) (l : List ℕ) (a : Choices N (t::l))
    (p : Place N l) (j : Group N) :
    (key h (t::l) a (p,j)).testBit (target (t::l)) =
      (directory h (key h l a.1 p) (a.2 p).2.1).val j := by
  exact node_bit (t::l) (p,j) _ (a.2 p).1.val ((a.2 p).2.2 j).val

lemma full (large : 16 ≤ depth N) (h : Separated X) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∀ a b : Choices N l, (∀ p, key h l a p = key h l b p) → colorAt N l a = colorAt N l b := by
  induction l with
  | nil =>
    intro a b e
    have q := e ()
    change Bool at a b
    change a.toNat = b.toNat at q
    change a = b
    cases a <;> cases b <;> first | rfl | contradiction
  | cons t l ih =>
    intro a b e
    apply ih fit.tail.1 chain.tail a.1 b.1
    intro p
    let pat := fun c : Choices N (t::l) => directory h (key h l c.1 p) (c.2 p).2.1
    have eq : (pat a).val = (pat b).val := by
      funext j
      exact (child h t l a p j).symm.trans
        ((congrArg (fun n : ℕ => n.testBit (target (t::l))) (e (p,j))).trans (child h t l b p j))
    have back (c : Choices N (t::l)) : (read X (pat c).val).val = key h l c.1 p :=
      (congrArg Fin.val (pat c).property).trans (Nat.mod_eq_of_lt
        ((key_bound h l c.1 p).trans (label_room large fit.tail.1 chain.tail)))
    exact (back a).symm.trans ((congrArg (fun z => (read X z).val) eq).trans (back b))

lemma product_pos (large : 16 ≤ depth N) (h : Separated X) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) : 0 < product X l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons t l ih =>
    have a := (limits h (label_room large fit.tail.1 chain.tail)).1
    have g : 0 < groups N := by unfold groups; positivity
    rw [product]
    exact Nat.mul_pos (ih fit.tail.1 chain.tail) (by omega)

def prices (h : Separated X) : Set ℕ := {d | ∃ S : Finset (Position N), S.card = d ∧ Determines h S}

def threshold (h : Separated X) := sInf (prices h)

theorem attained (large : 16 ≤ depth N) (h : Separated X) : IsLeast (prices h) (threshold h) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  refine ⟨Nat.sInf_mem (s:=prices h) ⟨_,univ,rfl,?_⟩,fun _ hd => Nat.sInf_le hd⟩
  intro i j same
  apply full large h (plan N) total.le chain
  intro p
  obtain ⟨q,rfl⟩ := (position N (plan N)).surjective p
  exact same q (mem_univ _)

end PartialComposition.Secret.Linear.Worst
