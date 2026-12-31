module

public import LowerComposition
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section
namespace PartialComposition.Iterated
open Finset
open scoped Classical
variable {I : Type} {h : ℕ}

/-- A height of `h+1` uses exactly `|I|^(h+1)` leaves. At every node
    `composition` checks every child, including unqueried children. -/
def tree (f : Promise (Cube I)) : (h : ℕ) → Promise (Cube (Fin (h+1) → I))
  | 0 => fun x => f (fun i => x (fun _ => i))
  | h+1 => fun x =>
      if z : ∃ y : Cube I, ∀ i, tree f h (fun u => x (Fin.cons i u)) = some (y i) then
        f z.choose
      else none

lemma legal [Fintype I] {f : Promise (Cube I)} {x : Cube (Fin (h+2) → I)} {b : Bool} :
    tree f (h+1) x = some b ↔ ∃ y : Cube I, f y = some b ∧
      ∀ i, tree f h (fun u => x (Fin.cons i u)) = some (y i) := by
  rw [tree]
  dsimp only
  constructor
  · intro e
    split at e
    · rename_i z
      exact ⟨z.choose,e,z.choose_spec⟩
    · contradiction
  · rintro ⟨y,e,t⟩
    have z : ∃ a : Cube I, ∀ i, tree f h (fun u => x (Fin.cons i u)) = some (a i) := ⟨y,t⟩
    have eq : z.choose = y := funext fun i => Option.some.inj ((z.choose_spec i).symm.trans (t i))
    rw [dite_eq_left z,eq,e]

variable [Fintype I]

def loss : ℕ := 3*32768*3^12

private lemma root (f : Promise (Cube I)) : bdeg f ≤ bdeg (tree f 0) := by
  obtain ⟨p,d,u,l⟩ := optimal (ordinary _) (tree f 0)
  let copy (x : Cube I) (a : Fin 1 → I) := x (a 0)
  have hd := d.subst copy (y:=(ordinary I).coord) (a:=1) (fun a => Deg.var (a 0))
  rw [mul_one] at hd
  exact minimum ⟨hd,fun x => u _,fun x b e => l (copy x) b e⟩

private lemma pullback {K T : Type} [Fintype K] [Fintype T]
    (f : Promise (Cube I)) (g : Promise (Cube K)) (F : Promise (Cube T))
    (loc : T → Sigma (fun _ : I => K))
    (hit : ∀ x b, composition (J:=fun _ => K) f (fun _ => g) x = some b →
      F (fun t => x (loc t).1 (loc t).2) = some b) :
    bdeg f * bdeg g ≤ loss * bdeg F := by
  let J := fun _ : I => K
  refine (deg_lower (J:=J) f (fun _ => g) (m:=bdeg g) (fun _ => le_rfl)).trans
    (Nat.mul_le_mul_left loss ?_)
  obtain ⟨p,d,u,l⟩ := optimal (ordinary T) F
  let read (x : Blocks J) (t : T) := x (loc t).1 (loc t).2
  have hd := d.subst read (y:=(blocks J).coord) (a:=1)
    (fun t => Deg.var (x:=(blocks J).coord) (loc t))
  rw [mul_one] at hd
  exact minimum (p:=fun x => p (read x)) ⟨hd,fun x => u (read x),
    fun x b e => l (read x) b (hit x b e)⟩

private lemma step (f : Promise (Cube I)) (h : ℕ) :
    bdeg f * bdeg (tree f h) ≤ loss * bdeg (tree f (h+1)) := by
  refine pullback f (tree f h) (tree f (h+1)) (fun a => ⟨a 0,Fin.tail a⟩) ?_
  intro x b e
  rw [composition] at e
  split at e
  · rename_i z
    refine legal.mpr ⟨z.choose,e,fun i => ?_⟩
    have child : (fun u : Fin (h+1) → I =>
        x ((Fin.cons i u : Fin (h+2) → I) 0)
          (Fin.tail (Fin.cons i u : Fin (h+2) → I))) = x i := by
      funext u
      have ht : Fin.tail (Fin.cons i u : Fin (h+2) → I) = u := by rw [Fin.tail_cons]
      exact congrArg (x i) ht
    exact (congrArg (tree f h) child).trans (z.choose_spec i)
  · contradiction

/-- The multiplicative loss occurs only at the `h` joins. -/
theorem lower (f : Promise (Cube I)) (h : ℕ) :
    bdeg f ^ (h+1) ≤ loss^h * bdeg (tree f h) := by
  induction h with
  | zero => simpa only [zero_add,pow_zero,pow_one,one_mul] using root f
  | succ h ih =>
    rw [pow_succ (bdeg f),pow_succ loss]
    exact (Nat.mul_le_mul_right _ ih).trans (by
      rw [mul_assoc,mul_comm (bdeg (tree f h)),mul_assoc]
      exact Nat.mul_le_mul_left _ (step f h))

end PartialComposition.Iterated
