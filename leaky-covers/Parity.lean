module

public import Subtree
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Five independent linear tests of a path, and their two-party implementation.
Each round has one five-bit query batch and branches on a public comparison. -/
namespace LeakyCovers.Locate
open Finset
open scoped Classical
noncomputable section

abbrev Answer := Fin 5 → ZMod 2
abbrev Coins (I : Type*) := I × Bool → Answer
variable {I G : Type*}

def ask (S : Finset (I × Bool)) (v : Coins I) (x : Input I) : Answer :=
  ∑ j ∈ S, if x j.1 then v j else 0

def target (S : Finset (I × Bool)) (v : Coins I) : Answer :=
  ∑ j ∈ S, if j.2 then v j else 0

def xorInput (x y : Input I) : Input I := fun i => xor (x i) (y i)

private lemma twice (a : Answer) : a + a = 0 := by
  funext i
  exact (show ∀ z : ZMod 2, z + z = 0 by decide) (a i)

theorem ask_xor (S : Finset (I × Bool)) (v : Coins I) (x y : Input I) :
    ask S v (xorInput x y) = ask S v x + ask S v y := by
  unfold ask
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    cases hx : x j.1 <;> cases hy : y j.1 <;> simp [xorInput, hx, hy, twice]

lemma pass (S : Finset (I × Bool)) (v : Coins I) (x : Input I) (hx : agrees S x) :
    ask S v x = target S v :=
  sum_congr rfl fun j hj => by rw [hx j hj]

private lemma test_eq (S : Finset (I × Bool)) (v : Coins I) (x : Input I) :
    ask S v x = target S v ↔ (∑ j ∈ S, if x j.1 = j.2 then 0 else v j) = 0 := by
  have h : ask S v x + target S v = ∑ j ∈ S, if x j.1 = j.2 then 0 else v j := by
    unfold ask target
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      cases x j.1 <;> cases j.2 <;> simp [twice]
  rw [← h]
  exact ⟨fun e => by rw [e, twice], fun e => add_right_cancel (e.trans (twice _).symm)⟩

variable [Fintype I] [DecidableEq I]

/-- Translation of one disagreeing coefficient makes the five-bit syndrome uniform. -/
theorem false_pass (S : Finset (I × Bool)) (x : Input I) (hx : ¬ agrees S x) :
    (∑ v : Coins I, if ask S v x = target S v then (1:ℝ) else 0) * 32 =
      Fintype.card (Coins I) := by
  unfold agrees at hx
  push Not at hx
  obtain ⟨i, hi, hne⟩ := hx
  let F := fun v : Coins I => ∑ j ∈ S, if x j.1 = j.2 then 0 else v j
  let B := fun z : Answer => ∑ v : Coins I, if F v = z then (1:ℝ) else 0
  have uniform (z : Answer) : B 0 = B z := by
    let d : Coins I := fun j => if i = j then z else 0
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun v => ?_
    have shift : F (v + d) = F v + z := by
      have hd : F d = z := by
        unfold F
        rw [sum_eq_single i]
        · simp [hne, d]
        · exact fun j _ hj => by simp [d, Ne.symm hj]
        · exact fun hn => (hn hi).elim
      calc
        F (v+d) = F v + F d := by
          unfold F
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by split <;> simp
        _ = _ := by rw [hd]
    simp [shift]
  have count : Fintype.card Answer = 32 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rfl
  simp_rw [test_eq]
  change B 0 * 32 = _
  calc
    _ = ∑ _z : Answer, B 0 := by simp [count, mul_comm]
    _ = ∑ z : Answer, B z := by simp_rw [← uniform]
    _ = _ := by unfold B; rw [sum_comm]; simp

/-- A nonadaptive batch of five parity queries per round. -/
inductive Search (I G : Type*) : ℕ → Type _
  | done : G → Search I G 0
  | step {n} (S : Finset (I × Bool)) (v : Coins I) (yes no : Search I G n) : Search I G (n+1)

/-- Both five-bit messages depend only on the local word and the shared transcript.
A terminal label is public. -/
inductive Exchange (I G : Type*) : ℕ → Type _
  | done : G → Exchange I G 0
  | send {n} (left right : Input I → Answer) (next : Answer → Answer → Exchange I G n) :
      Exchange I G (n+1)

variable {n : ℕ}

def Search.run : {n : ℕ} → Search I G n → Input I → G
  | _, .done g, _ => g
  | _, .step S v yes no, x => if ask S v x = target S v then yes.run x else no.run x

def Exchange.run : {n : ℕ} → Exchange I G n → Input I → Input I → G
  | _, .done g, _, _ => g
  | _, .send l r next, x, y => (next (l x) (r y)).run x y

def Search.public : {n : ℕ} → Search I G n → Exchange I G n
  | _, .done g => .done g
  | _, .step S v yes no => .send (ask S v) (ask S v) fun a b =>
      if a + b = target S v then yes.public else no.public

omit [Fintype I] [DecidableEq I] in
theorem Search.public_run (s : Search I G n) (x y : Input I) :
    s.public.run x y = s.run (xorInput x y) := by
  induction s with
  | done => rfl
  | step S v yes no iy ino =>
    simp only [Search.public, Exchange.run, Search.run, ask_xor]
    split <;> assumption

end
end LeakyCovers.Locate
