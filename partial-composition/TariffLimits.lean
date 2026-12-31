module

public import TariffAnswer

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open Finset
variable {m N t n b : ℕ} {l : List ℕ} {p : Table N}

/-- The infinity tag needs no payload. -/
def FitsCost (b : ℕ) (v : Cost) := v = ⊤ ∨ v ≤ (b : Cost)

def Bounded {I : Type} (b : ℕ) (q : I → Cost) := ∀ u, FitsCost b (q u)

lemma FitsCost.monotone {v : Cost} {c : ℕ} (h : FitsCost b v) (e : b ≤ c) : FitsCost c v :=
  h.imp_right fun le => le.trans (WithTop.coe_le_coe.mpr e)

lemma FitsCost.plus {a c : Cost} {x y : ℕ} (h : FitsCost x a) (g : FitsCost y c) :
    FitsCost (x+y) (a+c) := by
  rcases h with rfl | h
  · exact Or.inl (by simp)
  rcases g with rfl | g
  · exact Or.inl (by simp)
  exact Or.inr ((add_le_add h g).trans_eq (WithTop.coe_add ..).symm)

lemma FitsCost.pick {a c : Cost} (h : FitsCost b a) (g : FitsCost b c) : FitsCost b (min a c) := by
  rcases min_choice a c with e | e
  · rwa [e]
  · rwa [e]

lemma initial_bound (N : ℕ) : Bounded 1 (start N) := by
  intro u
  unfold start
  split
  · exact Or.inr (WithTop.coe_le_coe.mpr (Nat.zero_le _))
  · exact Or.inr le_rfl

lemma scatter_bound (h : Bounded b p) : Bounded b (scatter N t l p) := by
  unfold scatter
  induction scan (labels N) with
  | nil => exact fun _ => Or.inl rfl
  | cons u xs ih =>
    intro s
    rw [List.foldr_cons,offer]
    split
    · by_cases e : s = field N t l u
      · subst s; rw [Function.update_self]; exact (h u).pick (ih _)
      · rw [Function.update_of_ne e]; exact ih _
    exact ih _

lemma min_bound {q : Bits m → Cost} (h : Bounded b q) : FitsCost b (minimum q) := by
  unfold minimum
  induction scan m with
  | nil => exact Or.inl rfl
  | cons u xs ih => exact (h u).pick ih

lemma row_bound {C : Bits m → Cost} (h : Bounded b C) (n : ℕ) : Bounded (n*b) (row C n) := by
  induction n with
  | zero =>
    intro s
    rw [row,origin,Nat.zero_mul]
    split
    · exact Or.inr le_rfl
    · exact Or.inl rfl
  | succ n ih =>
    intro s
    rw [row,convolve,Nat.succ_mul,add_comm]
    exact min_bound fun u => (h u).plus (ih _)

lemma candidate_bound {C : Bits m → Cost} (h : Bounded b C) (n : ℕ) (s u : Bits m) :
    FitsCost ((n+1)*b) (C u + row C n (shift s u)) := by
  rw [Nat.succ_mul,add_comm]
  exact (h u).plus (row_bound h n _)

lemma bank_fit (u : Address N) : bank N u ≤ groups N := weights_fit _ _

lemma next_bound (h : Bounded b p) : Bounded (groups N*b) (advance N (bank N) t l p) := by
  intro u
  exact (row_bound (scatter_bound (t:=t) (l:=l) h) (bank N u) (blank _)).monotone
    (Nat.mul_le_mul_right _ (bank_fit u))

end PartialComposition.Secret.Linear.ParityPrice.Tariff
