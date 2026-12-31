module

public import CertifiedDecode
public import EmpiricalAnswer

@[expose] public section
namespace ThresholdCounting.Certified.Records
open Counted EmpiricalAnswer ProductPanel

/-- The subsequent query is supplied separately, as a table of answer
strings and acceptance bits. There is no query data in the list solver. -/
abbrev Query := List (List Bool × Bool)

def truth {K : Type} (ko : Order K) (po : Order (K → Bool)) (event : (K → Bool) → Bool) : Query :=
  po.items.map fun p => (ko.items.map p,event p)

/-- Scan prior records in order and compare two k-bit keys. The table
has fixed-width keys, so the scan charges both keys in full even on an
early mismatch. The empty-list branch is never used on a valid key. -/
def scan (k : ℕ) (key : List Bool) : Query → Counted Bool
  | [] => pure false
  | (xs,a) :: rest => do
    tick (4*k+8)
    if key = xs then pure a else scan k key rest

lemma scan_cost (k : ℕ) (key : List Bool) (q : Query) :
    (scan k key q).cost ≤ q.length * (4*k+8) := by
  induction q with
  | nil => simp [scan]
  | cons x q ih =>
    obtain ⟨xs,a⟩ := x
    rw [scan,bind_cost,tick_cost,List.length_cons,Nat.succ_mul q.length (4*k+8)]
    split
    · rw [pure_cost]; omega
    · omega

variable {K : Type} (ko : Order K) (po : Order (K → Bool)) (event : (K → Bool) → Bool)

lemma scan_truth (p : K → Bool) :
    (scan ko.items.length (ko.items.map p) (truth ko po event)).val = event p := by
  suffices ∀ ps : List (K → Bool), p ∈ ps → (scan ko.items.length (ko.items.map p)
      (ps.map fun t => (ko.items.map t,event t))).val = event p from this po.items (po.all p)
  intro ps hp
  induction ps with
  | nil => simp at hp
  | cons t ps ih =>
    rw [List.map_cons,scan,bind_val]
    split
    next eq =>
      have e : p = t := funext fun i => List.map_inj_left.mp eq i (ko.all i)
      rw [pure_val,e]
    next ne =>
      exact ih ((List.mem_cons.mp hp).resolve_left (fun e => ne (congrArg (List.map · ko.items) e)))

/-- The empirical answer is evaluated on the stored answer column. No
word or score is regenerated and the denominator counts repeated rows. -/
def ask (k : ℕ) (q : Query) (rs : List Row) : Counted ℚ :=
  fraction rs (fun r => scan k r.2 q)

lemma ask_cost (k : ℕ) (q : Query) (rs : List Row) :
    (ask k q rs).cost ≤ fractionB rs.length (q.length * (4*k+8)) :=
  fraction_cost rs _ fun r _ => scan_cost k r.2 q

variable {I : Type} {A : I → Type} [∀ i, DecidableEq (A i)]
    (letters : ∀ i, Roster (A i)) (io : Order I)

lemma ask_value {m : ℕ} (xs : Fin m → Word A) (test : Word A → K → Bool) :
    (ask ko.items.length (truth ko po event)
      (List.ofFn fun j => row letters io ko (xs j,test (xs j)))).val =
        eventFrequency xs (event ∘ test) := by
  rw [ask,fraction_val,List.length_ofFn,List.map_ofFn,List.sum_ofFn,Finset.sum_div,eventFrequency]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply,row,scan_truth]
  by_cases h : event (test (xs j)) = true <;> simp [h]

end ThresholdCounting.Certified.Records
