module

public import TariffFields
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.WithBot

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open Finset LocalRead
variable {N t d : ℕ} {l : List ℕ}

abbrev Cost := WithTop ℕ
abbrev Table (N : ℕ) := Address N → Cost
abbrev Row (N : ℕ) (l : List ℕ) := Key N l → Cost

def scan (m : ℕ) := (List.finRange (2^m)).map (word m)

lemma in_scan {m : ℕ} (u : Bits m) : u ∈ scan m :=
  List.mem_map.mpr ⟨(word m).symm u, List.mem_finRange _, Equiv.apply_symm_apply _ _⟩

lemma scan_length (m : ℕ) : (scan m).length = 2^m := by simp [scan]

def Represents (N : ℕ) (p : Table N) (P : Price N) :=
  ∀ u (d : ℕ), p u ≤ (d : Cost) ↔ ∃ c ≤ d, P (decode u) c

def offer (N t : ℕ) (l : List ℕ) (p : Table N) (u : Address N) (a : Row N l) : Row N l :=
  if admissible N t u then Function.update a (field N t l u) (min (p u) (a (field N t l u))) else a

/-- Fold over all binary addresses once, reading and overwriting one key
    at most. WithTop uses a separate infinity flag, never a large sentinel. -/
def scatter (N t : ℕ) (l : List ℕ) (p : Table N) : Row N l :=
  (scan (labels N)).foldr (offer N t l p) (fun _ => ⊤)

private lemma fold_le (p : Table N) (xs : List (Address N)) (s : Key N l) :
    xs.foldr (offer N t l p) (fun _ => ⊤) s ≤ (d : Cost) ↔
      ∃ u ∈ xs, admissible N t u = true ∧ field N t l u = s ∧ p u ≤ (d : Cost) := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    rw [List.foldr_cons,offer]
    by_cases h : admissible N t u = true
    · rw [ite_eq_left h]
      by_cases e : field N t l u = s
      · subst s
        rw [Function.update_self,min_le_iff,ih]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,h,true_and]
      · rw [Function.update_of_ne (Ne.symm e),ih]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,e,false_and,and_false,false_or]
    rw [ite_eq_right h,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,h,Bool.false_eq_true,false_and,false_or]

lemma scatter_le {p : Table N} {P : Price N} (rep : Represents N p P) (s : Key N l) :
    scatter N t l p s ≤ (d : Cost) ↔
      ∃ u c, c ≤ d ∧ priced N t l P (decode u) c ∧ field N t l u = s := by
  rw [scatter,fold_le]
  unfold Represents at rep
  simp only [in_scan,true_and,admissible_iff N t l,rep]
  constructor
  · rintro ⟨u,ok,eq,c,b,h⟩
    exact ⟨u,c,b,⟨h,ok⟩,eq⟩
  · rintro ⟨u,c,b,h,eq⟩
    exact ⟨u,h.2,eq,c,b,h.1⟩

lemma add_le {a b : Cost} : a+b ≤ (d : Cost) ↔
    ∃ x y : ℕ, x+y ≤ d ∧ a ≤ (x : Cost) ∧ b ≤ (y : Cost) := by
  constructor
  · cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe
    · simp
    · simp
    · simp
    · rename_i x y
      rw [← WithTop.coe_add]
      exact fun h => ⟨x,y,WithTop.coe_le_coe.mp h,le_rfl,le_rfl⟩
  · rintro ⟨x,y,le,h,k⟩
    exact ((add_le_add h k).trans_eq (WithTop.coe_add x y).symm).trans (WithTop.coe_le_coe.mpr le)

def minimum {m : ℕ} (q : Bits m → Cost) := (scan m).foldr (fun a v => min (q a) v) ⊤

lemma minimum_le {m : ℕ} {q : Bits m → Cost} :
    minimum q ≤ (d : Cost) ↔ ∃ a, q a ≤ (d : Cost) := by
  have aux (xs : List (Bits m)) : xs.foldr (fun a v => min (q a) v) ⊤ ≤ (d : Cost) ↔
      ∃ a ∈ xs, q a ≤ (d : Cost) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldr_cons,min_le_iff,ih]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
  simpa only [minimum,in_scan,true_and] using aux (scan m)

end PartialComposition.Secret.Linear.ParityPrice.Tariff
