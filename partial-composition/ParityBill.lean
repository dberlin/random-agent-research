module
public import ParityMerge

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ} {P : Price N}

abbrev Ticket (N : ℕ) := Mask (labels N) × ℕ

def base (N t : ℕ) (l : List ℕ) (P : Price N) : ℕ :=
  sInf {c | ∃ f, priced N t l P f c}

def bundle (N t : ℕ) (l : List ℕ) (P : Price N) (S : Finset (Group N))
    (F : Group N → Ticket N) : Prop :=
  (∀ i ∈ S, priced N t l P (F i).1 (F i).2) ∧
  ∀ s, ∏ i ∈ S, slot (N:=N) t l (F i).1 s = 1

def extra (N t : ℕ) (l : List ℕ) (P : Price N) (a : Ticket N) := a.2 - base N t l P

def oddBills (N t : ℕ) (l : List ℕ) (P : Price N) : Set ℕ :=
  {d | ∃ (S : Finset (Group N)) (F : Group N → Ticket N), S.card % 2 = 1 ∧
    bundle N t l P S F ∧ ∑ i ∈ S, extra N t l P (F i) = d}

def delta (N t : ℕ) (l : List ℕ) (P : Price N) := sInf (oddBills N t l P)

def bill (N t : ℕ) (l : List ℕ) (P : Price N) (r : ℕ) :=
  r * base N t l P + r % 2 * delta N t l P

theorem base_le {f : Mask (labels N)} {c : ℕ} (h : priced N t l P f c) : base N t l P ≤ c :=
  Nat.sInf_le (s := {d | ∃ g, priced N t l P g d}) ⟨f,h⟩

theorem total_minima (room : inputs N (t::l) < 2^labels N) (total : ∀ f, ∃ d, P f d) :
    (∃ f, priced N t l P f (base N t l P)) ∧ delta N t l P ∈ oddBills N t l P := by
  obtain ⟨f,hf,bit,slots⟩ := pure_signal room
  obtain ⟨d,pay⟩ := total f
  have h : priced N t l P f d := ⟨pay,hf,bit⟩
  refine ⟨Nat.sInf_mem (s := {c | ∃ g, priced N t l P g c}) ⟨d,f,h⟩, Nat.sInf_mem ?_⟩
  exact ⟨_,{first N},fun _ => (f,d),by simp,⟨fun _ _ => h,fun s => by simpa using slots s⟩,rfl⟩

theorem bundle_cost {S : Finset (Group N)} {F : Group N → Ticket N}
    (b : bundle N t l P S F) :
    ∑ i ∈ S, (F i).2 = S.card * base N t l P + ∑ i ∈ S, extra N t l P (F i) := by
  calc
    _ = ∑ i ∈ S, (base N t l P + extra N t l P (F i)) :=
      sum_congr rfl fun i hi => (Nat.add_sub_of_le (base_le (b.1 i hi))).symm
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]

theorem bill_le {S : Finset (Group N)} {F : Group N → Ticket N}
    (b : bundle N t l P S F) : bill N t l P S.card ≤ ∑ i ∈ S, (F i).2 := by
  rw [bundle_cost b, bill]
  apply Nat.add_le_add_left
  by_cases odd : S.card % 2 = 1
  · rw [odd,one_mul]
    exact Nat.sInf_le (s := oddBills N t l P) ⟨S,F,odd,b,rfl⟩
  · rw [show S.card % 2 = 0 by omega,zero_mul]; exact Nat.zero_le _

theorem Mask.sign {m : ℕ} (f : Mask m) (x : ℕ) (h : f.val x ≠ -1) : f.val x = 1 :=
  (sq_eq_one_iff.mp ((pow_two _).trans (f.sq x))).resolve_right h

#check total_minima
#print axioms total_minima
#check bill_le
#print axioms bill_le
end
end PartialComposition.Secret.Linear.ParityPrice
