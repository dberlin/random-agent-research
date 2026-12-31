module
public import TapeValidation

@[expose] public section
namespace ThresholdCounting.TapeConsumer.Validation
open AnsweringTape Counted Finset

variable {n C v q p : ℕ} (V : Verifier n v q) (P : Printer n C v q) (c : Caps v p) (d : ℕ)

/-- The keys have an n-bit input and an auxiliary string of length ≤ Cn.
Pay separately for generating and writing the key (including a length
counter), including at malformed outputs with no payload. -/
def keyPrice (n C : ℕ) := (n+C*n+2)^2

def entry (i : Index n C) : Counted (AnsweringTape.Record v d) := do
  tick (keyPrice n C)
  let raw ← (⟨P.run i,P.time i⟩ : Counted (Option (AnsweringTape.Record v v)))
  let a ← validate c d raw
  pure (a.getD (AnsweringTape.Record.blank v d))

theorem entry_spec (i : Index n C) : (entry P c d i).val = AnsweringTape.slot P c d i ∧
    (entry P c d i).cost ≤ (loadOne P c d 80 i).cost + keyPrice n C := by
  obtain ⟨h,b⟩ := validate_spec c d (P.run i)
  constructor
  · simp only [entry,bind_val,pure_val,AnsweringTape.slot,h]
  simp only [entry,loadOne,bind_cost,tick_cost,pure_cost]
  omega

def bank : Counted (Index n C → AnsweringTape.Record v d) :=
  Families.cfillD (Q := fun _ => AnsweringTape.Record v d) (entry P c d)
    (fun _ => AnsweringTape.Record.blank v d) (indexOrder n C).items

abbrev keyBill (n C : ℕ) := Fintype.card (Index n C) * keyPrice n C

theorem bank_spec : (bank P c d).val = (load P c d 80).val ∧
    (bank P c d).cost ≤ (load P c d 80).cost + keyBill n C := by
  constructor
  · rw [bank,Families.cfillD_val,load_val]
    exact funext fun i => (entry_spec P c d i).1
  rw [bank,fill_cost,load,fill_cost]
  have h := sum_le_sum (s := univ) fun i _ => (entry_spec P c d i).2
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at h
  unfold keyBill
  omega

def execute : Counted (Output n v) := do
  let data ← bank P c d
  let raw ← solve p data
  let xs ← restore raw
  let results ← matrix V xs
  pure ⟨xs,results⟩

/-- The solver, order of stored answers, and verification calls are unchanged.
Only loading has been refined. -/
theorem execute_spec : (execute V P c d).val = (run V P c d 80).val ∧
    (execute V P c d).cost ≤ (run V P c d 80).cost + keyBill n C := by
  obtain ⟨h,b⟩ := bank_spec P c d
  constructor
  · simp only [execute,run,build,bind_val,h]
  simp only [execute,run,build,bind_cost,bind_val,h]
  omega

private theorem key_bound {n : ℕ} (C : ℕ) (hn : 2 ≤ n) :
    keyBill n C ≤ 2 ^ (((1+2*C)+(C+2)*2)*n) := by
  have h : n+C*n+2 ≤ 2^((C+2)*n) := by
    apply le_trans _ (le_two_pow_self _)
    rw [add_mul]
    omega
  rw [add_mul,show (C+2)*2*n = (C+2)*n*2 by ring,pow_add,pow_mul 2 ((C+2)*n) 2]
  exact Nat.mul_le_mul (index_bound n C) (Nat.pow_le_pow_left h _)

def exponent (C q R : ℕ) := coefficient C q R 80 + 3 + ((1+2*C)+(C+2)*2) + 1

theorem checked_tapes {R : ℕ} (large : 2 ≤ n) (poly : c.L ≤ n^q)
    (rate : 2^d * logs n (maxB P c d) p ≤ R*n) :
    let r := execute V P c d
    r.val.words = List.ofFn (tapes P c d) ∧
    (∀ x, HasScore P c d x V.run →
      ∃ y ∈ r.val.words, (r.val.rows x).first = some y ∧ V.run x y = true) ∧
    ((∀ x, HasScore P c d x V.run) →
      ∃ j : Fin (m P c d), 2 ^ n ≤ m P c d * (univ.filter fun x => r.val.flag x j.val = true).card) ∧
    r.cost ≤ 2 ^ (exponent C q R * n) := by
  obtain ⟨eq,h⟩ := execute_spec V P c d
  dsimp only
  rw [eq]
  refine ⟨run_words V P c d 80,found V P c d 80,fun s => (simultaneous V P c d 80 s).2,?_⟩
  refine h.trans ((add_budget (actual_max P c d V 80 large poly rate) (key_bound C large)).trans ?_)
  apply pow_le_pow_of
  unfold exponent
  conv_rhs => rw [add_mul,add_mul,one_mul]
  exact Nat.add_le_add_left (by omega) _

end ThresholdCounting.TapeConsumer.Validation
