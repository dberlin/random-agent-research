module

public import ParallelFormula
public import AffineRecord

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead.Parallel
open Finset
open scoped Classical
variable {N : ℕ}

abbrev Bit (N : ℕ) := Fin (Nat.log 2 N+1)
abbrev Tree (N : ℕ) := Formula (indexBits N (plan N)) (plan N).length
abbrev Bank (N : ℕ) := Position N → Bit N → Tree N

def FitsTree (N : ℕ) (F : Tree N) := count F ≤ N^2066 ∧
  (∀ a, ∀ C ∈ F a, C.card ≤ 2064*Nat.log 2 N) ∧ unique F

/-- The color contributes one leaf; the other outputs have no shared
    subcircuits. Input negations are charged as signed literal occurrences. -/
def total (Q : Bank N) := 1 + ∑ j, ∑ r, size (Q j r)

theorem predicate (large : 16 ≤ depth N) (j : Position N) (P : ℕ → Prop) :
    ∃ F : Tree N, FitsTree N F ∧ ∀ x,
      computes F x ↔ P (emitTerm N large (bitIndex N (plan N) x)).2.1[j.val] := by
  obtain ⟨F,c,s,u,e⟩ := expand (address_traces large j P) (indexBits N (plan N))
  refine ⟨F,⟨c.trans (circuit_charge large),s,u⟩,fun x => ?_⟩
  rw [e]
  change P (literal large j x).2 ↔ _
  rw [(local_access large j).2.2.2 x]

private lemma tree_size (large : 16 ≤ depth N) (F : Tree N) (ok : FitsTree N F) :
    size F ≤ (3 + 2064 * Nat.log 2 N) * N^2066 := by
  have hist : 2^(plan N).length ≤ N^2066 := by
    have a := Nat.le_mul_of_pos_right (2^(plan N).length) (Nat.succ_pos (plan N).length)
    exact (a.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))).trans (circuit_charge large)
  have estimate (a b c m : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hc : c ≤ b) :
      1 + a + c * (1+m) ≤ (3+m) * b := by
    have u := Nat.mul_le_mul_right (1+m) hc
    rw [Nat.add_mul,Nat.mul_comm m]
    rw [Nat.mul_add b,Nat.mul_one] at u
    omega
  exact (occurrences F ok.2.1).trans (estimate _ _ _ _ (Nat.two_pow_pos _) hist ok.1)

private lemma population (large : 16 ≤ depth N) : groups N ^ (plan N).length ≤ N := by
  obtain ⟨_,_,_,_,_,total,_⟩ := plan_spec large
  rw [groups,← pow_mul,Nat.mul_comm]
  exact power_bound large ((Nat.le_add_right _ _).trans total.le)

private lemma combine (x a b : ℕ) (eq : b = a+3) :
    x * (x * (2067*x * x^a)) = 2067*x^b := by
  rw [eq,pow_add,pow_succ x 2,pow_two]
  ac_rfl

lemma total_size (large : 16 ≤ depth N) (Q : Bank N) (ok : ∀ j r, FitsTree N (Q j r)) :
    total Q ≤ 1 + 2067*N^2069 := by
  have pos := base_size large
  have d : Nat.log 2 N + 1 ≤ N := Nat.log_lt_self 2 (by omega)
  have w : 3 + 2064 * Nat.log 2 N ≤ 2067*N := by omega
  refine Nat.add_le_add_left ?_ 1
  calc
    _ ≤ ∑ _j : Position N, ∑ _r : Bit N, (3 + 2064 * Nat.log 2 N) * N^2066 :=
      sum_le_sum fun j _ => sum_le_sum fun r _ => tree_size large _ (ok j r)
    _ = groups N ^ (plan N).length * ((Nat.log 2 N+1) * ((3 + 2064 * Nat.log 2 N) * N^2066)) := by
      simp only [sum_const,card_univ,Position,Bit,Fintype.card_fin,nsmul_eq_mul]
      simp
    _ ≤ N * (N * (2067*N * N^2066)) := Nat.mul_le_mul (population large)
      (Nat.mul_le_mul d (Nat.mul_le_mul_right _ w))
    _ = 2067*N^2069 := combine N 2066 2069 rfl

/-- Each address bit gets an independent copy, all chosen before the
    input. The polynomial bound counts the leaves as well as the gates. -/
theorem all_bits (large : 16 ≤ depth N) :
    ∃ Q : Bank N, total Q ≤ 1 + 2067*N^2069 ∧ (∀ j r, FitsTree N (Q j r)) ∧
      ∀ x, (emitTerm N large (bitIndex N (plan N) x)).1 = x (seed N) ∧
        ∀ j r, computes (Q j r) x ↔
          (emitTerm N large (bitIndex N (plan N) x)).2.1[j.val].testBit r.val = true := by
  choose Q ok spec using fun j (r : Bit N) => predicate large j (fun z => z.testBit r.val = true)
  exact ⟨Q,total_size large Q ok,ok,fun x => ⟨record_color large x,fun j r => spec j r x⟩⟩

end PartialComposition.Secret.Linear.LocalRead.Parallel
