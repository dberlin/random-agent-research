module
public import GuardCertifiedDifference

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProjectionGuard.Sparse2 ProductPanel
open scoped Classical
noncomputable section

variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] (L E : I → J → ℚ) (d : ℕ)

/-- A literal encoding of the given masks. Both components are bitvectors
    in the ambient rosters; the row keys need not be supplied in any
    particular order. Independence and the difference property are input
    promises, not tests on the execution path. -/
structure PinRows where
  rows : List (Finset I × Finset J)
  unique : (rows.map Prod.fst).Nodup
  keys : ∀ s : Finset I, s ∈ rows.map Prod.fst ↔ LinearIndependent ℝ (fun i : s => realRows L i)
  small : ∀ s p, (s,p) ∈ rows → p.card ≤ d*s.card
  off : ∀ s p, (s,p) ∈ rows → ∀ (j : I) (α : I → ℝ), j ∉ s →
    realRows L j = ∑ i ∈ s, α i • realRows L i →
      ∃ t : Finset J, t.card ≤ d ∧
        ∀ k ∉ p, k ∉ t → realRows E j k - ∑ i ∈ s, α i * realRows E i k = 0

/-- Compare the two row masks and copy the selected pin mask. The
    quadratic allowance even covers coordinate-by-coordinate membership
    tests on lists instead of direct bitvector access. -/
abbrev maskVisit (s v : ℕ) := 4*(s+v+1)^2

def joinMask (s : Finset I) : List (Finset I × Finset J) → Counted (Finset J)
  | [] => pure ∅
  | (key,pin) :: rows => do
    tick (maskVisit (Fintype.card I) (Fintype.card J))
    if s = key then pure pin else joinMask s rows

lemma join_cost (s : Finset I) (rows : List (Finset I × Finset J)) :
    (joinMask s rows).cost ≤ rows.length * maskVisit (Fintype.card I) (Fintype.card J) := by
  induction rows with
  | nil => simp [joinMask]
  | cons z rows ih =>
    rcases z with ⟨key,p⟩
    rw [joinMask,bind_cost,tick_cost,List.length_cons,Nat.succ_mul]
    split
    · rw [pure_cost]; omega
    · omega

lemma join_mem (s : Finset I) (rows : List (Finset I × Finset J)) (hs : s ∈ rows.map Prod.fst) :
    (s,(joinMask s rows).val) ∈ rows := by
  induction rows with
  | nil => simp at hs
  | cons z rows ih =>
    rcases z with ⟨k,p⟩
    simp only [List.map_cons,List.mem_cons] at hs
    rw [joinMask,bind_val]
    by_cases h : s = k
    · rw [ite_eq_left h,pure_val,h]; exact List.mem_cons_self
    · rw [ite_eq_right h]; exact List.mem_cons_of_mem _ (ih (hs.resolve_left h))

variable {L E d}

/-- Only the lookup result, not a separately indexed semantic map, is
    used to populate the pin field. -/
def PinRows.decode (R : PinRows L E d) : SparseDiff (realRows L) (realRows E) d where
  pin s := (joinMask s.val R.rows).val
  pin_card s := R.small _ _ (join_mem s.val _ ((R.keys _).mpr s.property))
  sparse s := R.off _ _ (join_mem s.val _ ((R.keys _).mpr s.property))

lemma PinRows.length (R : PinRows L E d) : R.rows.length ≤ termsA L := by
  have keys : (R.rows.map Prod.fst).toFinset = (cterms L).val := by
    ext s; rw [cterms_val,List.mem_toFinset,mem_filter,R.keys]
    simp
  have bound : (cterms L).val.card ≤ termsA L := by
    rw [← cterms_sum]
    simpa only [sum_const,smul_eq_mul,mul_one] using
      sum_le_sum (s:=(cterms L).val) (fun s _ => (show 1 ≤ (2:ℕ)^s.card from Nat.one_le_two_pow))
  rw [← keys,List.toFinset_card_of_nodup R.unique,List.length_map] at bound
  exact bound

/-- For a single estimate the signed key blocks perform A joins. At
    most A more occur when preparing one cache per independent subset. -/
def joinCharge (a s v n : ℕ) := 2*a*(n*maskVisit s v)

lemma roster_cost {A B : Type} [Fintype A] [Fintype B]
    (a : A → ℕ) (b : B → ℕ) (c : ℕ) (ha : ∀ i, a i ≤ c) (hb : ∀ i, b i ≤ c)
    (hc : Fintype.card B ≤ Fintype.card A) :
    (∑ i, a i) + (∑ i, b i) ≤ 2*Fintype.card A*c := by
  have x := sum_le_card_nsmul univ a c (fun i _ => ha i)
  have y := sum_le_card_nsmul univ b c (fun i _ => hb i)
  rw [card_univ,smul_eq_mul] at x y
  rw [two_mul,add_mul]
  exact Nat.add_le_add x (y.trans (Nat.mul_le_mul_right _ hc))

lemma independent_count (L : I → J → ℚ) :
    Fintype.card (IndependentSet (realRows L)) ≤ Fintype.card (Term (realRows L)) := by
  have count := sparseRoster_length L
  rw [sparseRoster_full,length_toList,card_univ] at count
  rw [card_terms]
  exact count

lemma PinRows.joins (R : PinRows L E d) :
    (∑ z : Term (realRows L), (joinMask z.1.val R.rows).cost) +
    (∑ t : IndependentSet (realRows L), (joinMask t.val R.rows).cost) ≤
      joinCharge (termsA L) (Fintype.card I) (Fintype.card J) R.rows.length := by
  rw [joinCharge,← card_terms]
  exact roster_cost
    (fun z : Term (realRows L) => (joinMask z.1.val R.rows).cost)
    (fun t : IndependentSet (realRows L) => (joinMask t.val R.rows).cost)
    (R.rows.length*maskVisit (Fintype.card I) (Fintype.card J))
    (fun z => join_cost z.1.val R.rows) (fun t => join_cost t.val R.rows) (independent_count L)

end
end ThresholdCounting.Gcost.CertifiedRows
