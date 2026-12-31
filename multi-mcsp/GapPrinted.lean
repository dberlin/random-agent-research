module

public import GapReader

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec Classical OrderReversal
variable {n : ℕ} {E : Finset (Finset (Fin n))} {V W : List Bool → List Bool}

/-- A NO gap applies to every accepted word at every offered budget,
    not merely to the threshold of the reduction. -/
theorem actual_gap (writer : Reduces W) (reader : ReadsWitness V) (hn : 2 ≤ n) (he : Graph E)
    (sparse : E.card ≤ 2*n) {k q : ℕ} (hk : n ≤ 2*k)
    (no : ∀ C, Cover E C → (q+1)*k < q*C.card)
    (j : ℕ) (L : Fin E.card ≃ ↥E) {c : List Bool}
    (ok : V (TM.pair (W (request E j L)) c) = [true]) :
    (1030*q+1)*(base E+k) < (1030*q)*(c.length / rows (CodeBit n)) :=
  transfer_gap hn he sparse k q hk no _ (actual writer reader hn he j L ok).2.2

/-- The floor of the relaxed total threshold, expressed as an increment
    above `base E`. The denominator concerns the whole joint cost. -/
def raised (E : Finset (Finset (Fin n))) (k q : ℕ) := k + (base E+k)/(1030*q)

lemma raised_floor (E : Finset (Finset (Fin n))) (k : ℕ) {q : ℕ} (hq : 0 < q) :
    base E + raised E k q = (1030*q+1)*(base E+k)/(1030*q) := by
  have p : 0 < 1030*q := by positivity
  rw [raised,← Nat.add_assoc,Nat.add_mul,one_mul,Nat.add_comm ((1030*q)*(base E+k)),
    Nat.add_mul_div_left _ _ p,Nat.add_comm ((base E+k)/(1030*q))]

theorem reject_raised (writer : Reduces W) (reader : ReadsWitness V) (hn : 2 ≤ n) (he : Graph E)
    (sparse : E.card ≤ 2*n) {k q : ℕ} (hk : n ≤ 2*k) (hq : 0 < q)
    (no : ∀ C, Cover E C → (q+1)*k < q*C.card) (L : Fin E.card ≃ ↥E) :
    ¬ YesTape (W (request E (raised E k q) L)) ∧
      ∀ c, V (TM.pair (W (request E (raised E k q) L)) c) ≠ [true] := by
  have reject (c) (ok : V (TM.pair (W (request E (raised E k q) L)) c) = [true]) : False := by
    have pay := (actual writer reader hn he (raised E k q) L ok).2.1
    rw [raised_floor E k hq] at pay
    have upper := (Nat.mul_le_mul_left (1030*q) pay).trans (Nat.mul_div_le _ _)
    exact (actual_gap writer reader hn he sparse hk no _ L ok).not_ge upper
  exact ⟨fun yes => (word_correct reader _).1.mp yes |>.elim reject,reject⟩

/-- Full binary-instance equivalence and the NO direction of the promise
    gap. The source is a simple graph with at least two vertices; the
    sparsity and threshold conditions are needed only for the NO bound. -/
def Correct (W V : List Bool → List Bool) : Prop :=
  ∀ {n : ℕ} (E : Finset (Finset (Fin n))), 2 ≤ n → Graph E → ∀ k (L : Fin E.card ≃ ↥E),
    let t := W (request E k L)
    Valid t ∧ (outputs E L).Nodup ∧ (∀ u ∈ outputs E L, Positive u) ∧
    (YesTape t ↔ ∃ C, Cover E C ∧ C.card ≤ k) ∧
    (YesTape t ↔ ∃ c, V (TM.pair t c) = [true]) ∧
    (∀ c, V (TM.pair t c) = [true] → c.length ≤ t.length^2) ∧
    ∀ q, 0 < q → E.card ≤ 2*n → n ≤ 2*k → (∀ C, Cover E C → (q+1)*k < q*C.card) →
      ¬ YesTape (W (request E (raised E k q) L)) ∧
        ∀ c, V (TM.pair (W (request E (raised E k q) L)) c) ≠ [true]

lemma correct (writer : Reduces W) (reader : ReadsWitness V) : Correct W V := by
  intro n E hn he k L t
  obtain ⟨ne,nd,pos,_⟩ := output_spec hn he L
  refine ⟨⟨_,_,_,coord n,outputs E L,base E+k,ne,writer E hn k L⟩,nd,pos,
    printed_yes writer reader hn he k L,(word_correct reader t).1,(word_correct reader t).2,?_⟩
  exact fun _ hq sparse hk no => reject_raised writer reader hn he sparse hk hq no L

end Multi.CoverScan.Gap
