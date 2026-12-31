module
public import MixedCertifiedScore
public import MixedSketchInput

@[expose] public section
namespace ThresholdCounting.Mixed.MixedInput
open Finset ParityScope ProductPanel
open scoped Classical

variable {I K : Type} [DecidableEq I] {J : K → Type} {d : ℕ}
  (P : MixedInput I K J d) (ko : Order K) (D U : K → ℕ)

/-- Sum the original rational coefficients first. In particular this
expression mentions no enumeration of the family or of its distinct masks. -/
def rawCoefficient (i : K) (m : Finset I) : ℚ :=
  (((P.par i).filter fun t => t.1 = m).map Prod.snd).sum

theorem raw_merge (hd : P.ClearsAt D) (i : K) (m : Finset I) :
    (P.mergedAt D i m : ℚ) = D i * P.rawCoefficient i m := by
  rw [mergedAt, Int.cast_list_sum, rawCoefficient, ← List.sum_map_mul_left, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  exact scale_cast (hd.parity i t (List.mem_filter.mp ht).1)

/-- The manuscript's full bit count, including the two compulsory bits. -/
theorem full_width (i : K) (b : ℕ) :
    bitsAt U i + 2 ≤ b ↔ 2 ≤ b ∧ 2 * U i < 2^b := extraBits_minimal _ _

omit [DecidableEq I] in
private theorem period_eq (a : ℕ) : (2 : ℚ) * half a = 2^(a+2) := by
  rw [half,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

def OffGrid (q : ℕ) (m : Finset I) : Prop :=
  ∃ i, ¬ Grid q (2 * ((D i : ℚ) * P.rawCoefficient i m) / 2^(bitsAt U i + 2))

private theorem present {q : ℕ} {m : Finset I} (off : P.OffGrid D U q m) {y : I} (hy : y ∈ m) :
    m ∈ P.maskList ko := by
  obtain ⟨i,notGrid⟩ := off
  apply (P.mem_maskList_iff ko m).mpr
  refine ⟨ne_empty_of_mem hy,i,?_⟩
  by_contra! none
  have zero : P.rawCoefficient i m = 0 := by
    rw [rawCoefficient,List.filter_eq_nil_iff.mpr (fun t ht => by simpa using none t ht)]
    rfl
  exact notGrid ⟨0,by simp [zero]⟩

variable [Fintype K]

theorem nonexempt_iff (hd : P.ClearsAt D) (q : ℕ) (a : P.Mk ko) :
    a ∉ P.exemptAt ko D U q ↔ P.OffGrid D U q (P.mask ko a) := by
  simp only [exemptAt,mem_filter,mem_univ,true_and,not_forall,OffGrid]
  refine exists_congr fun i => not_congr ?_
  rw [coefAt,P.raw_merge D hd,period_eq]
  exact ⟨grid_of_den,fun ⟨z,hz⟩ => by rw [hz,Rat.den_intCast]⟩

variable [Fintype I]

/-- All subsets of the ground set are legitimate indices on the right.
Absent and fully cancelled masks cost nothing; the empty mask cannot
contribute an incidence. This is a spec, not an enumeration algorithm. -/
theorem count_distinct (hd : P.ClearsAt D) (q : ℕ) (y : I) :
    #{a | a ∉ P.exemptAt ko D U q ∧ y ∈ P.mask ko a} =
      #{m : Finset I | P.OffGrid D U q m ∧ y ∈ m} := by
  let hit (m : Finset I) := P.OffGrid D U q m ∧ y ∈ m
  calc
    _ = #{a : P.Mk ko | hit (P.mask ko a)} := by
      congr 1
      ext a
      simp only [hit,mem_filter,P.nonexempt_iff ko D U hd]
    _ = #{m ∈ (P.maskList ko).toFinset | hit m} := P.card_mk ko hit
    _ = _ := by
      congr 1
      ext m
      simp only [mem_filter,List.mem_toFinset,mem_univ,true_and,hit]
      exact and_iff_right_of_imp fun h => P.present ko D U h.1 h.2

theorem read_distinct (hd : P.ClearsAt D) (q R : ℕ) :
    P.ReadAt ko D U q R ↔ ∀ y : I, #{m : Finset I | P.OffGrid D U q m ∧ y ∈ m} ≤ R := by
  unfold ReadAt
  simp only [P.count_distinct ko D U hd]

end ThresholdCounting.Mixed.MixedInput
