module

public import PromiseSuffixOrder
public import PromiseTotalReset

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset ProductLaw ParityReset Weighted
open scoped Classical
variable {ι : Type} [Fintype ι] {M k : ℕ} {φ : Cube ι → ℝ} {f : Promise (Cube ι)}

/-- Stronger than a constant-correlation test: no label error or illegal
mass. Only such laws are directly tensored for the lower examples. -/
structure Aligned (f : Promise (Cube ι)) (φ : Cube ι → ℝ) : Prop where
  mass : ∑ z, |φ z| = 1
  legal : ∀ z, φ z ≠ 0 → ∃ b, f z = some b
  correct : ∀ z b, f z = some b → φ z * sgn b = |φ z|

lemma Aligned.test (h : Aligned f φ) : Test f φ := by
  refine ⟨h.mass,h.legal,?_⟩
  have eq : ∑ z, φ z*label f z = ∑ z, |φ z| := by
    apply sum_congr rfl
    intro z _
    by_cases e : φ z = 0
    · simp [e]
    obtain ⟨b,hb⟩ := h.legal _ e
    simpa only [label,hb,Option.elim_some] using h.correct z b hb
  rw [eq,h.mass]; norm_num

-- Aligned and Requires were defined on an abstract alphabet with classical
-- equality. Use that same decision procedure on the repeated alphabet, both
-- for enumerating cubes and for intersecting supports.
local instance (priority := high) repeatedEq (n : ℕ) (α : Type) : DecidableEq (Fin n × α) :=
  fun x y => Classical.propDecidable (x = y)

def repeated (M : ℕ) (φ : Cube ι → ℝ) (x : Cube (Fin M × ι)) := ∏ j, φ (rows x j)

lemma independent (a : Fin M → Cube ι → ℝ) :
    (∑ x : Cube (Fin M × ι), ∏ j, a j (rows x j)) = ∏ j, ∑ z, a j z := by
  let e : Cube (Fin M × ι) ≃ (Fin M → Cube ι) :=
    ⟨rows,fun z ji => z ji.1 ji.2,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.prod_sum (κ:=fun _ => Cube ι)]
  exact e.sum_comp (fun x => ∏ j, a j (x j))

lemma Aligned.replicate (h : Aligned f φ) (M : ℕ) : Aligned (total M f) (repeated M φ) := by
  refine ⟨?_,fun x _ => total_defined f x,?_⟩
  · simp only [repeated,abs_prod]
    have mass : (∏ _ : Fin M, ∑ z, |φ z|) = 1 := by simp [h.mass]
    exact (independent (fun _ : Fin M => fun z => |φ z|)).trans mass
  intro x b hb
  by_cases zero : repeated M φ x = 0
  · simp [zero]
  have legal (j : Fin M) : ∃ b, f (rows x j) = some b :=
    h.legal _ (fun z => zero (prod_eq_zero (mem_univ j) z))
  choose z eq using legal
  have code : b = parityBit M z := by
    rw [total,valid f _ z eq,Option.getD_some] at hb
    exact (Option.some.inj hb).symm
  rw [code,sgn_parityBit,repeated,← prod_mul_distrib,abs_prod]
  exact prod_congr rfl (fun j _ => h.correct _ _ (eq j))

def rowSet (S : Finset (Fin M × ι)) (j : Fin M) := univ.filter fun i => (j,i) ∈ S

lemma walsh_rows (S : Finset (Fin M × ι)) (x : Cube (Fin M × ι)) :
    walsh S x = ∏ j, walsh (rowSet S j) (rows x j) := by
  have e : walsh S x = ∏ a, if a ∈ S then bit a x else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,walsh]
  rw [e,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro j _
  unfold walsh rowSet
  rw [prod_filter]
  rfl

lemma split_count (S : Finset (Fin M × ι)) (A : Finset ι) :
    (S ∩ (univ ×ˢ A)).card = ∑ j, (rowSet S j ∩ A).card := by
  have e : (S ∩ (univ ×ˢ A)).card = ∑ a, if a ∈ S ∩ (univ ×ˢ A) then (1:ℕ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]
  rw [e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext i
  simp [rowSet]

/-- Every nonzero test moment needs a contributing character on every
copy. The conclusion holds simultaneously for all thresholds, including
zero and the empty copy set. -/
theorem Requires.replicate {A : Finset ι} (req : Requires φ A k) (M : ℕ) :
    Requires (repeated M φ) (univ ×ˢ A) (M*k) := by
  intro S nz
  have split : (∑ x, repeated M φ x * walsh S x) =
      ∏ j, ∑ z, φ z * walsh (rowSet S j) z := by
    simp only [repeated,walsh_rows S,← prod_mul_distrib]
    exact independent (fun j z => φ z * walsh (rowSet S j) z)
  have le (j : Fin M) : k ≤ (rowSet S j ∩ A).card :=
    req _ (fun zero => nz (split.trans (prod_eq_zero (mem_univ j) zero)))
  have count : M*k ≤ ∑ j, (rowSet S j ∩ A).card := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => le j)
  exact count.trans_eq (split_count S A).symm

end PartialComposition.Suffix
