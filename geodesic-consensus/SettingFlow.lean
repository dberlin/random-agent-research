module

public import SettingFibre

@[expose] public section
namespace GeodesicConsensus.Reference.Switch
open Finset Equiv Settings
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {S : Word I}

abbrev State (I A : Type) := Option A × Perm I

def weight (t : Switch S) (D : Menu I A) (s : Word I) (j : I) (x : State I A) :=
  given S s x.2 * t.test D j x.2 x.1

def localEdge (t : Switch S) (D : Menu I A) (s y : Word I) (x u : State I A) :=
  Transport.joint (t.part D s y t.i) (t.part D s y t.j) x.1 x.2 u.1 u.2

def settingEdge (t : Switch S) (D : Menu I A) (s : Word I) (x u : State I A) :=
  (∑ y, t.localEdge D s y x u) / (atVertex S s).card

def unequal {T : Type} (z r : T) : ℝ := if z = r then 0 else 1

def mismatch (x u : State I A) : ℝ := unequal x.1 u.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
lemma mismatch_eq (x u : State I A) : mismatch x u = if x.1 = u.1 then 0 else 1 := by
  by_cases h : x.1 = u.1 <;> simp [mismatch,unequal,h]

private lemma part_nn (t : Switch S) (D : Menu I A) (s y : Word I) (j : I) (z : Option A) (σ : Perm I) :
    0 ≤ t.part D s y j z σ := by
  unfold part; split
  · exact law_nonneg D.nn _ _ _
  · exact le_rfl

private lemma total (t : Switch S) (D : Menu I A) (s y : Word I) (j : I) :
    ∑ z, Transport.marginal (t.part D s y j) z = (joint S t.Y s y).card := by
  unfold Transport.marginal part
  rw [sum_comm]
  have id (σ : Perm I) : (∑ z, if σ ∈ joint S t.Y s y then t.test D j σ z else 0) =
      if σ ∈ joint S t.Y s y then (1:ℝ) else 0 := by
    by_cases h : σ ∈ joint S t.Y s y
    · simp only [h,↓reduceIte,test,law_total]
    · simp only [h,↓reduceIte,sum_const_zero]
  simp_rw [id]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

private lemma off_diag {T X : Type} [Fintype T] [Fintype X] (z : T) (g : T → X → ℝ) :
    (∑ r, ∑ x, g r x * unequal z r) = ∑ r ∈ univ.erase z, ∑ x, g r x := by
  unfold unequal
  rw [← sum_erase_add _ _ (mem_univ z)]
  simp only [ite_true,mul_zero,sum_const_zero,add_zero]
  exact sum_congr rfl fun r hr => by simp [Ne.symm (mem_erase.mp hr).1]

private lemma local_match (t : Switch S) (D : Menu I A) (s y : Word I) :
    (∀ x u, 0 ≤ t.localEdge D s y x u) ∧
    (∀ x, ∑ u, t.localEdge D s y x u = t.part D s y t.i x.1 x.2) ∧
    (∀ u, ∑ x, t.localEdge D s y x u = t.part D s y t.j u.1 u.2) ∧
    (∑ x, ∑ u, t.localEdge D s y x u * mismatch x u) =
      ∑ σ ∈ joint S t.Y s y, t.settingPrice D σ := by
  have p := t.part_nn D s y t.i
  have q := t.part_nn D s y t.j
  have m := (t.total D s y t.i).trans (t.total D s y t.j).symm
  refine ⟨fun x u => Transport.joint_nonneg p q _ _ _ _,?_,?_,?_⟩
  · intro x; rw [Fintype.sum_prod_type]; exact Transport.incoming p q m _ _
  · intro u; rw [Fintype.sum_prod_type]; exact Transport.outgoing p q m _ _
  refine Eq.trans ?_ ((Transport.disagreement p q m).trans (t.setting_gap D s y))
  simp only [Fintype.sum_prod_type,localEdge,mismatch]
  refine sum_congr rfl fun z _ => sum_congr rfl fun σ _ => ?_
  exact off_diag z (Transport.joint (t.part D s y t.i) (t.part D s y t.j) z σ)

private lemma project_part (t : Switch S) (D : Menu I A) (s : Word I) (j : I) (x : State I A) :
    (∑ y, t.part D s y j x.1 x.2) / (atVertex S s).card = t.weight D s j x := by
  by_cases h : S ∘ x.2 = s <;> simp [part,joint,h,weight,given,div_eq_inv_mul]

private lemma compatible (t : Switch S) (D : Menu I A) (s : Word I) (x u : State I A)
    (live : 0 < t.settingEdge D s x u) : t.Compatible s x.2 u.2 := by
  obtain ⟨y,hy⟩ : ∃ y, 0 < t.localEdge D s y x u := by
    by_contra! bad
    exact live.not_ge (div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun y _ => bad y) (Nat.cast_nonneg _))
  have a := t.local_match D s y
  have mem (v : State I A) (j : I) (h : 0 < t.part D s y j v.1 v.2) : v.2 ∈ joint S t.Y s y := by
    by_contra no; simp [part,no] at h
  have l := mem x t.i (by rw [← a.2.1]; exact hy.trans_le (single_le_sum (fun v _ => a.1 x v) (mem_univ u)))
  have r := mem u t.j (by rw [← a.2.2.1]; exact hy.trans_le (single_le_sum (fun v _ => a.1 v u) (mem_univ x)))
  obtain ⟨_,ls,ly⟩ := mem_filter.mp l
  obtain ⟨_,rs,ry⟩ := mem_filter.mp r
  exact ⟨ls,rs,ly.trans ry.symm⟩

/-- Keep the tag of the traversed edge in the state. Both marginal laws
include the conditional relabelling and the actual setting test. -/
theorem setting_coupling (t : Switch S) (D : Menu I A) (s : Word I) :
    (∀ x u, 0 ≤ t.settingEdge D s x u) ∧
    (∀ x, ∑ u, t.settingEdge D s x u = t.weight D s t.i x) ∧
    (∀ u, ∑ x, t.settingEdge D s x u = t.weight D s t.j u) ∧
    (∀ x u, 0 < t.settingEdge D s x u → t.Compatible s x.2 u.2) ∧
    (∑ x, ∑ u, t.settingEdge D s x u * mismatch x u) = conditional S (t.settingPrice D) s := by
  have a := t.local_match D s
  refine ⟨fun x u => div_nonneg (sum_nonneg fun y _ => (a y).1 x u) (Nat.cast_nonneg _),
    ?_,?_,t.compatible D s,?_⟩
  · intro x
    unfold settingEdge; rw [← sum_div,sum_comm,← t.project_part]
    exact congrArg (· / ((atVertex S s).card : ℝ)) (sum_congr rfl fun y _ => (a y).2.1 x)
  · intro u
    unfold settingEdge; rw [← sum_div,sum_comm,← t.project_part]
    exact congrArg (· / ((atVertex S s).card : ℝ)) (sum_congr rfl fun y _ => (a y).2.2.1 u)
  · simp only [settingEdge,div_mul_eq_mul_div,sum_mul,← sum_div,conditional_eq]
    congr 1
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm,← sum_fiberwise (atVertex S s) (fun σ : Perm I => t.Y ∘ σ) (t.settingPrice D)]
    refine sum_congr rfl fun y _ => ?_
    have eq : (atVertex S s).filter (fun σ : Perm I => t.Y ∘ σ = y) = joint S t.Y s y := by
      ext; simp [atVertex,joint]
    rw [eq]; exact (a y).2.2.2

end
end GeodesicConsensus.Reference.Switch
