module

public import PromiseEndpointNegative
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral Module
open scoped Classical
variable {I Ω X : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r : ℕ} {α β : V Ω}

def old (g : Promise Ω) := Pi.spanSubset ℝ {x | sign g x = -1}
def opposite (g : Promise Ω) := Pi.spanSubset ℝ {x | sign g x = -1}ᶜ

lemma split_dim (g : Promise Ω) : finrank ℝ (opposite g) + finrank ℝ (old g) = finrank ℝ (V Ω) := by
  rw [opposite,old,Pi.dim_spanSubset,Pi.dim_spanSubset,add_comm,Set.ncard_add_ncard_compl,
    Nat.card_eq_fintype_card]
  exact (Module.finrank_fintype_fun_eq_card (R:=ℝ) (η:=Ω)).symm

lemma old_support {h : V Ω} (hh : h ∈ old g) (x) (hx : sign g x = 1) : h x = 0 :=
  Pi.mem_spanSubset_iff.mp hh x (show sign g x ≠ -1 by rw [hx]; norm_num)

lemma anchor_out (law : Oriented B g r α β) : amp α ∉ old g := by
  intro inside
  obtain ⟨ea,eb,corr⟩ := endpoints law
  have low : -dot (amp β) (amp β) ≤ form g (amp β) := by
    rw [dot,form_eval,← sum_neg_distrib]
    apply sum_le_sum
    intro x _
    rcases sign_cases g x with h|h
    · rw [h,neg_one_mul]
    rw [h,one_mul]; exact neg_le_self (mul_self_nonneg _)
  have bad : form g (amp α) = -dot (amp α) (amp α) := by
    rw [dot,form_eval,← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rcases sign_cases g x with h|h
    · rw [h,neg_one_mul]
    rw [old_support inside x h]; ring
  linarith only [ea,eb,corr,low,bad]

lemma graph_start (g : Promise Ω) : ((graph g 0).restrict (opposite g)).PosDef := by
  intro u nz
  have ne : u.val ≠ 0 := fun e => nz (Subtype.ext e)
  have p : 0 < dot u.val u.val := lt_of_le_of_ne (pos _) (Ne.symm (mt (dot_zero_iff _).mp ne))
  change 0 < graph g 0 u.val
  rw [graph_eval,LinearMap.zero_apply,map_zero,add_zero,form_eval]
  apply p.trans_eq
  apply sum_congr rfl
  intro x _
  rcases sign_cases g x with h|h
  · have zero : u.val x = 0 := Pi.mem_spanSubset_iff.mp u.property x
      (show x ∉ {i | sign g i = -1}ᶜ from fun n => n h)
    rw [zero]; ring
  rw [h,one_mul]

lemma graph_finish (law : Oriented B g r α β) {R : Op Ω} (endmap : Final B α β r R) :
    ((-graph g R).restrict (old g ⊔ Submodule.span ℝ {amp α})).PosDef := by
  intro u nz
  have ne : u.val ≠ 0 := fun e => nz (Subtype.ext e)
  change 0 < -graph g R u.val
  rw [neg_pos]
  obtain ⟨h,hh,y,hy,e⟩ := Submodule.mem_sup.mp u.property
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [← e] at ne ⊢
  exact negative_strict law endmap h (old_support hh) a ne

/-- The endpoint adds a whole negative dimension; at some genuine
intermediate parameter the graph form has a nonzero kernel. -/
theorem graph_crossing [TopologicalSpace X] [PreconnectedSpace X] (law : Oriented B g r α β)
    {R : X → Op Ω} (joint : Continuous (fun p : X × V Ω => R p.1 p.2))
    {x y : X} (start : R x = 0) (finish : Final B α β r (R y)) :
    ∃ t : X, ∃ z : V Ω, z ≠ 0 ∧ ∀ w : V Ω, graph g (R t) (z+w) = graph g (R t) w := by
  have cont : Continuous (form g) := by
    change Continuous (fun p : V Ω => form g p)
    simp only [form_eval]
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_apply _).mul (continuous_apply _))
  have jointQ : Continuous (fun p : X × V Ω => graph g (R p.1) p.2) :=
    (cont.comp continuous_snd).add (cont.comp joint)
  have first : ((graph g (R x)).restrict (opposite g)).PosDef := by rw [start]; exact graph_start _
  apply signature_crossing (Q:=fun t => graph g (R t)) jointQ first (graph_finish law finish)
  rw [Submodule.finrank_sup_span_singleton (anchor_out law),← add_assoc,split_dim]
  exact Nat.lt_succ_self _

end PartialComposition.Endpoint
