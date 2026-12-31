module

public import ToeplitzOrder

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Finset
open scoped Classical
variable {M n m : ℕ}

/-- Literal occurrences, not distinct sets of literals, are counted. -/
def matched (P : List (Clause n m)) (x : Cube (Fin n ⊕ Fin (width m))) (b : Bool) :=
  ∃ i : Fin P.length, (P.get i).1 = b ∧
    ∀ j : Fin P.length, (∀ t ∈ (P.get j).2, x t.1 = t.2) ↔ j = i

lemma positions (F : Bank n M) :
    ∃ e : Fin (generate F).length ≃ Index M, ∀ i,
      description ((generate F).get i) = (color (e i),terms (input F) (e i)) := by
  have h : (generate F).length = (kept M).length := by rw [generated,List.length_map]
  refine ⟨(finCongr h).trans (sequence M),fun i => ?_⟩
  have a : i.val < ((generate F).map description).length := by simp
  let g (j : Fin (kept M).length) := (color (sequence M j),terms (input F) (sequence M j))
  have b : i.val < (List.ofFn g).length := by
    rw [List.length_ofFn]
    exact i.isLt.trans_eq h
  have p : ((generate F).map description)[i.val]? = (List.ofFn g)[i.val]? :=
    congrArg (fun l => l[i.val]?) (printed F)
  rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
    List.getElem_map,List.getElem_ofFn] at p
  exact Option.some.inj p

/-- The syntax emitted on the output port has exactly the legal domain
    and labels of the analyzed promise, including all invalid seeds. -/
theorem legal (F : Bank n M) (x : Cube (Fin n ⊕ Fin (width (levels M)))) (b : Bool) :
    task (input F) x = some b ↔ matched (generate F) x b := by
  obtain ⟨e,h⟩ := positions F
  let S := hits (live (terms (input F)) x) (fun _ => true)
  have yes (j) : (∀ t ∈ ((generate F).get j).2, x t.1 = t.2) ↔ e j ∈ S := by
    have eq : ((generate F).get j).2.toFinset = terms (input F) (e j) := congrArg Prod.snd (h j)
    simp only [S,hits,mem_filter,live,mem_univ,true_and,and_true,← eq,List.mem_toFinset]
  have tint (i) : ((generate F).get i).1 = color (e i) := congrArg Prod.fst (h i)
  constructor
  · intro eq
    unfold task colored at eq
    split at eq
    · rename_i unique
      refine ⟨e.symm unique.choose,?_,fun j => ?_⟩
      · rw [tint,e.apply_symm_apply]; exact Option.some.inj eq
      · rw [yes,show S = {unique.choose} from unique.choose_spec,mem_singleton,e.eq_symm_apply]
    contradiction
  rintro ⟨i,hi,single⟩
  have eq : S = {e i} := by
    ext y
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [← yes,single,mem_singleton,e.injective.eq_iff]
  exact (colored_unique eq color).trans (congrArg some ((tint i).symm.trans hi))

end PartialComposition.Isolation.Toeplitz
