module

public import SpliceModel
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Basic

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {A G : Type} {m l : ℕ}

/-- Vertices are numbered in parent-before-child order. Edge i enters i+1. -/
structure Tree (m : ℕ) where
  parent : Fin m → Fin (m+1)
  earlier : ∀ i, parent i < i.succ

def Compatible (T : Tree m) (lab : Fin m → A → G) (w : Fin (m+1) → A) : Prop :=
  ∀ i, lab i (w i.succ) = lab i (w (T.parent i))

/-- Read one independent digit on each edge, starting with an arbitrary root. -/
private theorem propagate {B : Type} (T : Tree m) (step : Fin m → B → B) (root : B) :
    ∃ w : Fin (m+1) → B, w 0 = root ∧ ∀ i, w i.succ = step i (w (T.parent i)) := by
  suffices h : ∀ k : ℕ, k ≤ m → ∃ w : Fin (m+1) → B, w 0 = root ∧
      ∀ i : Fin m, i.val < k → w i.succ = step i (w (T.parent i)) by
    obtain ⟨w,hw,h⟩ := h m le_rfl
    exact ⟨w,hw,fun i => h i i.isLt⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => root, rfl, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    intro hk
    let j : Fin m := ⟨k,hk⟩
    obtain ⟨w,hw,h⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨Function.update w j.succ (step j (w (T.parent j))), ?_, ?_⟩
    · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, hw]
    intro i hi
    have hij : i.succ ≤ j.succ := by change i.val+1 ≤ k+1; exact hi
    rw [Function.update_of_ne (ne_of_lt ((T.earlier i).trans_le hij))]
    rcases lt_or_eq_of_le hij with lt | eq
    · rw [Function.update_of_ne lt.ne]
      exact h i (Nat.lt_of_succ_lt_succ lt)
    · have eq' := Fin.succ_injective _ eq
      subst i
      exact Function.update_self _ _ _

/-- No distinctness requirement: the same witness may supply several fragments. -/
theorem tree_count (T : Tree m) (lab : Fin m → A → G) (s : Finset A)
    (large : ∀ a ∈ s, ∀ i, l ≤ #{b ∈ s | lab i b = lab i a}) :
    ∃ runs : Finset (Fin (m+1) → A), runs.card = s.card*l^m ∧
      ∀ w ∈ runs, (∀ v, w v ∈ s) ∧ Compatible T lab w := by
  have choices (i : Fin m) (a : ↥s) :
      ∃ pick : Fin l ↪ ↥s, ∀ d, lab i (pick d) = lab i a := by
    let fibre := s.filter (fun b => lab i b = lab i a)
    have h : Fintype.card (Fin l) ≤ Fintype.card ↥fibre := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using large a a.property i
    let e := (Function.Embedding.nonempty_of_card_le h).some
    refine ⟨⟨fun d => ⟨e d, (mem_filter.mp (e d).property).1⟩, ?_⟩, ?_⟩
    · intro d d' he
      exact e.injective (Subtype.ext (congrArg (fun a : ↥s => a.val) he))
    · exact fun d => (mem_filter.mp (e d).property).2
  choose pick good using choices
  have make (p : ↥s × (Fin m → Fin l)) :=
    propagate T (fun i a => pick i a (p.2 i)) p.1
  choose w root edge using make
  let run := fun p v => (w p v).val
  have inj : Function.Injective run := by
    intro p r eq
    have same (v) : w p v = w r v := Subtype.ext (congrFun eq v)
    apply Prod.ext
    · exact (root p).symm.trans ((same 0).trans (root r))
    · funext i
      have e := same i.succ
      rw [edge, edge, same (T.parent i)] at e
      exact (pick i _).injective e
  refine ⟨univ.image run, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro u hu
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    refine ⟨fun v => (w p v).property, ?_⟩
    intro i
    unfold run
    rw [edge]
    exact good i _ _

#check tree_count
#print axioms tree_count
end
end AdaptiveMCSP
