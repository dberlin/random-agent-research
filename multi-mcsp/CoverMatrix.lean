module

public import CoverScan

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Classical Finset

/-- Explicit reduction instance and a gate certificate in the truth-column
    model. Only the edge columns need their graph incidence, and all arrays
    may use any common row order. -/
structure MatrixInput where
  n : ℕ
  a : ℕ
  e : ℕ
  g : ℕ
  h : ℕ
  incidence : Fin e → Fin n → Prop
  edgeAt : Fin e → Fin h → Prop
  auxAt : Fin a → Fin h → Prop
  gateAt : Fin g → Fin h → Prop

namespace MatrixInput
variable (z : MatrixInput)

def extra (i : Fin z.g) :=
  (∀ t : Fin z.e, ¬∀ r, z.gateAt i r ↔ z.edgeAt t r) ∧
  (∀ t : Fin z.a, ¬∀ r, z.gateAt i r ↔ z.auxAt t r)

def link (i : Fin z.g) (t : Fin z.e) :=
  (∀ r, z.edgeAt t r → z.gateAt i r) ∨ (∀ r, z.gateAt i r → z.edgeAt t r) ∨
  (∀ r, z.gateAt i r ↔ ¬ z.edgeAt t r)

def eligible (i : Fin z.g) (v : Fin z.n) := ∀ t, z.link i t → z.incidence t v

def selected (v : Fin z.n) := ∃ i, z.extra i ∧ z.eligible i v ∧ ∀ w, w < v → ¬z.eligible i w

end MatrixInput

variable {D : Type} [Fintype D] {n : ℕ}
variable (S : (Fin n) → Finset D) (A : Finset (Finset D)) (E : Finset (Finset (Fin n)))
  (l : List (Table D))

def enumerate {X : Type} (T : Finset X) : Fin T.card ≃ ↥T :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm

def matrix : MatrixInput :=
  let p := (Fintype.equivFin (Bool × Finset D)).symm
  ⟨n,A.card,E.card,l.length,Fintype.card (Bool × Finset D),
    fun t v => v ∈ (enumerate E t).val,
    fun t r => edge S (enumerate E t).val (p r).1 (p r).2,
    fun t r => mono (enumerate A t).val (p r).1 (p r).2,
    fun i r => l.get i (p r).1 (p r).2⟩

private lemma rows_iff (P : Bool → Finset D → Prop) :
    (∀ i, let y := (Fintype.equivFin (Bool × Finset D)).symm i; P y.1 y.2) ↔ ∀ b r, P b r := by
  refine ⟨fun h b r => ?_,fun h _ => h _ _⟩
  simpa only [Equiv.symm_apply_apply] using h (Fintype.equivFin (Bool × Finset D) (b,r))

private lemma rows_eq (q f : Table D) :
    (∀ i, let y := (Fintype.equivFin (Bool × Finset D)).symm i; q y.1 y.2 ↔ f y.1 y.2) ↔ q = f := by
  rw [rows_iff (fun b r => q b r ↔ f b r)]
  exact ⟨fun h => funext fun b => funext fun r => propext (h b r),fun e _ _ => by rw [e]⟩

private lemma missing {B : Type} (s : Fin n → Finset B) (a : Finset (Finset B))
    (e : Finset (Finset (Fin n))) (q : Table B) :
    q ∉ targets s a e ↔
      (∀ t, q ≠ edge s (enumerate e t).val) ∧ (∀ t, q ≠ mono (enumerate a t).val) := by
  have absent {X : Type} (T : Finset X) (f : X → Table B) :
      (∀ j, q ≠ f (enumerate T j).val) ↔ q ∉ T.image f := by
    constructor
    · rintro h mem
      obtain ⟨t,ht,eq⟩ := mem_image.mp mem
      have he := h ((enumerate T).symm ⟨t,ht⟩)
      rw [Equiv.apply_symm_apply] at he
      exact he eq.symm
    · intro h j eq
      exact h (mem_image.mpr ⟨_,(enumerate T j).property,eq.symm⟩)
  rw [targets,notMem_union,← absent a mono,← absent e (edge s),and_comm]

private lemma extra_iff (i : Fin l.length) :
    (matrix S A E l).extra i ↔ l.get i ∉ targets S A E := by
  unfold MatrixInput.extra
  dsimp only [matrix]
  rw [missing]
  exact and_congr (forall_congr' fun _ => not_congr (rows_eq _ _))
    (forall_congr' fun _ => not_congr (rows_eq _ _))

private lemma eligible_iff (i : Fin l.length) (v : (Fin n)) :
    (matrix S A E l).eligible i v ↔ available S E (l.get i) v := by
  have link_iff (t : Fin E.card) : (matrix S A E l).link i t ↔
      incident (l.get i) (edge S (enumerate E t).val) := by
    let q := l.get i
    let f := edge S (enumerate E t).val
    exact or_congr (rows_iff (fun b r => f b r → q b r))
      (or_congr (rows_iff (fun b r => q b r → f b r)) (rows_eq q (neg f)))
  constructor
  · intro h e he hit
    obtain ⟨t,ht⟩ := (enumerate E).surjective ⟨e,he⟩
    have hm : incident (l.get i) (edge S (enumerate E t).val) := by rw [ht]; exact hit
    have hv : v ∈ (enumerate E t).val := h t ((link_iff t).mpr hm)
    rwa [ht] at hv
  · exact fun h t link => h _ (enumerate E t).property ((link_iff t).mp link)

theorem selected_iff (v : (Fin n)) : (matrix S A E l).selected v ↔ v ∈ recovered S A E l := by
  simp only [MatrixInput.selected,recovered,mem_filter,mem_univ,true_and,mem_sdiff,
    List.mem_toFinset,List.mem_iff_get,first]
  constructor
  · rintro ⟨i,hi,hv,h⟩
    exact ⟨_,⟨⟨i,rfl⟩,(extra_iff S A E l i).mp hi⟩,(eligible_iff S A E l i v).mp hv,
      fun w hw ok => h w hw ((eligible_iff S A E l i w).mpr ok)⟩
  · rintro ⟨_,⟨⟨i,rfl⟩,hi⟩,hv,h⟩
    exact ⟨i,(extra_iff S A E l i).mpr hi,(eligible_iff S A E l i v).mpr hv,
      fun w hw ok => h w hw ((eligible_iff S A E l i w).mp ok)⟩

end Multi.CoverScan
