module

public import PachRefineMetricStep
public import PachRefineAppend

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix Module Real WithLp
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)] {Q : ∀ i, κ i → Mat d}
  {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ} {δ : ℝ}
  {T : Fin d → Mat d} {P : Fin d → Map d} {budget r : ℝ}

def chosen (y : ∀ i, κ i → Vec d) (I : Finset (Fin d)) (Y : Fin d → Space d) :=
  ∀ i ∈ I, ∃ j, Y i = toLp 2 (y i j)

def stopped (B : Fin d → Mat d) (T : Fin d → Mat d) (budget cap : ℝ) (J : Finset (Fin d)) :=
  ∀ W, admissible T budget W → residual B J W ≤ cap

lemma Lists.extend (h : Lists Q y L δ) (metric : ∀ i, Dual (T i) (P i))
    (rp : 0 < r) (cheap : 10*δ^2 ≤ r/2) (budget : ℝ)
    (J I : Finset (Fin d)) (sub : I ⊆ J) (Y : Fin d → Space d) (pick : chosen y I Y)
    (pos : 0 < (gramOn Y I).det) :
    ∃ J' I' : Finset (Fin d), ∃ Y' : Fin d → Space d,
      J ⊆ J' ∧ I ⊆ I' ∧ I' ⊆ J' ∧ J'.card-I'.card = J.card-I.card ∧
      chosen y I' Y' ∧ 0 < (gramOn Y' I').det ∧
      potential P Y I + (J'.card-J.card:ℕ)*(d*log (r/2)-budget) ≤ potential P Y' I' ∧
      stopped (average Q L) T budget (d*r+J'.card) J' := by
    by_cases stop : ∀ W, admissible T budget W → W ≤ (sp Y I)ᗮ → residual (average Q L) J W ≤ d*r
    · refine ⟨J,I,Y,Subset.rfl,Subset.rfl,sub,rfl,pick,pos,by simp,?_⟩
      have dim : finrank ℝ (sp Y I) = I.card :=
        (finrank_span_eq_card (Matrix.linearIndependent_of_det_gram_ne_zero pos.ne')).trans (Fintype.card_coe I)
      intro W adm
      refine (stopping h.base_psd h.iso J _ stop W adm).trans ?_
      rw [dim]
      exact add_le_add le_rfl (Nat.cast_le.mpr (card_le_card sub))
    push Not at stop
    obtain ⟨W,adm,cut,large⟩ := stop
    obtain ⟨i,fresh,j,hit⟩ := h.append_row W J rp cheap large
    have absent : i ∉ I := fun p => fresh (sub p)
    let X := toLp 2 (y i j)
    let Z := Function.update Y i X
    obtain ⟨next,gain⟩ := potential_step metric (half_pos rp) Y pos absent X adm cut hit
    have pick' : chosen y (insert i I) Z := by
      intro k hk
      rcases mem_insert.mp hk with rfl | old
      · exact ⟨j,Function.update_self _ _ _⟩
      rw [show Z k = Y k from Function.update_of_ne (show k ≠ i from fun e => absent (e ▸ old)) _ _]
      exact pick k old
    obtain ⟨J',I',Y',hj,hi,le,gap,sel,hp,paid,done⟩ :=
      Lists.extend h metric rp cheap budget (insert i J) (insert i I) (insert_subset_insert i sub) Z pick' next
    refine ⟨J',I',Y',(subset_insert _ _).trans hj,(subset_insert _ _).trans hi,le,?_,sel,hp,?_,done⟩
    · rwa [card_insert_of_notMem fresh,card_insert_of_notMem absent,Nat.add_sub_add_right] at gap
    have count := card_le_card hj
    rw [card_insert_of_notMem fresh] at count paid
    rw [show J'.card-J.card = (J'.card-(J.card+1))+1 by omega,Nat.cast_add_one]
    change potential P Y I + d*log (r/2)-budget ≤ potential P Z (insert i I) at gain
    linarith only [paid,gain]
termination_by d-J.card
decreasing_by
  have bound := (card_le_univ (insert i J)).trans_eq (Fintype.card_fin _)
  rw [card_insert_of_notMem fresh] at bound ⊢
  omega

end PachSelection.Refine
