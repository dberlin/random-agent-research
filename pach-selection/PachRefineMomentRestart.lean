module

public import PachRefineMomentBranch

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ}
  {x f l τ b s : ℝ} {H T M : Fin d → Mat d} {P : Fin d → Map d}

lemma Lists.both (h : Lists Q y L (exp (-x))) (hd : 0 < d) (w : Window y x f l)
    (tiny : 20*exp (-x) ≤ 1) (tp : exp (-x) ≤ τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (sn : 0 ≤ s) (gap : 1/8 ≤ b-s/2) (hx : 688 ≤ x) (cheap : 10*exp (-x)^2 ≤ exp (-s*x)/2) :
    let F := narrow y (exp (-x)) f
    let E := narrow y (exp (-x)) l
    let p := (F.card:ℝ)
    let m := (E.card:ℝ)
    let t := d*exp (-s*x)
    ∃ (J : Finset (Fin d)) (j : ℝ), 0 ≤ j ∧ J.card = p+j ∧
      stopped (average Q L) T (-2*d*b*x) (p+j+t) J ∧
      stopped (average Q L) T (-2*d*b*x) (p+2*j+t) E ∧
      Slice y x f (((f-s/2)*p+(b-s)*j)*x-400*(p+j)-t) ∧
      Slice y x f ((l-s/2)*m*x-400*m-t) := by
  intro F E p m t
  have sub : F ⊆ E := w.nest w.lf
  have xn := w.xp.le
  have sizeE : x*E.card ≤ 344*d := w.narrow_count.trans (by
    linarith only [Nat.cast_nonneg (α := ℝ) d])
  have sm := small_count hx sizeE
  have card := card_le_card sub
  have fs : 2*F.card ≤ d := by omega
  have adj : 1/8 ≤ b-0-s/2 := by rwa [sub_zero]
  obtain ⟨J,I,Y,fj,ij,pick,pos,miss,size,gain,stop⟩ := h.extended hd w metric
    (by linarith only [hx]) adj tiny cheap F fs
  rw [sub_zero] at gain stop
  let j := ((J.card-F.card:ℕ):ℝ)
  have jn : 0 ≤ j := Nat.cast_nonneg _
  have jp : (J.card:ℝ) = p+j := by unfold j p; rw [Nat.cast_sub (card_le_card fj)]; ring
  have sizeF := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) xn).trans w.narrow_count
  have cap : x*J.card ≤ 344*d := by
    change x*p ≤ 32*d at sizeF
    change x*j ≤ 312*d at size
    rw [jp]
    linarith only [sizeF,size]
  have bound : (J \ E).card ≤ J.card - F.card := by
    rw [← card_sdiff_of_subset fj]
    exact card_le_card (sdiff_subset_sdiff (Subset.rfl) sub)
  have eps : 10*exp (-x)^2 < 1 := by nlinarith only [tiny,exp_pos (-x)]
  have half : s/2 ≤ b := by linarith only [gap]
  refine ⟨J,j,jn,jp,?_,?_,?_,?_⟩
  · intro W adm
    exact (stop W adm).trans_eq (by rw [jp]; exact add_comm _ _)
  · intro W adm
    have fee : ((J \ E).card:ℝ) ≤ j := Nat.cast_le.mpr bound
    have le := stop W adm
    rw [jp] at le
    refine (restart h.base_psd h.base_trace J E W).trans ?_
    change _ ≤ p+2*j+d*exp (-s*x)
    linarith only [fee,le]
  · exact h.slice hd w eps tp metric sn half le_rfl fj ij pick pos rfl jn jp cap
      (small_count hx cap) miss gain
  obtain ⟨I',ie,Z,sel,lost,hp,paid⟩ := h.seed_potential xn rfl tiny hd E sm P
    (fun i => (metric i).dual.large)
  have alt := h.slice (p := m) (j := 0) hd w eps tp metric sn half w.lf (Subset.rfl : E ⊆ E)
    ie sel hp rfl le_rfl (add_zero m).symm sizeE sm lost (by rw [zero_mul,add_zero]; exact paid)
  simpa only [mul_zero,add_zero] using alt

end PachSelection.Refine
