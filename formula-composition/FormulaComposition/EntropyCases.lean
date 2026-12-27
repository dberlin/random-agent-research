module

public import FormulaComposition.EntropyTrim
public import FormulaComposition.EntropyPigeon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω β : Type} {k u : ℕ}

/-- Uniform range bounds survive arbitrary subbucket selection. -/
theorem small_image (s : Finset Ω) (P : Ω → Piece k u) (F : Piece k u → β)
    (he : log (alpha k u) ≤ 1/10^14 * info u) (hp : ∀ t ∈ s, Price (1+2/10^10) (P t)) :
    ∀ q ⊆ s, Small q (Bits u) (fun t => F (P t)) := by
  intro q hq
  have hh := price_point q P (by norm_num : (0:ℝ) ≤ 1+2/10^10) (fun t ht => hp t (hq ht)) F he
  unfold Small
  linarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le (volume_nn q (Bits u)),volume_nn q (Bits u)]

abbrev Card2 := Bool × Sum (Bin × Path) Bool

def Witness (v : Card2) (R : Tables 2 (Bits u)) : Prop :=
  let X := parityRow v.1 (R 0)
  let Y := R 1
  match v.2 with
  | .inl (i,p) => ∃ (c a : Hole 2 u) (d : Tree 2 u), Scissors i c a d ∧
      Way X Y (cutM c) (cutM a) (cutD d) p
  | .inr g => ∃ (C A B : Piece 2 u), Price (1+2/10^10) C ∧ Price (1+2/10^10) A ∧
      Price (1+2/10^10) B ∧ Plot X Y (mask grid2 g C) (data grid2 g A) (data grid2 g B)

theorem invert_plot (J : Bits u → Bits u → Input k u)
    (X Y : Row (Bits u)) (g : Bool) (C A B : Piece k u)
    (h : avg (fun i j => Count.bind force C (Count.bind (test g) A B) (J i j) false ≠
      xor (X i) (Y j)) ≤ 1/10^500) :
    Plot (parityRow g X) Y (mask J g C) (data J g A) (data J g B) := by
  refine (avg_mono ?_).trans h
  intro i j he hh
  unfold error put union at he
  rw [gate_data,hh] at he
  exact he (by cases g <;> simp [parityRow])

theorem witness_exists (R : Tables 2 (Bits u)) (t : Tree 2 u)
    (hv : price 2 u < 1/10^12) (h0 : 2 ≤ t.leaves * price 2 u) (h : t.leaves * price 2 u ≤ 3+1/10^18)
    {δ : ℝ} (hd : δ ≤ 1/10^500) (hf : Fits R δ (sub t)) : ∃ v, Witness v R := by
  obtain ⟨b,hb⟩ := near_grid hf
  rcases decompose t hv h0 h with ht | ht
  · obtain ⟨i,c,a,d,he,hs⟩ := ht
    rw [he] at hb
    have hc : Close (parityRow b (R 0)) (R 1) (cutD (c.plug (a.plug d))) := by
      refine (avg_mono ?_).trans (hb.trans hd)
      intro i j hij
      simpa only [error,cutD,data,grid2,Bool.false_xor] using hij
    rw [cut_plug,cut_plug] at hc
    obtain ⟨p,hp⟩ := way_exists _ _ _ _ _ hc
    exact ⟨(b,.inl (i,p)),c,a,d,hs,hp⟩
  obtain ⟨g,c,a,d,he,hc,ha,hh⟩ := ht
  rw [he,← bind_ctx,← bind_gate] at hb
  have hp := invert_plot grid2 (parityRow b (R 0)) (R 1) g (ctx c) (sub a) (sub d) (hb.trans hd)
  rw [show parityRow g (parityRow b (R 0)) = parityRow (xor g b) (R 0) by
    funext i; cases g <;> cases b <;> simp [parityRow]] at hp
  exact ⟨(xor g b,.inr g),ctx c,sub a,sub d,⟨_,can_ctx _,hc⟩,⟨_,can_sub _,ha⟩,⟨_,can_sub _,hh⟩,hp⟩

theorem witness_absurd (s : Finset (Tables 2 (Bits u))) (hs : s.Nonempty)
    (hsz : (2 - 1/10^13) * info u + log 1024 ≤ log s.card)
    (hl : Large (Bits u)) (he : log (alpha 2 u) ≤ 1/10^14 * info u)
    (v : Card2) (hh : ∀ R ∈ s, Witness v R) : False := by
  obtain ⟨b,⟨i,p⟩ | g⟩ := v
  · let _ : Nonempty (Hole 2 u) := ⟨.hole⟩
    let _ : Nonempty (Tree 2 u) := ⟨.const false⟩
    simp only [Witness] at hh
    choose! c a d h h' using hh
    exact trim_absurd hs (rows_inj b) hl (by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 1024)])
      he i p c a d h h'
  simp only [Witness] at hh
  choose! C A B hc ha hb h using hh
  exact branch_count hl hs (rows_inj b) (by linarith [info_pos u]) h
    (small_image s C (mask grid2 g) he hc) (small_image s A (data grid2 g) he ha)
    (small_image s B (data grid2 g) he hb)

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.witness_absurd
