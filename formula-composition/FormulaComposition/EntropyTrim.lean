module

public import FormulaComposition.EntropyTree
public import FormulaComposition.EntropyNested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω : Type} {u : ℕ} {s : Finset Ω}
    {X Y : Ω → Row (Bits u)} {C A : Ω → Mask (Bits u)} {D : Ω → Data (Bits u)}

abbrev Path := Option (Bool × Fin 3)

def Way {ι : Type} [Fintype ι] (x y : Row ι) (c a : Mask ι) (d : Data ι) : Path → Prop
  | none => Recover (put a d) x (1/10^40) ∧ Recover (flip (put a d)) y (1/10^40)
  | some (false,i) => Exit c a d x y i
  | some (true,i) => Exit (flip c) (flip a) (flip d) y x i

theorem way_exists (x y : Row (Bits u)) (c a : Mask (Bits u)) (d : Data (Bits u))
    (h : Close x y (put c (put a d))) : ∃ p, Way x y c a d p := by
  rcases nested_choices h with hh | ⟨i,hh⟩ | ⟨i,hh⟩
  · exact ⟨none,hh⟩
  · exact ⟨some (false,i),hh⟩
  exact ⟨some (true,i),hh⟩

theorem way_cost (p : Path) (hl : Large (Bits u)) (hi : Knows s (join X Y) id)
    (h : ∀ t ∈ s, Way (X t) (Y t) (C t) (A t) (D t) p) :
    total s ≤ H s (fun t => put (A t) (D t)) + 2 * volume s (Bits u) / 10^30 ∨
    total s ≤ H s D + volume s (Bits u) * log 2 + volume s (Bits u) / 10^30 ∨
    total s ≤ H s C + H s D + 2 * volume s (Bits u) / 10^30 ∨
    2 * total s ≤ H s C + H s A + volume s (Bits u) * log 2 + 3 * volume s (Bits u) / 10^30 := by
  cases p with
  | none =>
    left
    exact full_floor hi (cheap_line hl id (fun t ht => (h t ht).1))
      (cheap_line hl flip (fun t ht => (h t ht).2))
  | some p =>
    right
    obtain ⟨b,i⟩ := p
    cases b
    · exact exit_cost s X Y C A D hl hi i h
    have hc : Knows s C (fun t => flip (C t)) := fun _ _ _ _ he => congrArg flip he
    have ha : Knows s A (fun t => flip (A t)) := fun _ _ _ _ he => congrArg flip he
    have hd : Knows s D (fun t => flip (D t)) := fun _ _ _ _ he => congrArg flip he
    rcases exit_cost s Y X (fun t => flip (C t)) (fun t => flip (A t)) (fun t => flip (D t)) hl
      (turn hi) i h with hh | hh | hh
    · left; linarith [hd.le]
    · right; left; linarith [hd.le,hc.le]
    right; right; linarith [hc.le,ha.le]

def cutM (c : Hole 2 u) := mask grid2 false (ctx c)
def cutD (d : Tree 2 u) := data grid2 false (sub d)

theorem cut_plug (c : Hole 2 u) (d : Tree 2 u) : cutD (c.plug d) = put (cutM c) (cutD d) := by
  unfold cutM cutD mask data put
  rw [← bind_ctx]; funext i j; simp [Count.bind]
  cases force (ctx c (grid2 i j)) <;> simp

theorem trim_absurd (hs : s.Nonempty) (hxy : Knows s (join X Y) id) (hl : Large (Bits u))
    (hsz : (2 - 1/10^13) * info u ≤ log s.card) (he : log (alpha 2 u) ≤ 1/10^14 * info u)
    (i : Bin) (p : Path) (c a : Ω → Hole 2 u) (d : Ω → Tree 2 u)
    (hh : ∀ t ∈ s, Scissors i (c t) (a t) (d t))
    (hp : ∀ t ∈ s, Way (X t) (Y t) (cutM (c t)) (cutM (a t)) (cutD (d t)) p) : False := by
  obtain ⟨z,hz⟩ := hs
  have h0 : 0 ≤ 3-2/10^11-rate i := le_trans (mul_nonneg (Nat.cast_nonneg _) (price_pos _ _).le)
    (hh z hz).2.1
  have hc := price_point s (fun t => ctx (c t)) (show 0 ≤ rate i by unfold rate; positivity)
    (fun t ht => ⟨_,can_ctx _,(hh t ht).1⟩) (mask grid2 false) he
  have hc' := price_point s (fun t => ctx (c t)) (show (0:ℝ) ≤ 2-9/10^11 by norm_num)
    (fun t ht => ⟨_,can_ctx _,(hh t ht).2.2.2.1⟩) (mask grid2 false) he
  have ha := price_point s (fun t => ctx (a t)) h0
    (fun t ht => ⟨_,can_ctx _,(hh t ht).2.1⟩) (mask grid2 false) he
  have hd := price_point s (fun t => sub (d t)) (show (0:ℝ) ≤ 5/10^11 by norm_num)
    (fun t ht => ⟨_,can_sub _,(hh t ht).2.2.1⟩) (data grid2 false) he
  have hf := price_point s (fun t => sub ((a t).plug (d t))) (show (0:ℝ) ≤ 2-1/10^10 by norm_num)
    (fun t ht => ⟨_,can_sub _,(hh t ht).2.2.2.2⟩) (data grid2 false) he
  have ht : (2-1/10^13) * (volume s (Bits u) * log 2) ≤ total s := by
    rw [← bits_volume,mul_left_comm]; exact mul_le_mul_of_nonneg_left hsz (by positivity)
  have hv := volume_pos (Bits u) (show s.Nonempty from ⟨z,hz⟩)
  have hj := mul_le_mul_of_nonneg_right log_two_gt_d9.le hv.le
  have h := way_cost p hl hxy (C := fun t => cutM (c t)) (A := fun t => cutM (a t))
    (D := fun t => cutD (d t)) hp
  simp only [← cut_plug] at h
  unfold cutM cutD at h
  rcases h with h | h | h | h <;> linarith

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.trim_absurd
