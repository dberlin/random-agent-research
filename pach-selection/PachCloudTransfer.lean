module

public import PachCloud
public import PachBorelRate

@[expose] public section
noncomputable section
namespace PachSelection
open Finset
variable {k : ℕ} {b c : ℝ}

theorem Guarantees.weighted_below (h : Guarantees k c) (hk : 0 < k) (hb : 0 < b) (hbc : b < c) :
    WeightedGuarantees k b := by
  classical
  intro η _ _ P hp hs x
  let M := ∑ i, Fintype.card (η i)
  have hm (i : Fin (k+1)) : Fintype.card (η i) ≤ M :=
    single_le_sum (f := fun j => Fintype.card (η j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨n,hn⟩ := exists_nat_gt (b*M/(c-b))
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (by positivity) (sub_nonneg.mpr hbc.le)) hn
  have hnum := (div_lt_iff₀ (sub_pos.mpr hbc)).mp hn
  apply limit_indexed_selection P x hb
  intro ε hε
  choose X hX hround using fun i => rounded_cloud hk (x i) (P i) (hp i) (hs i) hε n M (hm i)
  obtain ⟨Y,p,hY,hp'⟩ := h n (by exact_mod_cast hn') X hX
  choose T hcard hhit using fun i => hround i (Y i) (hY i).1
  refine ⟨T,fun i => (Y i : Set (PachPoint k)),p,?_,hhit,hp'⟩
  intro i
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+M by positivity)
  linarith only [hnum,(hY i).2,hcard i]

/-- The lower side of the minimax identity needs no atomlessness until
we pass from selected closed sets to full-dimensional inscribed hulls. -/
theorem measure_guarantees_below (hk : 0 < k) (hb : 0 < b) (h : b < selectionConstant k) :
    MeasureGuarantees k b := by
  obtain ⟨c,hc,hbc⟩ := exists_lt_of_lt_csSup (s := {r | Guarantees k r}) ⟨0,guarantees_zero k⟩ h
  exact (Guarantees.weighted_below hc hk hb hbc).measures hb

end PachSelection
