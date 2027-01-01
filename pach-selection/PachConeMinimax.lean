module

public import PachSmoothColor
public import PachConeResponse

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Finset
variable {k : ℕ}
local notation "ι" => Fin (k+1)

lemma compactColor_nonempty (k : ℕ) : Nonempty (CompactColor k) :=
  ⟨smoothColor (fun _ : Unit => (0 : PachPoint k)) (fun _ => 1) (fun _ => zero_lt_one)
    (by simp) zero_lt_one⟩

/-- A positive fraction below the minimax value works for every indexed
finite input, with arbitrary positive probability weights. Smooth before
choosing a family, but take the limit only after recovering the indices. -/
theorem weighted_below_coneMinimax {c : ℝ} (hc : 0 < c) (h : c < coneMinimax k) :
    WeightedGuarantees k c := by
  classical
  intro η _ _ P hp hs x
  apply limit_indexed_selection P x hc
  intro ε hε
  let C (i : ι) := smoothColor (x i) (P i) (hp i) (hs i) hε
  have hlt : c < ⨆ D : ConeFamily k, D.payoff C := h.trans_le (coneMinimax_le C)
  let : Nonempty (ConeFamily k) := ⟨ConeFamily.standard k⟩
  obtain ⟨D,hD⟩ := exists_lt_of_lt_ciSup hlt
  choose T hm hhit using fun i => smooth_capture (x i) (P i) (hp i) (hs i) hε (D.cone i)
  exact ⟨T,D.cone,D.p,fun i => (hD.le.trans (D.payoff_le C i)).trans (hm i),hhit,D.rainbow⟩

lemma coneMinimax_le_selectionConstant (k : ℕ) : coneMinimax k ≤ selectionConstant k := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  have hpos := (selectionConstant_mem k).1.trans_lt hc
  exact hc.not_ge ((weighted_below_coneMinimax hpos hc').guarantees.le_selectionConstant)

/-- Paper, “A formulation for arbitrary color laws.” The outer infimum is
over independent choices of compactly supported absolutely continuous
probability laws. The inner supremum ranges over a common apex and one
labeled nondegenerate auxiliary simplex. No attainment is assumed. -/
theorem translated_cone_minimax (hk : 0 < k) : selectionConstant k = coneMinimax k := by
  let : Nonempty (CompactColor k) := compactColor_nonempty k
  exact le_antisymm (le_ciInf (fun C => selectionConstant_le_response hk C))
    (coneMinimax_le_selectionConstant k)

end PachSelection
