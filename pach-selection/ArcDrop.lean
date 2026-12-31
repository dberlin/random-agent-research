module

public import PachGramExtension

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Arc
open MeasureTheory Matrix Orthant Finset
variable {κ ν : Type} [Fintype κ] [Fintype ν]

def pair (u v : κ → ℝ) : Bool → κ → ℝ := fun b => if b then u else -v

def cut (u v : κ → ℝ) := mask univ (pair u v)

def drop (u v : κ → ℝ) := chance univ (pair u v)

lemma cut_eq (u v x : κ → ℝ) : cut u v x =
    (if 0 < u ⬝ᵥ x then 1 else 0) * (if v ⬝ᵥ x < 0 then 1 else 0) := by
  simp [cut,mask,pair,neg_dotProduct]

lemma transport {u v : κ → ℝ} {s t : ν → ℝ} (a : u ⬝ᵥ u = s ⬝ᵥ s)
    (b : v ⬝ᵥ v = t ⬝ᵥ t) (c : u ⬝ᵥ v = s ⬝ᵥ t) : drop u v = drop s t := by
  apply chance_congr
  funext i j
  have h : v ⬝ᵥ u = t ⬝ᵥ s := by rw [dotProduct_comm v,dotProduct_comm t,c]
  cases i <;> cases j <;> simp [gram,pair,neg_dotProduct,dotProduct_neg,a,b,c,h]

lemma antipodal {u : κ → ℝ} (h : u ≠ 0) : drop u (-u) = 1/2 := by
  have : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  have eq : drop u (-u) = drop (-u) u :=
    transport (by simp) (by simp) (by simp [dotProduct_neg,neg_dotProduct])
  have e : drop u (-u) + drop (-u) u = 1 := by
    have a : Integrable (cut u (-u)) (iid κ) := mask_integrable _ _
    have b : Integrable (cut (-u) u) (iid κ) := mask_integrable _ _
    change (∫ x, cut u (-u) x ∂iid κ) + (∫ x, cut (-u) u x ∂iid κ) = 1
    rw [← integral_add a b]
    calc
      _ = ∫ _ : κ → ℝ, (1:ℝ) ∂iid κ := by
        apply integral_congr_ae
        filter_upwards [row_nonzero_ae u h] with x hx
        rw [cut_eq,cut_eq,neg_dotProduct]
        rcases hx.lt_or_gt with l|l
        · simp [l,not_lt.mpr l.le]
        · simp [l,not_lt.mpr l.le]
      _ = 1 := by simp
  linarith

/-- In the order a,b,c, if equal endpoint signs force the middle sign,
    there is a drop from a to c exactly when one adjacent pair drops. -/
lemma cut_chain {a b c x : κ → ℝ}
    (ha : a ⬝ᵥ x ≠ 0) (hb : b ⬝ᵥ x ≠ 0) (hc : c ⬝ᵥ x ≠ 0)
    (hp : 0 < a ⬝ᵥ x → 0 < c ⬝ᵥ x → 0 < b ⬝ᵥ x)
    (hn : a ⬝ᵥ x < 0 → c ⬝ᵥ x < 0 → b ⬝ᵥ x < 0) :
    cut a c x = cut a b x + cut b c x := by
  rw [cut_eq,cut_eq,cut_eq]
  rcases ha.lt_or_gt with i|i <;> rcases hc.lt_or_gt with k|k
  · have j := hn i k
    simp [not_lt.mpr i.le,not_lt.mpr j.le]
  · simp [not_lt.mpr i.le,not_lt.mpr k.le]
  · rcases hb.lt_or_gt with j|j
    · simp [i,j,k,not_lt.mpr j.le]
    · simp [i,j,k,not_lt.mpr j.le]
  · have j := hp i k
    simp [not_lt.mpr k.le,not_lt.mpr j.le]

end PachSelection.Spherical.Arc
