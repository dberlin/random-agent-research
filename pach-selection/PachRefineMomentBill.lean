module

public import PachRefineMomentPencil
public import PachRefineMomentMiddle

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {H B : Fin d → Mat d} {v : Fin d → Vec d} {w q z : Vec d}
  {E J I : Finset (Fin d)} {lam beta c G : ℝ}

def balancePrice (A : Mat d) (z : Vec d) := log A.det - ∑ i, log (z i)

def net (d e : ℕ) (G lam beta c : ℝ) :=
  G-2*lam*d-e+(d*beta)*(3*log lam)+d*log c

lemma same_slots {R L K : Finset (Fin d)} (count : R.card = L.card) (dis : Disjoint R K) :
    L.card+K.card ≤ d ∧ Disjoint L (topSlots d K.card) →
    (remnant L (topSlots d K.card)).card = (remnant R K).card := by
  rintro ⟨_,low⟩
  rw [remnant_card low,remnant_card dis,count,top_size ((card_le_univ K).trans_eq (Fintype.card_fin _))]

lemma reserve_size {R L K : Finset (Fin d)} (count : R.card = L.card) (dis : Disjoint R K) :
    L.card+K.card ≤ d := by
  rw [← count,← card_union_of_disjoint dis]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma Assets.bill (a : Assets H B v E I lam beta c G z w) (eq : q = rate lam E J I)
    (cut k : ℝ) (kn : 0 ≤ k) :
    let A := capital H B v q z
    let h := (a.positive eq).isHermitian
    let L := bottom h cut
    0 < A.det ∧ ∃ R : Finset (Fin d), R.card = L.card ∧ ∀ K ⊆ I, Disjoint R K →
      ∀ f : Vec d, (∀ i ∈ remnant L (topSlots d K.card), 0 < f i ∧ f i ≤ 1 ∧ f i ≤ sorted h i) →
      net d E.card G lam beta c + ((R \ J).card:ℝ)*(2*log lam+k) +
        (∑ i ∈ remnant R K, (toll c lam R q z i-log c)) +
        (∑ i ∈ remnant L (topSlots d K.card), log (f i)) - k*(tailLoad (coords h B) L J/c) ≤
      balancePrice A z := by
  intro A h L
  have D := coords_deficient h a.bp a.iso a.tr a.deficit
  obtain ⟨p,law⟩ := D.permutation a.cp
  have qp (i) : 0 < q i := by rw [eq]; exact (rate_bounds a.lp a.lu _ _ _ _).1
  have side := a.side eq
  have pos := Deficient.sorted_positive (z := fun i => q i^2*z i) h law a.cp
    (fun i => mul_pos (sq_pos_of_pos (qp i)) (a.clip.zp i)) side.1
  have det := log_spectrum h pos
  refine ⟨(exp_pos _).trans_eq det,?_⟩
  obtain ⟨R,res⟩ := reserve_exists D a.cp qp a.clip.zp (coords_cap h side.1) a.lp kn L J
  refine ⟨R,res.count,?_⟩
  intro K ki dis f hf
  have slot := slot_price h (kept_psd v a.clip.wp) side.2.2 ki (fun i _ => a.norm i)
    a.clip.wp (kept_sub v a.clip.wp K) a.pos a.lp cut (reserve_size res.count dis) f hf
  have bill := res.combine dis f slot
  have fee := a.clip.price a.cp a.cu a.lp a.lu a.sp a.su J I dis
  have low := bottom_toll a.lp a.lu a.cp a.clip.zp R E J I
  rw [← eq] at fee low
  have tr := (mul_le_mul_of_nonneg_left (kept_trace a.norm a.clip.wp) a.lp.le).trans (a.clip.cap a.lp)
  have mass : (R.card:ℝ)+K.card+(remnant R K).card = d := by
    rw [← Nat.cast_add,← card_union_of_disjoint dis,← Nat.cast_add,remnant,
      card_sdiff_of_subset (subset_univ _),card_univ,Nat.add_sub_of_le (card_le_univ (R ∪ K)),Fintype.card_fin]
  have logdet : log A.det = ∑ i, log (sorted h i) := by rw [← det,log_exp]
  rw [net,balancePrice,logdet,sum_sub_distrib (s := remnant R K),sum_const,nsmul_eq_mul]
  linarith only [bill,low,fee,tr,congrArg (fun t => t*log c) mass]

end PachSelection.Refine
