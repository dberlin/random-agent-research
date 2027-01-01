module

public import PachRefineMomentBill
public import PachRefineMomentAdmit

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {H B T M : Fin d → Mat d} {v : Fin d → Vec d} {w q z : Vec d}
  {E J I : Finset (Fin d)} {lam beta c G τ δ r budget : ℝ}

lemma missing_count (R I : Finset (Fin d)) : (remnant R (I \ R)).card ≤ d-I.card := by
  have sub : remnant R (I \ R) ⊆ Iᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro h
    apply (mem_sdiff.mp hi).2
    by_cases ir : i ∈ R
    · exact mem_union_left _ ir
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,ir⟩)
  have le := card_le_card sub
  rwa [card_compl,Fintype.card_fin] at le

lemma Assets.low (a : Assets H B v E I lam beta c G z w) (eq : q = rate lam E J I)
    (hd : 0 < d) (tp : 0 < τ) (tu : τ ≤ 1) (ridge_le : δ^2 ≤ τ)
    (clip : ∀ i, Clip (ridge (H i) δ) (T i) (M i) τ)
    (stop : stopped B T budget r J)
    (room : d*log (4*τ)+∑ i, Refine.deficit τ (lam^2) (z i) ≤ budget) :
    let A := capital H B v q z
    0 < A.det ∧ net d E.card G lam beta c + (d-I.card:ℕ)*(5*log lam+log τ)+
      2*log lam*(r/c) ≤ balancePrice A z := by
  intro A
  let ha := a.positive eq
  let h := ha.isHermitian
  let t := (lam^2)^2*τ
  let L := bottom h t
  have lp := a.lp
  have ln := log_nonpos lp.le a.lu
  have neg := log_nonpos tp.le tu
  have kp : 0 ≤ -(2*log lam) := by linarith only [ln]
  have gp := sq_pos_of_pos lp
  have cap := bottom_admissible hd gp tp ridge_le clip a.hp a.clip.zp ha (a.side eq).2.1 room
  have tail : tailLoad (coords h B) L J ≤ r := by
    change tailLoad (coords ha.isHermitian B) (bottom ha.isHermitian t) J ≤ r
    rw [tail_eq ha]
    exact stop _ cap
  obtain ⟨pos,R,count,bill⟩ := a.bill eq t _ kp
  refine ⟨pos,?_⟩
  let K := I \ R
  have dis : Disjoint R K := disjoint_left.mpr fun _ hr hk => (mem_sdiff.mp hk).2 hr
  let S := remnant R K
  let U := remnant L (topSlots d K.card)
  have size := reserve_size count dis
  have nc : U.card = S.card := same_slots count dis ⟨size,top_clear h t size⟩
  have floor (i) (hi : i ∈ U) : 0 < t ∧ t ≤ 1 ∧ t ≤ sorted h i := by
    refine ⟨by unfold t; positivity,?_,?_⟩
    · exact (mul_le_of_le_one_right (sq_nonneg _) tu).trans
        (pow_le_one₀ gp.le (pow_le_one₀ lp.le a.lu))
    exact le_of_not_gt fun lt => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt⟩))
  have paid := bill K sdiff_subset dis (fun _ => t) floor
  have pay := missing_toll lp a.cp a.clip.zp R E J I
  rw [← eq] at pay
  have tax : (S.card:ℝ)*log lam ≤ ∑ i ∈ S, (toll c lam R q z i-log c) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (S.card:ℝ)*(log c+log lam) ≤ ∑ i ∈ S, toll c lam R q z i at pay
    linarith only [pay]
  have slots : ∑ _i ∈ U, log t = (S.card:ℝ)*(4*log lam+log τ) := by
    rw [sum_const,nsmul_eq_mul,nc,show t = (lam^2)^2*τ from rfl,
      log_mul (sq_pos_of_pos gp).ne' tp.ne',log_pow,log_pow]
    push_cast; ring
  have tailpay := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right tail a.cp.le) kp
  have cnt : (S.card:ℝ) ≤ ((d-I.card:ℕ):ℝ) := Nat.cast_le.mpr (missing_count R I)
  have cmp := mul_le_mul_of_nonpos_right cnt (by linarith only [ln,neg] : 5*log lam+log τ ≤ 0)
  change net d E.card G lam beta c + _ + (∑ i ∈ S, (toll c lam R q z i-log c)) +
      (∑ _i ∈ U, log t) - -(2*log lam)*(tailLoad (coords h B) L J/c) ≤ balancePrice A z at paid
  linarith only [tax,slots,paid,tailpay,cmp]

end PachSelection.Refine
