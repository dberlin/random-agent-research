module

public import PachRefineMomentLow

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {H B : Fin d → Mat d} {v : Fin d → Vec d} {w q z : Vec d}
  {E J I : Finset (Fin d)} {lam beta c G τ x l : ℝ}

lemma strong_loss (lp : 0 < lam) (tp : 0 < τ) (tu : τ ≤ 1) (z : Vec d) (R I : Finset (Fin d)) :
    (∑ i, deficit τ (lam^2) (z i)) ≤ (R.card:ℝ)*(-log τ)+
      ∑ i ∈ remnant R (strong lam z R I), deficit τ (lam^2) (z i) := by
  let K := strong lam z R I
  have dis : Disjoint R K := disjoint_left.mpr fun _ hr hk => (mem_sdiff.mp (mem_filter.mp hk).1).2 hr
  have ge := sq_pos_of_pos lp
  have zero : ∑ i ∈ K, deficit τ (lam^2) (z i) = 0 :=
    sum_eq_zero fun i hi => deficit_large tu ge (mem_filter.mp hi).2
  have pay := sum_le_sum (s := R) fun i _ => (deficit_bounds tp tu (lam^2) (z i)).2
  rw [sum_const,nsmul_eq_mul] at pay
  rw [sum_three R K dis,zero,add_zero]
  exact add_le_add pay le_rfl

lemma Assets.high (a : Assets H B v E I lam beta c G z w) (eq : q = rate lam E J I)
    (xp : 0 ≤ x) (tp : 0 < τ) (tu : τ ≤ 1)
    (cost : 0 ≤ 1.5*x+2*log lam+log τ)
    (amount : 2*l*d*x+6*d ≤ ∑ i, Refine.deficit τ (lam^2) (z i))
    (base : ∀ {A : Mat d} (h : A.IsHermitian),
      -2*l*d*x-4*d ≤ ∑ j, log (min 1 (meanDiag h H Eᶜ w j+exp (-x)^2))) :
    let A := capital H B v q z
    0 < A.det ∧ net d E.card G lam beta c + (d-I.card:ℕ)*(3*log lam) ≤ balancePrice A z := by
  intro A
  let h := (a.positive eq).isHermitian
  let t := lam^2*exp (-1.5*x)
  let L := bottom h t
  have lp := a.lp
  have gp := sq_pos_of_pos lp
  have ln := log_nonpos lp.le a.lu
  obtain ⟨pos,R,count,bill⟩ := a.bill eq t 0 le_rfl
  change R.card = L.card at count
  refine ⟨pos,?_⟩
  let K := strong lam z R I
  have ki : K ⊆ I := fun _ hk => (mem_sdiff.mp (mem_filter.mp hk).1).1
  have dis : Disjoint R K := disjoint_left.mpr fun _ hr hk => (mem_sdiff.mp (mem_filter.mp hk).1).2 hr
  let U := remnant L (topSlots d K.card)
  let S := remnant R K
  have size := reserve_size count dis
  have nc : U.card = S.card := same_slots count dis ⟨size,top_clear h t size⟩
  have high (i) (hi : i ∈ U) : t ≤ sorted h i :=
    le_of_not_gt fun lt => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt⟩))
  let f i := min (lam^2) (sorted h i)
  have floor (i) (hi : i ∈ U) : 0 < f i ∧ f i ≤ 1 ∧ f i ≤ sorted h i :=
    ⟨lt_min gp ((mul_pos gp (exp_pos _)).trans_le (high i hi)),
      (min_le_left _ _).trans (pow_le_one₀ lp.le a.lu),min_le_right _ _⟩
  have paid := bill K ki dis f floor
  have nn (i) : 0 ≤ meanDiag h H Eᶜ w i := sum_nonneg fun j _ =>
    mul_nonneg (coords_nn h a.hp i j) (a.clip.wp j).le
  have cap := meanDiag_cap h a.hp gp Eᶜ a.clip.zp a.clip.le (a.side eq).2.1
  have mid := middle_cost gp xp nn cap (base h) L U (fun _ hi => (mem_filter.mp hi).2) high
  change (U.card:ℝ)*log (lam^2)-2*l*d*x-6*d+1.5*L.card*x ≤ ∑ i ∈ U, log (f i) at mid
  rw [nc,← count] at mid
  have outer := outside_price lp a.lu a.cp a.cu a.clip.zp tu R E J I
  have out : (∑ i ∈ S, Refine.deficit τ (lam^2) (z i))+(d-I.card:ℕ)*(3*log lam) ≤
      (∑ i ∈ S, (toll c lam R q z i-log c))+S.card*log (lam^2) := by
    rw [eq,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (S.card:ℝ)*log c+(∑ i ∈ S, Refine.deficit τ (lam^2) (z i))+(d-I.card:ℕ)*(3*log lam) ≤
      (∑ i ∈ S, toll c lam R (rate lam E J I) z i)+S.card*log (lam^2) at outer
    linarith only [outer]
  have debt := amount.trans (strong_loss lp tp tu z R I)
  change 2*l*d*x+6*d ≤ R.card*(-log τ)+∑ i ∈ S, Refine.deficit τ (lam^2) (z i) at debt
  have count' : ((R \ J).card:ℝ) ≤ R.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  simp only [zero_mul,sub_zero,add_zero] at paid
  change net d E.card G lam beta c + ((R \ J).card:ℝ)*(2*log lam) +
    (∑ i ∈ S, (toll c lam R q z i-log c))+(∑ i ∈ U, log (f i)) ≤ balancePrice A z at paid
  linarith only [paid,out,mid,debt,mul_le_mul_of_nonpos_right count' ln,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R.card) cost]

end PachSelection.Refine
