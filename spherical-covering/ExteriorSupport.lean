module

public import ExteriorSupportCenter
public import ExteriorSupportFirst
public import ExteriorSupportSecond
public import ExteriorSupportThird

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.Support
open C16 Finset Real BernsteinCone

/-! The integer checks certify the actual `B` polynomial, before centring.
No sampling in the argument of B or in the two strip coordinates is used. -/

variable {s : Strip} {n i j k l : ℕ} {K x t u v : ℝ}

private lemma order_spec (s : Strip) : 0 < (row s).order ∧ degree s ≤ (row s).order := by
  cases s <;> decide

private lemma scale_pos : 0 < (Binary.scale : ℝ) := by unfold Binary.scale; positivity

private lemma cast_zsum (f : ℕ → ℤ) (m : ℕ) :
    (zsum f m : ℝ) = ∑ j ∈ range m, (f j : ℝ) := by
  induction m with
  | zero => simp [zsum]
  | succ m ih => rw [zsum,Int.cast_add,ih,sum_range_succ]

private lemma basis_exact (hl : l ≤ n) (k : ℕ) :
    (basis n k l : ℝ) / n.factorial = (k.choose l : ℝ) / n.choose l := by
  have hd : 0 < (n.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [basis,← Nat.choose_eq_fast_choose,div_eq_div_iff hf.ne' hd.ne']
  exact_mod_cast (show k.choose l*l.factorial*(n-l).factorial*n.choose l = k.choose l*n.factorial by
    rw [← Nat.choose_mul_factorial_mul_factorial hl]; ring)

private def control (s : Strip) (i j k : ℕ) : ℝ :=
  (contract s i j k : ℝ) / ((Binary.scale : ℝ)*(row s).order.factorial)

private lemma control_eq (s : Strip) (i j k : ℕ) :
    control s i j k = ∑ l ∈ range (degree s+1),
      ((coeff s i j l : ℝ) / Binary.scale) * ((k.choose l : ℝ) / (row s).order.choose l) := by
  rw [control,contract,cast_zsum,sum_div]
  refine sum_congr rfl fun l hl => ?_
  have h := (Nat.le_of_lt_succ (mem_range.mp hl)).trans (order_spec s).2
  rw [← basis_exact h,Int.cast_mul,Int.cast_natCast,div_mul_div_comm]

private lemma mean_sum {ι : Type} [Fintype ι] (w : Weights ι) (n : ℕ) (f : ι → ℕ → ℝ) :
    w.mean (fun a => ∑ i ∈ range n, f a i) = ∑ i ∈ range n, w.mean (fun a => f a i) := by
  simp only [Weights.mean,mul_sum]
  rw [sum_comm]

private lemma control_mean (hi : i < nr s) (hj : j < nt s) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (bernstein (row s).order x hx.1 hx.2).mean (fun k => control s i j k) =
    Diagonal.value (degree s) (fun l => (C16.weight s i j (3+2*degree s+l) : ℝ)) x := by
  simp only [control_eq]
  rw [mean_sum,Diagonal.value]
  refine sum_congr rfl fun l hl => ?_
  have hh := Nat.le_of_lt_succ (mem_range.mp hl)
  have hw := weight_dyadic hi hj (show 3+2*degree s+l < width s by unfold width;omega)
  rw [Weights.mean_mul,bernstein_monomial (hh.trans (order_spec s).2),hw,
    Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,coeff]

private lemma bounded (hk : k ≤ (row s).order) (i j : ℕ) :
    |control s i j k| ≤ (zsum (fun l => |coeff s i j l|) (degree s+1) : ℝ) / Binary.scale := by
  rw [control_eq,cast_zsum,sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  have hh := (Nat.le_of_lt_succ (mem_range.mp hl)).trans (order_spec s).2
  have hd : 0 < ((row s).order.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hh
  have hp : (k.choose l : ℝ) / (row s).order.choose l ≤ 1 := by
    rw [div_le_iff₀ hd,one_mul]
    exact_mod_cast Nat.choose_le_choose l hk
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k.choose l : ℝ)/(row s).order.choose l),
    abs_div,abs_of_pos scale_pos,Int.cast_abs]
  exact mul_le_of_le_one_right (by positivity) hp

def slope (s : Strip) (u : ℝ) := ((row s).slope+(row s).rise*u)/1000

def anchor (s : Strip) (u : ℝ) := ((row s).anchor+(row s).tilt*u)/1000

def intercept (s : Strip) := ((row s).intercept : ℝ)/1000

private def denom (s : Strip) := 2000000*((row s).order:ℝ)
private def norm (s : Strip) := denom s * Binary.scale * (row s).order.factorial

private lemma norm_pos (s : Strip) : 0 < norm s := by
  have := (order_spec s).1
  have := scale_pos
  have := Nat.factorial_pos (row s).order
  unfold norm denom
  positivity

private lemma term_eq (s : Strip) (i j k : ℕ) :
    (term s i j k : ℝ)/norm s = control s i j k + (correction (row s) i j k : ℝ)/denom s := by
  have := (order_spec s).1
  have := scale_pos
  have := Nat.factorial_pos (row s).order
  unfold norm term denom control
  push_cast
  field_simp

private lemma mode_bound (hk : k ≤ (row s).order) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (i j : ℕ) :
    (score s i j k : ℝ)/norm s - (penalty s i j : ℝ)/Binary.scale ≤
      (control s i j k + (correction (row s) i j k : ℝ)/denom s)*cheb u i*cheb v j := by
  have hm (a : ℝ) : -|a| ≤ a*cheb u i*cheb v j := by
    apply (neg_le_neg (show |a*cheb u i*cheb v j| ≤ |a| from ?_)).trans (neg_abs_le _)
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (cheb_bound hv j)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound hu i))
  by_cases h : i+j < keep s
  · rw [score,ite_eq_left h,penalty,ite_eq_left h,Int.cast_zero,zero_div,sub_zero,← term_eq,debit]
    split
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      simp [hi,hj,cheb]
    rw [Int.cast_neg,Int.cast_abs,neg_div]
    simpa only [abs_div,abs_of_pos (norm_pos s)] using hm ((term s i j k : ℝ)/norm s)
  have h₂ : 2 < i+j := lt_of_lt_of_le (show 2 < keep s by cases s <;> decide) (not_lt.mp h)
  have hz : correction (row s) i j k = 0 := by unfold correction;split_ifs <;> first | rfl | omega
  rw [score,ite_eq_right h,penalty,ite_eq_right h,hz,Int.cast_zero,zero_div,zero_sub,zero_div,add_zero]
  exact (neg_le_neg (bounded hk i j)).trans (hm _)

private def net (s : Strip) (u v : ℝ) (k : ℕ) :=
  ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
    control s i j k*cheb u i*cheb v j

private lemma plane_eval (s : Strip) (u v : ℝ) (k : ℕ) :
    ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
      (correction (row s) i j k : ℝ)/denom s*cheb u i*cheb v j =
      slope s u*(anchor s u-k/(row s).order)-intercept s := by
  have hj (i : ℕ) : (∑ j ∈ range (nt s),
      (correction (row s) i j k : ℝ)/denom s*cheb u i*cheb v j) =
      (correction (row s) i 0 k : ℝ)/denom s*cheb u i := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (show 0 < nt s by cases s <;> decide))]
    · simp [cheb]
    intro j _ hj
    simp [correction,hj]
  simp_rw [hj]
  rw [show nr s = 3+(nr s-3) by cases s <;> decide,sum_range_add]
  have hz (i : ℕ) : correction (row s) (3+i) 0 k = 0 := by
    unfold correction
    split_ifs <;> first | rfl | omega
  simp only [hz,Int.cast_zero,zero_div,zero_mul,sum_const_zero,add_zero]
  rw [sum_range_succ,sum_range_succ,sum_range_one]
  have hp := (order_spec s).1
  norm_num [correction,cheb,denom,slope,anchor,intercept]
  field_simp
  ring

private lemma net_bound (hc : test s = true) (hk : k ≤ (row s).order)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    intercept s - 1/1000 + slope s u*((k:ℝ)/(row s).order-anchor s u) ≤ net s u v k := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hc
  have hp : 1000*loss s ≤ (Binary.scale:ℤ) := of_decide_eq_true h₀
  have ha : 0 ≤ check s k := of_decide_eq_true
    (List.all_eq_true.mp h₁ k (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hl : (loss s : ℝ)/Binary.scale ≤ 1/1000 := by
    rw [div_le_div_iff₀ scale_pos (by norm_num : (0:ℝ)<1000),one_mul,mul_comm]
    exact_mod_cast hp
  have hb : (check s k : ℝ)/norm s - (loss s : ℝ)/Binary.scale ≤
      net s u v k + (slope s u*(anchor s u-k/(row s).order)-intercept s) := by
    rw [← plane_eval s u v k,check,loss,net]
    simp only [cast_zsum,sum_div,← sum_sub_distrib,← sum_add_distrib,← add_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mode_bound hk hu hv i j
  have hn := div_nonneg (show (0:ℝ) ≤ check s k by exact_mod_cast ha) (norm_pos s).le
  linarith only [hn,hl,hb]

private lemma net_mean (s : Strip) (x u v : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (bernstein (row s).order x hx.1 hx.2).mean (fun k => net s u v k) =
    ∑ i ∈ range (nr s), ∑ j ∈ range (nt s),
      Diagonal.value (degree s) (fun l => (C16.weight s i j (3+2*degree s+l) : ℝ)) x *
        cheb u i * cheb v j := by
  unfold net
  rw [mean_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mean_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← control_mean (mem_range.mp hi) (mem_range.mp hj) hx]
  simp only [Weights.mean,sum_mul,mul_assoc]

theorem verified (s : Strip) : test s = true := by
  cases s
  · exact verifiedFirst
  · exact verifiedSecond
  · exact verifiedThird

theorem minorant (hs : s.Covers n K) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    let u := xCoord s (√K)
    intercept s - 1/1000 + slope s u*(x-anchor s u) ≤ Diagonal.value (degree s) (B s n K) x := by
  let u := xCoord s (√K)
  let v := yCoord s (1/n)
  let w := bernstein (row s).order x hx.1 hx.2
  obtain ⟨hu,hv⟩ := coords hs
  have h := w.mean_mono (f := fun k => intercept s-1/1000 +
    slope s u*((k.val:ℝ)/(row s).order-anchor s u)) (g := fun k => net s u v k)
    (fun k => net_bound (verified s) (Nat.le_of_lt_succ k.isLt) hu hv)
  have hx' : w.mean (fun k => (k.val:ℝ)/(row s).order) = x := by
    simpa [w] using bernstein_monomial (show 1 ≤ (row s).order from (order_spec s).1) hx.1 hx.2
  rw [Weights.mean_add,Weights.mean_const,Weights.mean_mul,Weights.mean_sub,
    Weights.mean_const,hx',net_mean s x u v hx] at h
  change intercept s - 1/1000 + slope s u*(x-anchor s u) ≤ Diagonal.value (degree s)
    (fun l => field s (√K) (1/n) (3+2*degree s+l)) x
  rw [C16.polynomial]
  exact h

private theorem budget (s : Strip) (hn : 41 ≤ (n:ℝ)) (hu : |u| ≤ 1) :
    0 ≤ slope s u ∧ slope s u*s.b.slope*s.b.delta ≤
      (intercept s-1/1000-s.b.floor-0.005)*n*s.b.beta := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  cases s <;> norm_num [slope,intercept,row,Strip.b] <;> constructor <;> linarith

private theorem anchor_le (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) :
    anchor s (xCoord s (√K)) ≤ tangentRoot n K t := by
  refine le_trans ?_ (SupportCenter.lower hs ht ht₀ he)
  cases s <;> norm_num [anchor,row,SupportCenter.a,SupportCenter.b] <;> linarith

/-- The precise support clause of `FieldTest`, for the unshifted B. -/
theorem support (hs : s.Covers n K)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) :
    ∃ b₀ b₁ : ℝ, 0 ≤ b₁ ∧
      b₁*s.b.slope*s.b.delta ≤ (b₀-s.b.floor-0.005)*n*s.b.beta ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, b₀+b₁*(x-tangentRoot n K t) ≤
        Diagonal.value (degree s) (B s n K) x := by
  obtain ⟨hb,hbudget⟩ := budget s hs.1 (coords hs).1
  refine ⟨_,_,hb,hbudget,fun x hx => le_trans ?_ (minorant hs hx)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (anchor_le hs ht ht₀ he) _) hb)

end SphericalCovering.AngularLoss.Exterior.Support
