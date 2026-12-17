import TreeModel
import TreeChannel

/-! Owner deficits and the marginal entropy cost of the flip channel. -/
noncomputable section
namespace RestrictionEnvelope.Tree
open Real Finset
open scoped Classical

private theorem log2_pos : 0 < log (2:ℝ) := log_pos (by norm_num)

private theorem log_four : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]

private theorem gap_bits : (1 - gap) * log 2 = 2 * log 2 - 3/4 * log 3 := by
  unfold gap binary logTwo
  rw [sub_sub_cancel, show (1:ℝ) - 1/4 = 3/4 by norm_num,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), log_one, log_four]
  have := log2_pos.ne'
  field_simp
  ring

theorem gap_pos : 0 < gap := by
  have h := log_lt_log (by norm_num : (0:ℝ) < 2^4) (by norm_num : (2:ℝ)^4 < 3^3)
  rw [log_pow, log_pow] at h
  push_cast at h
  apply pos_of_mul_pos_left _ log2_pos.le
  linarith only [gap_bits, h]

variable {Ω ι α β : Type} [Fintype Ω]

/-- On an owned fibre give the rare outcome code weight 1/4. -/
private theorem rare_cost {u v : ℝ} (hu : u ≤ (u+v)/4) :
    u * (-log (1/4)) + v * (-log (3/4)) ≤ (u+v) * ((1-gap) * log 2) := by
  rw [gap_bits, log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num),
    log_one, log_four]
  linarith only [mul_le_mul_of_nonneg_right hu (log_pos (by norm_num : (1:ℝ) < 3)).le]

private theorem bit_deficit (w : Ω → ℝ) (Y : Ω → β) (B : Ω → Bool)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    conditionalEntropy w B Y ≤ 1 - gap * ∑ x, if ∃ b : Bool,
      fibreMass w (fun u => (Y u, B u)) (Y x, b) / fibreMass w Y (Y x) ≤ 1/4
      then w x else 0 := by
  let m := fun y b => fibreMass w (fun u => (Y u, B u)) (y,b)
  let c := fibreMass w Y
  let own := fun y => ∃ b : Bool, m y b / c y ≤ 1/4
  let q := fun y b => if h : own y then (if b = h.choose then (1:ℝ)/4 else 3/4) else 1/2
  have pos (y b) : 0 < q y b := by unfold q; split_ifs <;> norm_num
  have norm (y) : ∑ b, q y b ≤ 1 := by
    rw [Fintype.sum_bool]
    unfold q
    by_cases h : own y
    · rw [dite_eq_left h,dite_eq_left h]
      cases h.choose <;> norm_num
    · rw [dite_eq_right h,dite_eq_right h]; norm_num
  have cost (y) : (∑ b, m y b * (-log (q y b))) ≤
      ∑ b, m y b * ((1 - if own y then gap else 0) * log 2) := by
    rw [← sum_mul,Fintype.sum_bool,Fintype.sum_bool]
    by_cases h : own y
    · have split : m y true + m y false = c y := by
        simpa only [Fintype.sum_bool] using mass_split w Y B y univ (fun _ => mem_univ _)
      have low : m y h.choose ≤ c y / 4 := by
        rcases (mass_nonneg hw Y y).eq_or_lt with e|e
        · have zero : c y = 0 := e.symm
          have ht : 0 ≤ m y true := mass_nonneg hw _ _
          have hf : 0 ≤ m y false := mass_nonneg hw _ _
          cases h.choose <;> linarith only [split,ht,hf,zero]
        · linarith only [(div_le_iff₀ (show 0 < c y from e)).mp h.choose_spec]
      unfold q
      rw [dite_eq_left h,dite_eq_left h,ite_eq_left h]
      cases e : h.choose with
      | true =>
        rw [e,← split] at low
        simpa using rare_cost low
      | false =>
        rw [e,← split, add_comm (m y true)] at low
        simpa [add_comm] using rare_cost low
    · simp [q,h,add_mul]
  have cover : ∀ x, B x ∈ (univ : Finset Bool) := fun _ => mem_univ _
  refine (gibbs_finite w B Y univ cover hw q (fun y b => (pos y b).le) norm
    (fun y b _ => pos y b)).trans ?_
  calc
    _ ≤ ∑ x, w x * (1 - if own (Y x) then gap else 0) := by
      rw [div_le_iff₀ log2_pos, sum_mul]
      simp_rw [mul_assoc]
      rw [by_fibres w Y B univ cover (fun y b => -log (q y b)),
        by_fibres w Y B univ cover (fun y _ => (1 - if own y then gap else 0) * log 2)]
      exact sum_le_sum fun y _ => cost y
    _ = 1 - gap * ∑ x, if own (Y x) then w x else 0 := by
      conv_rhs => lhs; rw [← hs]
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      by_cases h : own (Y x) <;> simp [h]
      ring

variable [DecidableEq ι] (w : Ω → ℝ) (X : Ω → ι → Bool) (L : Ω → α) (F : Finset ι)

private theorem volume_sum (J : Ω → Finset ι) (sub : ∀ x, J x ⊆ F) :
    volume w J = ∑ i ∈ F, ∑ x, if i ∈ J x then w x else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub x), sum_const, nsmul_eq_mul,
    mul_comm]

variable [Fintype ι]

omit [DecidableEq ι] in
private theorem word_le_bits (Y : Ω → β) (hw : ∀ x, 0 ≤ w x) :
    conditionalEntropy w X Y ≤ ∑ i, conditionalEntropy w (fun x => X x i) Y := by
  let B := fun i x => X x i
  have eq : conditionalEntropy w X Y = conditionalEntropy w (labelTuple B univ) Y :=
    conditionalEntropy_equiv w _ _ _ _ (by simp [labelTuple, B, funext_iff]) (by simp)
  rw [eq]
  exact conditionalEntropy_tuple_le_sum w B Y hw univ

private theorem live_eq_all : liveMarginals w X L F =
    ∑ i, conditionalEntropy w (fun x => X x i) (observation X L F) := by
  apply sum_subset (subset_univ F)
  intro i _ hi
  let Y := observation X L F
  have eq (x) : fibreMass w (fun u => (Y u,X u i)) (Y x,X x i) = fibreMass w Y (Y x) := by
    unfold fibreMass
    apply sum_congr rfl
    intro u _
    by_cases e : Y u = Y x
    · have same : X u i = X x i := by
        simpa [Y,observation,hi] using congrArg (fun y : α × (ι → Bool) => y.2 i) e
      simp [e,same]
    · simp [e]
  change conditionalEntropy w (fun x => X x i) Y = 0
  simp [conditionalEntropy,eq]

/-- The joint deficit pays for every owned live coordinate. -/
theorem owner_volume (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    gap * volume w (fun x => F.filter (Own w X L F x)) ≤
      (F.card:ℝ) - residualEntropy w X L F := by
  have joint : residualEntropy w X L F ≤ liveMarginals w X L F := by
    rw [live_eq_all]
    exact word_le_bits w X _ hw
  rw [le_sub_comm]
  refine joint.trans ?_
  rw [volume_sum w F _ (fun x => filter_subset _ _), mul_sum]
  conv_rhs => lhs; rw [← mul_one (F.card:ℝ), ← nsmul_eq_mul, ← sum_const]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  simp only [mem_filter,hi,true_and]
  refine (bit_deficit w (observation X L F) (fun x => X x i) hw hs).trans (le_of_eq ?_)
  congr 2
  apply sum_congr rfl
  intro x _
  split <;> rename_i h
  · exact (ite_eq_left (show Own w X L F x i from h)).symm
  · exact (ite_eq_right (show ¬ Own w X L F x i from h)).symm

private theorem positive_on_fibres (p : Ω → ℝ) (Y : Ω → β) (B : Ω → Bool)
    (q : β → Bool → ℝ) (h : ∀ x, 0 < p x → 0 < q (Y x) (B x))
    (y : β) (b : Bool) (hm : 0 < fibreMass p (fun x => (Y x,B x)) (y,b)) :
    0 < q y b := by
  by_contra hn
  apply hm.not_ge
  apply sum_nonpos
  intro x _
  split
  · rename_i he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact le_of_not_gt (mt (h x) hn)
  · exact le_rfl

variable (J : Ω → Finset ι) {γ : ℝ}

/-- Use the old bit posterior as a code for the new bit. On every actual
flip the old odds are at most three; zero-weight samples need no code. -/
private theorem bit_output_le (hw : ∀ x, 0 ≤ w x)
    (hnot : ∀ x, ∀ i ∈ J x, ¬ Own w X L F x i)
    (hg : 0 < γ) (hg' : γ < 1) (i : ι) :
    conditionalEntropy (outputLaw w X J γ) (fun z => z.2 i) (fun z => observation X L F z.1) ≤
      conditionalEntropy w (fun x => X x i) (observation X L F) +
      γ * (∑ x, if i ∈ J x then w x else 0) * logTwo 3 := by
  let Y := observation X L F
  let B := fun x => X x i
  let M := fun x => (Y x,B x)
  let q := fun y b => fibreMass w M (y,b) / fibreMass w Y y
  let p := outputLaw w X J γ
  have hp : ∀ z, 0 ≤ p z := outputLaw_nonneg w X J hw hg.le hg'.le
  have hq (y b) : 0 ≤ q y b := div_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)
  have norm (y) : ∑ b, q y b ≤ 1 := by
    unfold q M
    simp only [div_eq_mul_inv, ← sum_mul, mass_split w Y B y univ (fun _ => mem_univ _)]
    rw [← div_eq_mul_inv]
    by_cases e : fibreMass w Y y = 0
    · simp [e]
    · rw [div_self e]
  have old (x) (hx : 0 < w x) : 0 < q (Y x) (X x i) :=
    div_pos (hx.trans_le (atom_le_mass hw M x)) (hx.trans_le (atom_le_mass hw Y x))
  have atom (x) (y) (hz : 0 < p (x,y)) : 0 < w x := by
    rw [← outputLaw_sum w X J γ x]
    exact hz.trans_le (single_le_sum (f := fun t => p (x,t)) (fun _ _ => hp _) (mem_univ y))
  have lower (x) (y) (hz : 0 < p (x,y)) (hne : y i ≠ X x i) : 1/4 < q (Y x) (y i) := by
    have hi : i ∈ J x := by
      by_contra hn
      exact hne (agree_outside w X J hz.ne' i hn)
    exact lt_of_not_ge fun h => hnot x i hi ⟨y i,h⟩
  have supp (z : Ω × (ι → Bool)) (hz : 0 < p z) : 0 < q (Y z.1) (z.2 i) := by
    rcases z with ⟨x,y⟩
    change 0 < q (Y x) (y i)
    by_cases he : y i = X x i
    · rw [he]; exact old x (atom x y hz)
    · exact lt_trans (by norm_num) (lower x y hz he)
  have point (x : Ω) (y : ι → Bool) :
      p (x,y) * (-log (q (Y x) (y i))) ≤ p (x,y) * (-log (q (Y x) (X x i))) +
        (if y i ≠ X x i then p (x,y) else 0) * log 3 := by
    rcases (hp (x,y)).eq_or_lt with e|hz
    · simp [← e]
    by_cases he : y i = X x i
    · simp [he]
    rw [ite_eq_left he]
    have odds : q (Y x) (X x i) + q (Y x) (y i) ≤ 1 := by
      have h := norm (Y x)
      rw [Fintype.sum_bool] at h
      cases a : X x i <;> cases b : y i <;> first
        | exact h
        | exact (add_comm _ _).trans_le h
        | exact (he (b.trans a.symm)).elim
    have le := log_le_log (old x (atom x y hz))
      (show q (Y x) (X x i) ≤ 3 * q (Y x) (y i) by linarith only [odds,lower x y hz he])
    rw [log_mul (by norm_num) (supp (x,y) hz).ne'] at le
    linarith only [mul_le_mul_of_nonneg_left le hz.le]
  refine (gibbs_finite p (fun z => z.2 i) (fun z => Y z.1) univ (fun _ => mem_univ _)
    hp q hq norm (positive_on_fibres p _ _ q supp)).trans ?_
  change _ ≤ conditionalEntropy w B Y + _
  unfold conditionalEntropy logTwo
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ log2_pos.le
  rw [Fintype.sum_prod_type, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  refine (sum_le_sum (s := univ) (fun y _ => point x y)).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  unfold p
  rw [outputLaw_sum,outputLaw_flip]
  have base : w x * (-log (q (Y x) (X x i))) =
      w x * (log (fibreMass w Y (Y x)) - log (fibreMass w M (M x))) := by
    rcases (hw x).eq_or_lt with e|hx
    · simp [← e]
    change w x * (-log (fibreMass w M (M x) / fibreMass w Y (Y x))) = _
    rw [log_div (hx.trans_le (atom_le_mass hw M x)).ne'
      (hx.trans_le (atom_le_mass hw Y x)).ne',neg_sub]
  rw [base]
  by_cases hi : i ∈ J x <;> simp [hi,M,mul_comm (w x) γ]

/-- Conditional entropy of the entire output, given the *old* exterior and
label. Only unowned live bits can be flipped. -/
theorem output_entropy_le (hw : ∀ x, 0 ≤ w x) (sub : ∀ x, J x ⊆ F)
    (hnot : ∀ x, ∀ i ∈ J x, ¬ Own w X L F x i)
    (hg : 0 < γ) (hg' : γ < 1) :
    conditionalEntropy (outputLaw w X J γ) Prod.snd (fun z => observation X L F z.1) ≤
      liveMarginals w X L F + γ * volume w J * logTwo 3 := by
  refine (word_le_bits (outputLaw w X J γ) Prod.snd _
    (outputLaw_nonneg w X J hw hg.le hg'.le)).trans ?_
  rw [live_eq_all, volume_sum w univ J (fun x => (sub x).trans (subset_univ _)),
    mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i _ => bit_output_le w X L F J hw hnot hg hg' i

#print axioms output_entropy_le
#print axioms gap_pos
#print axioms owner_volume
end RestrictionEnvelope.Tree
