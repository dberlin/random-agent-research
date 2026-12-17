module
public import ThresholdTail
import Mathlib.Topology.Order.IntermediateValue
@[expose] public section

open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {n : ℕ}

def normCost (w : Weight n) (s : Finset (Fin n)) := ∑ i ∈ s, (clip 1 (w i))^2

def Scaled (w : Weight n) (m : ℝ) := normCost w univ ≤ m^2 ∧
  (m^2 ≤ normCost w univ ∨ ∀ i, w i ≠ 0 → 1 ≤ |w i|)

theorem exists_scale (w : Weight n) (m : ℝ) (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ Scaled (fun i => a*w i) m := by
  let f := fun a : ℝ => normCost (fun i => a*w i) univ
  let a := 1 + ∑ i, (|w i|)⁻¹
  have ha : 0 < a := by unfold a; positivity
  by_cases h : f a ≤ m^2
  · refine ⟨a,ha,h,Or.inr ?_⟩
    intro i hi
    have hw : 0 < |w i| := abs_pos.mpr (right_ne_zero_of_mul hi)
    rw [abs_mul,abs_of_pos ha,← div_le_iff₀ hw,one_div]
    exact le_trans (single_le_sum (s:=univ) (f:=fun i => |w i|⁻¹) (fun _ _ => by positivity) (mem_univ i))
      (le_add_of_nonneg_left zero_le_one)
  have h0 : f 0 = 0 := by simp [f,normCost,clip]
  have hc : Continuous f := by unfold f normCost clip; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc ha.le hc.continuousOn
    (show m^2 ∈ Set.Icc (f 0) (f a) from ⟨h0.le.trans (sq_nonneg _),le_of_not_ge h⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,he.le,Or.inl he.ge⟩
  rintro rfl; nlinarith

def cut (w : Weight n) (s : Finset (Fin n)) : Weight n := fun i => if i ∈ s then w i else 0

theorem lin_cut (w : Weight n) (s : Finset (Fin n)) (x : Word n) :
    lin (cut w s) x = ∑ i ∈ s, w i * SharedSummaries.sign (x i) := by
  simp [lin,cut,ite_mul]

theorem tiny {w : Weight n} {s : Finset (Fin n)} (h : normCost w s < 1) :
    variance (cut w s) ≤ 1 ∧ ∀ i ∈ s, |w i| < 1 := by
  have hh (i) (hi : i ∈ s) : |w i| < 1 := by
    have hc := (single_le_sum (f:=fun i => (clip 1 (w i))^2) (fun _ _ => sq_nonneg _) hi).trans_lt h
    by_contra! hn
    rcases le_abs.mp hn with hp|hp
    · rw [clip,min_eq_right hp,max_eq_right (by norm_num)] at hc; norm_num at hc
    · rw [clip,min_eq_left (by linarith),max_eq_left (by linarith)] at hc; norm_num at hc
  refine ⟨?_,hh⟩
  apply le_trans _ h.le
  simp [variance,cut,ite_pow]
  apply le_of_eq; apply sum_congr rfl; intro i hi
  obtain ⟨a,b⟩ := abs_lt.mp (hh i hi)
  rw [clip,min_eq_left b.le,max_eq_right a.le]

structure Form (n : ℕ) where
  w : Weight n
  θ : ℝ

def threshold (a : ℝ) : Bit := if 0 ≤ a then 0 else 1

def Form.eval (a : Form n) (x : Word n) := threshold (lin a.w x - a.θ)

theorem scale_form (a : Form n) (m : ℝ) (hm : 0 < m) :
    ∃ b : Form n, Scaled b.w m ∧ b.eval = a.eval ∧ ∀ i, a.w i = 0 → b.w i = 0 := by
  obtain ⟨r,hr,he⟩ := exists_scale a.w m hm
  refine ⟨⟨fun i => r*a.w i,r*a.θ⟩,he,?_,fun i hi => by simp [hi]⟩
  funext x
  simp only [Form.eval,lin,mul_assoc,← mul_sum,← mul_sub,threshold,mul_nonneg_iff_of_pos_left hr]
  split <;> simp_all only [ite_true,ite_false]

def rare (m t : ℝ) (a : Form n) (x : Word n) :=
  flag (m^2 ≤ normCost a.w univ ∧ |lin a.w x - a.θ| ≤ 2*t)

theorem rare_mean (a : Form n) {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    av (rare m t a) ≤ 2*(2*t+1)/m := by
  unfold rare
  by_cases h : m^2 ≤ normCost a.w univ
  · simpa [rare,h] using small_ball a.w a.θ (2*t) m (by positivity) hm h
  simp [h,flag]; positivity

theorem rare_reads (a : Form n) (m t : ℝ) (s : Finset (Fin n)) (h : ∀ i, i ∉ s → a.w i = 0) :
    Reads s (rare m t a) := by
  intro i hi x
  simp [rare,lin_sw,h i hi]

def residual (a : Form n) (s : Finset (Fin n)) (x : Word n) :=
  lin a.w x - a.θ - lin (cut a.w s) x

def unstable (t : ℝ) (a : Form n) (s : Finset (Fin n)) (x : Word n) :=
  1 ≤ normCost a.w s ∨ ((∃ i ∈ s, a.w i ≠ 0) ∧ |residual a s x| ≤ t)

theorem approx_correct (t : ℝ) (a : Form n) (s : Finset (Fin n)) (x : Word n)
    (h : |lin (cut a.w s) x| < t) (hs : ¬ unstable t a s x) :
    a.eval x = threshold (residual a s x) := by
  have e := abs_lt.mp h
  by_cases hn : ∃ i ∈ s, a.w i ≠ 0
  · have he : t < |residual a s x| := lt_of_not_ge fun he => hs (Or.inr ⟨hn,he⟩)
    unfold Form.eval threshold
    unfold residual at he ⊢
    rcases lt_abs.mp he with he|he <;> split_ifs <;> first | rfl | linarith
  push Not at hn
  have h0 : lin (cut a.w s) x = 0 := by rw [lin_cut]; exact sum_eq_zero fun i hi => by simp [hn i hi]
  simp [Form.eval,residual,h0]

theorem unstable_charge {m t : ℝ} (a : Form n) (s : Finset (Fin n)) (x : Word n)
    (hs : Scaled a.w m) (h : |lin (cut a.w s) x| < t)
    (hu : unstable t a s x) : 1 ≤ normCost a.w s ∨ rare m t a x = 1 := by
  by_cases he : 1 ≤ normCost a.w s
  · exact .inl he
  obtain ⟨⟨i,hi,hi'⟩,hz⟩ := hu.resolve_left he
  have hm := hs.2.resolve_right fun bad => (tiny (lt_of_not_ge he)).2 i hi |>.not_ge (bad i hi')
  have ht : |lin a.w x - a.θ| ≤ 2*t := by
    unfold residual at hz
    rw [abs_le] at hz ⊢; rw [abs_lt] at h; constructor <;> linarith
  right; simp [rare,flag,hm,ht]

#print axioms rare_mean
#print axioms approx_correct
#print axioms unstable_charge
end AlignedCells
