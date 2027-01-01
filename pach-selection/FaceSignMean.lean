module

public import FaceExchangeSelector

@[expose] public section
noncomputable section
namespace PachSelection.FairSigns
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Sample (ι : Type) := ι → Bool

def sign (w : Sample ι) (i : ι) : ℝ := if w i then 1 else -1

def mean (f : Sample ι → ℝ) := (∑ w, f w) / Fintype.card (Sample ι)

omit [Fintype ι] [DecidableEq ι] in
lemma choices (w : Sample ι) (i : ι) : sign w i = 1 ∨ sign w i = -1 := by
  unfold sign; split <;> simp

lemma mean_add (f g : Sample ι → ℝ) : mean (fun w => f w + g w) = mean f + mean g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

lemma mean_sub (f g : Sample ι → ℝ) : mean (fun w => f w - g w) = mean f - mean g := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

lemma mean_mul (c : ℝ) (f : Sample ι → ℝ) : mean (fun w => c * f w) = c * mean f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

lemma mean_div (f : Sample ι → ℝ) (c : ℝ) : mean (fun w => f w/c) = mean f/c := by
  rw [mean,mean,← sum_div,div_right_comm]

lemma mean_const (c : ℝ) : mean (ι := ι) (fun _ => c) = c := by
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

lemma mean_mono {f g : Sample ι → ℝ} (h : ∀ w, f w ≤ g w) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (by positivity)

lemma mean_sum (I : Finset ι) (f : Sample ι → ι → ℝ) :
    mean (fun w => ∑ i ∈ I, f w i) = ∑ i ∈ I, mean (fun w => f w i) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

def flip (i : ι) (w : Sample ι) : Sample ι := fun j => if j = i then !(w j) else w j

omit [Fintype ι] in
lemma flip_twice (i : ι) : Function.Involutive (flip i) := by
  intro w; funext j
  by_cases h : j = i <;> simp [flip,h]

omit [Fintype ι] in
lemma sign_flip (i : ι) (w : Sample ι) : sign (flip i w) i = -sign w i := by
  cases h : w i <;> simp [sign,flip,h]

/-- Pair each sign vector with the vector obtained by flipping one bit. -/
lemma mean_odd (i : ι) (f : Sample ι → ℝ) (h : ∀ w, f (flip i w) = -f w) : mean f = 0 := by
  let e : Equiv (Sample ι) (Sample ι) := ⟨flip i,flip i,flip_twice i,flip_twice i⟩
  have he : (∑ w, f (flip i w)) = ∑ w, f w := Equiv.sum_comp e f
  simp only [h,sum_neg_distrib] at he
  rw [mean,show (∑ w, f w) = 0 by linarith only [he],zero_div]

def lin (I : Finset ι) (a : ι → ℝ) (w : Sample ι) := ∑ i ∈ I, a i * sign w i

omit [Fintype ι] in
lemma lin_flip {I : Finset ι} {i : ι} (hi : i ∈ I) (a : ι → ℝ) (w : Sample ι) :
    lin I a (flip i w) = lin I a w - 2 * sign w i * a i := by
  have he : (∑ j ∈ I.erase i, a j * sign (flip i w) j) = ∑ j ∈ I.erase i, a j * sign w j := by
    exact sum_congr rfl fun j hj => by simp [sign,flip,ne_of_mem_erase hj]
  unfold lin
  rw [← sum_erase_add I (fun j => a j * sign (flip i w) j) hi,
    ← sum_erase_add I (fun j => a j * sign w j) hi,he,sign_flip]
  ring

lemma mean_sign_lin {I : Finset ι} {i : ι} (hi : i ∈ I) (a : ι → ℝ) :
    mean (fun w => sign w i * lin I a w) = a i := by
  have h := mean_odd i (fun w => sign w i * lin I a w - a i) (by
    intro w; rw [sign_flip,lin_flip hi]
    rcases choices w i with h | h <;> rw [h] <;> ring)
  rw [mean_sub,mean_const,sub_eq_zero] at h
  exact h

lemma mean_lin_expand (I : Finset ι) (a : ι → ℝ) (g : Sample ι → ℝ) :
    mean (fun w => lin I a w * g w) = ∑ i ∈ I, a i * mean (fun w => sign w i * g w) := by
  simp only [lin,sum_mul,mul_assoc,mean_sum,mean_mul]

lemma mean_lin_pair (I : Finset ι) (a b : ι → ℝ) :
    mean (fun w => lin I a w * lin I b w) = ∑ i ∈ I, a i * b i := by
  rw [mean_lin_expand]
  exact sum_congr rfl fun i hi => by rw [mean_sign_lin hi]

lemma mean_lin_sq (I : Finset ι) (a : ι → ℝ) :
    mean (fun w => lin I a w ^ 2) = ∑ i ∈ I, a i ^ 2 := by
  simp only [sq,mean_lin_pair]

end PachSelection.FairSigns
