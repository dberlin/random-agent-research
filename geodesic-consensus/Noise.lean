module

public import TwoPoint
public import Projection

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] {s : Finset I} {t : ℝ} {i : I}

/-- Refresh a rate-t mask with independent fair bits. -/
def renew (s : Finset I) (t : ℝ) (X : Finset I) (g : Finset I → ℝ) :=
  toss s t fun R => toss R (1/2) fun Z => g ((X \ R) ∪ Z)

def joint (s : Finset I) (t : ℝ) (f g : Finset I → ℝ) :=
  toss s (1/2) fun X => f X * renew s t X g

private lemma renew_step (hi : i ∉ s) (t : ℝ) {X : Finset I} (hx : X ⊆ s) (g : Finset I → ℝ) :
    renew (insert i s) t X g = (1-t/2)*renew s t X g + (t/2)*renew s t X (fun Y => g (insert i Y)) ∧
    renew (insert i s) t (insert i X) g = (t/2)*renew s t X g + (1-t/2)*renew s t X (fun Y => g (insert i Y)) := by
  let a := fun R => toss R (1/2) fun Z => g ((X \ R) ∪ Z)
  let b := fun R => toss R (1/2) fun Z => g (insert i ((X \ R) ∪ Z))
  have refreshed (Y : Finset I) (e : Y.erase i = X) :
      toss s t (fun R => toss (insert i R) (1/2) fun Z => g ((Y \ insert i R) ∪ Z)) =
      (1/2)*toss s t a + (1/2)*toss s t b := by
    rw [← toss_mul,← toss_mul,← toss_add]
    apply toss_congr
    intro R hr
    rw [toss_insert (fun g => hi (hr g))]
    have er : Y \ insert i R = X \ R := by rw [← e]; ext; simp; tauto
    rw [er,show (1:ℝ)-1/2=1/2 by norm_num]
    simp only [a,b,union_insert]
  have retained : toss s t (fun R => toss R (1/2) fun Z => g ((insert i X \ R) ∪ Z)) = toss s t b := by
    apply toss_congr
    intro R hr
    have eq : insert i X \ R = insert i (X \ R) := by
      ext j
      by_cases h : j = i
      · simp [h,show i ∉ R from fun g => hi (hr g)]
      · simp [h]
    simp only [eq,insert_union,b]
  have ne : i ∉ X := fun g => hi (hx g)
  change renew _ _ _ _ = (1-t/2)*toss s t a + (t/2)*toss s t b ∧
    renew _ _ _ _ = (t/2)*toss s t a + (1-t/2)*toss s t b
  constructor
  · rw [renew,toss_insert hi,refreshed X (erase_eq_of_notMem ne)]
    unfold a; ring
  · rw [renew,toss_insert hi,refreshed _ (erase_insert ne),retained]; ring

lemma joint_step (hi : i ∉ s) (t : ℝ) (f g : Finset I → ℝ) :
    joint (insert i s) t f g =
      ((2-t)*(joint s t f g + joint s t (fun X => f (insert i X)) (fun Y => g (insert i Y))) +
        t*(joint s t f (fun Y => g (insert i Y)) + joint s t (fun X => f (insert i X)) g))/4 := by
  let f' := fun X => f (insert i X)
  let g' := fun Y => g (insert i Y)
  have zero : toss s (1/2) (fun X => f X * renew (insert i s) t X g) =
      (1-t/2)*joint s t f g + (t/2)*joint s t f g' := by
    unfold joint; rw [← toss_mul,← toss_mul,← toss_add]
    apply toss_congr
    intro X hx; rw [(renew_step hi t hx g).1]; unfold g'; ring
  have one : toss s (1/2) (fun X => f' X * renew (insert i s) t (insert i X) g) =
      (t/2)*joint s t f' g + (1-t/2)*joint s t f' g' := by
    unfold joint; rw [← toss_mul,← toss_mul,← toss_add]
    apply toss_congr
    intro X hx; rw [(renew_step hi t hx g).2]; unfold g'; ring
  rw [joint,toss_insert hi,zero,one]
  unfold f' g'; ring

omit [DecidableEq I] in
lemma toss_positive {f : Finset I → ℝ} (hf : ∀ X, 0 ≤ f X) : 0 ≤ toss s (1/2) f := by
  have h := toss_mono (s := s) (p := 1/2) (f := fun _ => 0) (g := f)
    (by constructor <;> norm_num) (fun X _ => hf X)
  rwa [toss_const] at h

/-- Small-set expansion for two not necessarily identical events. -/
theorem joint_bound (s : Finset I) (ht : t ∈ Set.Ico (0:ℝ) 1) (P Q : Finset I → Prop) :
    joint s t (fun X => bit (P X)) (fun Y => bit (Q Y)) ≤
      (toss s (1/2) (fun X => bit (P X)))^((2-t)⁻¹) * (toss s (1/2) (fun Y => bit (Q Y)))^((2-t)⁻¹) := by
  have hs : 2-t ∈ Set.Ioc (1:ℝ) 2 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  induction s using Finset.induction_on generalizing P Q with
  | empty =>
    have e : (2-t)⁻¹ ≠ 0 := by have := hs.1; positivity
    simp only [joint,renew,toss_empty,sdiff_empty,union_empty,bit]
    split <;> split <;> simp [Real.zero_rpow e]
  | @insert i s hi ih =>
    let P' := fun X => P (insert i X)
    let Q' := fun X => Q (insert i X)
    have pos (A : Finset I → Prop) : 0 ≤ toss s (1/2) (fun X => bit (A X)) := by
      apply toss_positive; intro X; unfold bit; split <;> norm_num
    have avg (A : Finset I → Prop) : toss (insert i s) (1/2) (fun X => bit (A X)) =
        (toss s (1/2) (fun X => bit (A X)) + toss s (1/2) (fun X => bit (A (insert i X))))/2 := by
      rw [toss_insert hi]; ring
    rw [joint_step hi,avg P,avg Q]
    have ab := mul_le_mul_of_nonneg_left (add_le_add (ih P Q) (ih P' Q')) (show 0 ≤ 2-t by linarith [hs.1])
    have cd := mul_le_mul_of_nonneg_left (add_le_add (ih P Q') (ih P' Q)) ht.1
    refine (div_le_div_of_nonneg_right (add_le_add ab cd) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    have two := two_point_cross (pos P) (pos P') (pos Q) (pos Q') hs
    rwa [show (2:ℝ)-(2-t)=t by ring] at two

/-- Independent fresh signs on R; exterior bits are kept. -/
def resample (x : Word I) (R Z : Finset I) : Word I := fun i => if i ∈ R then decide (i ∈ Z) else x i

/-- The sharp fixed-event exponent for actual Bernoulli masks and fair physical signs. -/
theorem noise_bound [Fintype I] (E : Set (Word I)) (ht : t ∈ Set.Ico (0:ℝ) 1) :
    fair (fun x => bit (x ∈ E) * toss univ t (fun R => toss R (1/2) fun Z => bit (resample x R Z ∈ E))) ≤
      (density E)^(2/(2-t)) := by
  let u : Word I := fun _ => true
  let P := fun X => realize u X ∈ E
  have eq := joint_bound univ ht P P
  rw [← sq,← Real.rpow_mul_natCast (toss_positive (by intro X; unfold bit; split <;> norm_num)),
    show (2-t)⁻¹*(↑(2:ℕ):ℝ)=2/(2-t) by norm_num; ring] at eq
  unfold density
  rw [← fair_mask u,← fair_mask u]
  refine le_trans (le_of_eq ?_) eq
  unfold joint
  apply toss_congr
  intro X _
  congr 1
  unfold renew
  apply toss_congr
  intro R _
  apply toss_congr
  intro Z hz
  have e : resample (realize u X) R Z = realize u ((X \ R) ∪ Z) := by
    funext i
    by_cases hi : i ∈ R
    · simp [resample,realize,u,hi]
    · simp [resample,realize,u,hi,show i ∉ Z from fun h => hi (hz h)]
  rw [e]

end
end GeodesicConsensus
