module

public import LiftPacking
public import SmallAccuracy

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset ProductLaw
open scoped Classical
variable {I B D : Type} [Fintype I] [Fintype B] [Fintype D]

def degreeAt (f : Promise (Cube I)) (η : ℝ) := SmallError.cost (ordinary I) f ((1-η)/2)

def loss (α η : ℝ) := (α-η)/(1+η)

lemma truncate (c : Finset I → ℝ) (r : ℕ) : ∃ p,
    Deg (ordinary I).coord (r-1) p ∧ (r=0 → ∀ z, p z = 0) ∧
    ∀ z, |(∑ s, c s * walsh s z) - p z| ≤ ∑ s ∈ high I r, |c s| := by
  let l := univ.filter fun s : Finset I => ¬r ≤ s.card
  refine ⟨fun z => ∑ s ∈ l, c s * walsh s z,Deg.sum l _ (fun s hs => ?_),?_,?_⟩
  · have small := (mem_filter.mp hs).2
    exact ((Deg.prod s (fun i => bit i) (fun i _ => Deg.var (x:=(ordinary I).coord) i)).smul
      (c s)).mono (by omega)
  · intro e z
    simp [l,e]
  · intro z
    have h := sum_filter_add_sum_filter_not univ (fun s : Finset I => r ≤ s.card)
      (fun s => c s * walsh s z)
    rw [← h,add_sub_cancel_right]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun s _ => by rw [abs_mul,abs_walsh,mul_one])

lemma necessary {f : Promise (Cube I)} {α η : ℝ} (hη : 0 < η) (hf : ∃ z b, f z = some b)
    (c : Finset I → ℝ) (u : ∀ z, |∑ s, c s * walsh s z| ≤ 1)
    (l : ∀ z b, f z = some b → α ≤ sgn b * ∑ s, c s * walsh s z) :
    loss α η ≤ ∑ s ∈ high I (degreeAt f η), |c s| := by
  let r := degreeAt f η
  let e := ∑ s ∈ high I r, |c s|
  have he : 0 ≤ e := sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0 < 1+e := by linarith
  obtain ⟨p,dp,empty,err⟩ := truncate c r
  by_contra! low
  have price : η*(1+e) ≤ α-e := by
    change e < (α-η)/(1+η) at low
    rw [lt_div_iff₀ (by linarith)] at low
    linarith
  have bound (z) : |p z/(1+e)| ≤ 1 := by
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul,abs_le]
    have a := abs_le.mp (u z)
    have b := abs_le.mp (err z)
    unfold e
    constructor <;> linarith
  have margin (z b) (hit : f z = some b) : η ≤ sgn b * (p z/(1+e)) := by
    rw [← mul_div_assoc,le_div_iff₀ pos]
    have a := abs_le.mp (err z)
    have h := l z b hit
    unfold e at price
    cases b <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at h ⊢ <;>
      linarith
  by_cases hr : r = 0
  · obtain ⟨z,b,h⟩ := hf
    have a := margin z b h
    rw [empty hr z,zero_div,mul_zero] at a
    exact hη.not_ge a
  have impossible : r ≤ r-1 := by
    conv_lhs =>
      unfold r degreeAt SmallError.cost
      rw [show 1-2*((1-η)/2) = η by ring]
    exact Nat.sInf_le ⟨_,dp.div (1+e),bound,margin⟩
  omega

lemma address_lower {f : Promise (Cube I)} {α η : ℝ} (hη : 0 < η) (hf : ∃ z b, f z = some b)
    {R : Matrix (Alice I B) (Bob I B) ℝ} {U : D → Alice I B → ℝ} {W : D → Bob I B → ℝ}
    (v : Valid f α R) (h : Factors R U W) (a : I → B) :
    loss α η ≤ ∑ s ∈ high I (degreeAt f η), |coeff U W a s| := by
  apply necessary hη hf
  · intro z
    rw [← expansion h a z]
    have u := norm_unifAvg_le (fun x => R x (a,signs a z x))
    simp only [Real.norm_eq_abs] at u
    exact u.trans ((unifAvg_mono fun x => v.1 x (a,signs a z x)).trans_eq (unifAvg_const 1))
  · intro z b hb
    rw [← expansion h a z,← unifAvg_mul_left]
    exact (unifAvg_const (I:=I × B) α).symm.le.trans
      (unifAvg_mono fun x => v.2 x (a,signs a z x) b (by rwa [forced]))

end PartialComposition.Pattern
