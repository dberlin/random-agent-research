module

public import LegalAlphabet
public import LegalRecovery

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.LegalProduct
open Spectral Finset
open scoped Classical
variable {I J Ω : Type} [Fintype I] [Fintype Ω] {r D n : ℕ} {x : J → Ω → ℝ} {g : Promise Ω}

lemma error (P : Pair x g r) (p : (I → Ω) → ℝ) (z : Cube I) (w : Bool)
    (good : ∀ y : I → Ω, (∀ i, g (y i) = some (z i)) → |p y - sgn w| ≤ 1/2) :
    |average P p z - sgn w| ≤ 1/2 := by
  let a := fun y : I → Ω => ∏ i, P.selected (z i) (y i)
  have pos (y) : 0 ≤ a y := prod_nonneg fun i _ => by unfold Pair.selected; split <;> exact sq_nonneg _
  have total : ∑ y, a y = 1 := by
    unfold a
    rw [← Fintype.prod_sum (fun i v => P.selected (z i) v)]
    exact prod_eq_one fun i _ => P.selected_total _
  have identity : average P p z - sgn w = ∑ y, (p y - sgn w)*a y := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,total,mul_one]
    rfl
  rw [identity]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ y, 1/2 * a y := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_of_nonneg (pos y)]
      by_cases h : ∀ i, g (y i) = some (z i)
      · exact mul_le_mul_of_nonneg_right (good y h) (pos y)
      push Not at h
      obtain ⟨i,hi⟩ := h
      have e : a y = 0 := prod_eq_zero (mem_univ i) (P.selected_support _ _ hi)
      rw [e,mul_zero,mul_zero]
    _ = _ := by rw [← mul_sum,total,mul_one]

lemma normalize {q : ℝ} {w : Bool} (h : |q - sgn w| ≤ 17/32) :
    |3/5*q| ≤ 1 ∧ 1/4 ≤ sgn w*(3/5*q) := by
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,abs_le] at h ⊢ <;>
    refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

variable [Fintype J]

/-- Only the restriction of the composition polynomial to tuples of
    legal symbols is ever evolved. Totality supplies the missing bound
    precisely on that product, without extending the promise. -/
theorem at_scale {f : Promise (Cube I)} (total : ∀ z, ∃ w, f z = some w)
    {u : Promise (Cube J)} (P : Pair (code u).coord (symbol u) r)
    {p : (I → Cube J) → ℝ} (hp : Close (blocks fun _ : I => J) (composition f fun _ => u) (1/3) D p)
    (hn : 0 < n) (hr : 16384*n ≤ r) : udeg (ordinary I) f (1/3) ≤ 3^4*(D/n) := by
  let v := fun (y : I → Alphabet u) i => (y i).val
  let q := fun y => 3/4 * p (v y)
  have d : Deg (input (code u).coord) D q := by
    have h := hp.1.subst (y:=input (code u).coord (I:=I)) v (a:=1)
      (fun e => Deg.var (x:=input (code u).coord) (e.1,e.2))
    rw [mul_one] at h
    exact h.smul _
  have b (y) : |q y| ≤ 1 := by
    choose z hz using fun i => Option.isSome_iff_exists.mp (y i).property
    obtain ⟨w,hw⟩ := total z
    exact (shrink (hp.2 (v y) w ((complete_value f (z:=z) hz).trans hw))).1
  obtain ⟨a,da,ha⟩ := recover P q d b hn hr
  have close (z w) (h : f z = some w) : |a z - sgn w| ≤ 17/32 := by
    have e := error P q z w fun y hy =>
      (shrink (hp.2 (v y) w ((complete_value f (z:=z) hy).trans h))).2.1
    exact (abs_sub_le _ (average P q z) _).trans (by rw [abs_sub_comm (a z)]; linarith only [ha z,e])
  refine udeg_le (close_of_margin (da.smul (3/5)) (fun z => ?_) (fun z w h => (normalize (close z w h)).2))
  obtain ⟨w,hw⟩ := total z
  exact (normalize (close z w hw)).1

end PartialComposition.Unbounded.LegalProduct
