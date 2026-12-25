module
public import SliceGap
@[expose] public section
namespace PartialComposition.Unbounded
open Finset
open scoped Classical
noncomputable section

/-- Split one dual witness into laws on the two fibres and signed scores of mean one. -/
theorem slice_laws {κ : Type} [Fintype κ] (g : Promise (Cube κ)) {ε : ℝ} {D : ℕ}
    (he : 0 < ε) (hD : D < udeg (ordinary κ) g ε) :
    ∃ (μ v : Bool → Cube κ → ℝ) (L : Bool → ℝ),
      (∀ b x, 0 ≤ μ b x) ∧ (∀ b, ∑ x, μ b x = 1) ∧
      (∀ b x, μ b x ≠ 0 → g x = some b) ∧ (∀ b, 0 ≤ L b) ∧
      (∀ b, ∑ x, μ b x * v b x = 1) ∧
      (∀ b, ∑ x, μ b x * (v b x)^2 ≤ (L b)^2) ∧
      ε * (L true + L false) < 2 ∧
      ∀ p, Deg (ordinary κ).coord D p →
        ∑ x, μ true x * v true x * p x = ∑ x, μ false x * v false x * p x := by
  obtain ⟨ψ,hs,ho,hc⟩ := dual_of_lt (ordinary κ) g he.le hD
  let w := fun (b : Bool) (x : Cube κ) => if g x = some b then (if b then ψ x else -ψ x) else 0
  have diff (x) : w true x - w false x = ψ x := by
    cases e : g x with
    | none => simp [w,e,hs x (by simp [label,e])]
    | some b => cases b <;> simp [w,e]
  have add (x) : ψ x * label g x = w true x + w false x := by
    cases e : g x with
    | none => simp [w,label,e]
    | some b => cases b <;> simp [w,label,e,sgn]
  have norm (x) : |ψ x| = |w true x| + |w false x| := by
    cases e : g x with
    | none => simp [w,e,hs x (by simp [label,e])]
    | some b => cases b <;> simp [w,e]
  let c := ∑ x, w true x
  have mass (b) : ∑ x, w b x = c := by
    cases b
    · symm
      unfold c
      rw [← sub_eq_zero,← sum_sub_distrib]
      simpa only [diff,mul_one] using ho (fun _ => 1) (Deg.constant 1)
    · rfl
  simp only [add,sum_add_distrib,mass] at hc
  have cp : 0 < c := by
    have h := mul_nonneg he.le (sum_nonneg (s := univ) fun x _ => abs_nonneg (ψ x))
    linarith
  let N := fun b => ∑ x, |w b x|
  have np (b) : 0 < N b := cp.trans_le (by
    rw [← mass b]; exact sum_le_sum fun x _ => le_abs_self _)
  let μ := fun b x => |w b x| / N b
  let L := fun b => N b / c
  let v := fun b x => if 0 ≤ w b x then L b else -L b
  have prob (b) : ∑ x, μ b x = 1 := by
    unfold μ; rw [← sum_div]; exact div_self (np b).ne'
  have score (b x) : μ b x * v b x = w b x / c := by
    unfold μ v L
    split
    · next h => rw [abs_of_nonneg h,div_mul_div_cancel₀ (np b).ne']
    · next h => rw [abs_of_neg (not_le.mp h),mul_neg,div_mul_div_cancel₀ (np b).ne',neg_div,neg_neg]
  refine ⟨μ,v,L,fun b x => div_nonneg (abs_nonneg _) (np b).le,prob,?_,
    fun b => (div_pos (np b) cp).le,?_,?_,?_,?_⟩
  · intro b x hx
    by_contra h
    exact hx (by simp [μ,w,h])
  · intro b
    simp only [score,← sum_div,mass,div_self cp.ne']
  · intro b
    have sq (x) : (v b x)^2 = (L b)^2 := by unfold v; split <;> simp
    simp only [sq,← sum_mul,prob,one_mul,le_refl]
  · unfold L
    rw [← add_div,← mul_div_assoc,div_lt_iff₀ cp,two_mul]
    simpa only [norm,sum_add_distrib,N] using hc
  · intro p hp
    simp only [score,div_mul_eq_mul_div,← sum_div]
    congr 1
    rw [← sub_eq_zero,← sum_sub_distrib]
    simp only [← sub_mul,diff,ho p hp]

#check slice_laws
#print axioms slice_laws

end
end PartialComposition.Unbounded
