module

public import Frozen

@[expose] public section

namespace GeodesicConsensus
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] {t M : ℝ}

/-- Marginal gains decrease when more coordinates have already been exposed. -/
def Diminishing (z : Finset I → ℝ) := ∀ s u, s ⊆ u → ∀ i,
  0 ≤ z (insert i u) - z u ∧ z (insert i u) - z u ≤ z (insert i s) - z s

omit [DecidableEq I] in
lemma toss_bound {s : Finset I} {f : Finset I → ℝ} {b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ S ⊆ s, f S ≤ b) : toss s t f ≤ b := by
  have g := toss_mono ht (g := fun _ => b) h
  rwa [toss_const] at g

omit [DecidableEq I] in
lemma toss_lower {s : Finset I} {f : Finset I → ℝ} {b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ S ⊆ s, b ≤ f S) : b ≤ toss s t f := by
  have g := toss_mono ht (f := fun _ => b) h
  rwa [toss_const] at g

/-- The variance lost to one new bit is paid from the drop in the inductive
budget at the forced-in base. No independence of different marginal costs. -/
private lemma mix_variance {x y a b v w : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (xv : v-x^2 ≤ M*(x-a)) (yw : w-y^2 ≤ M*(y-b)) (lo : 0 ≤ y-x)
    (hi : y-x ≤ b-a) (cap : b-a ≤ M) :
    (1-t)*v+t*w-((1-t)*x+t*y)^2 ≤ M*((1-t)*x+t*y-a) := by
  have left := mul_le_mul_of_nonneg_left xv (sub_nonneg.mpr ht.2)
  have right := mul_le_mul_of_nonneg_left yw ht.1
  have bound : (1-t)*(y-x)^2 ≤ M*(b-a) := by
    refine le_trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith [ht.1] : 1-t ≤ 1)) ?_
    rw [sq]; exact mul_le_mul (hi.trans cap) hi lo (lo.trans (hi.trans cap))
  linarith only [left,right,mul_le_mul_of_nonneg_left bound ht.1]

lemma mask_variance (ht : t ∈ Set.Icc (0:ℝ) 1) (s : Finset I) (z : Finset I → ℝ)
    (sub : Diminishing z) (cap : ∀ i ∈ s, z {i}-z ∅ ≤ M) :
    toss s t (fun R => z R ^ 2) - (toss s t z)^2 ≤ M*(toss s t z - z ∅) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | @insert i s ne ih =>
    let f := fun R => z (insert i R)
    have sub' : Diminishing f := by
      intro V W h j
      unfold f
      rw [insert_comm i j,insert_comm i j]
      exact sub _ _ (insert_subset_insert i h) _
    have cap' (j) (g : j ∈ s) : f {j}-f ∅ ≤ M := by
      unfold f
      rw [show ({i,j} : Finset I) = insert j {i} by ext; simp; tauto]
      exact (sub ∅ {i} (empty_subset _) j).2.trans (cap j (mem_insert_of_mem g))
    have diff : 0 ≤ toss s t f - toss s t z ∧ toss s t f - toss s t z ≤ z {i}-z ∅ := by
      rw [← toss_sub]
      exact ⟨toss_lower ht (fun R _ => (sub ∅ R (empty_subset _) i).1),
        toss_bound ht (fun R _ => (sub ∅ R (empty_subset _) i).2)⟩
    rw [toss_insert ne,toss_insert ne]
    exact mix_variance ht (ih z sub (fun j hj => cap j (mem_insert_of_mem hj)))
      (ih f sub' cap') diff.1 diff.2 (cap i (mem_insert_self _ _))

/-- Either a single coordinate already pays, or a mask with at least half
the mean gain can simultaneously pass any test of failure mass at most 3/4. -/
theorem mask_choice (ht : t ∈ Set.Icc (0:ℝ) 1) (s : Finset I) (z : Finset I → ℝ)
    (sub : Diminishing z) (zero : z ∅ = 0) (pos : 0 < toss s t z) (ok : Finset I → Prop)
    (test : toss s t (fun R => bit (¬ok R)) ≤ 3/4) :
    (∃ i ∈ s, toss s t z / 32 ≤ z {i}) ∨ ∃ R ⊆ s, ok R ∧ toss s t z / 2 ≤ z R := by
  by_contra! bad
  let m := toss s t z
  have var := mask_variance (M := m/32) ht s z sub (by
    intro i hi; rw [zero,sub_zero]; exact (bad.1 i hi).le)
  have pay : m^2/4 ≤ toss s t (fun R => (z R-m)^2 + m^2/4 * bit (¬ok R)) := by
    apply toss_lower ht
    intro R hR
    by_cases a : ok R
    · have low : z R < m/2 := bad.2 R hR a
      rw [bit_false (not_not.mpr a)]
      have positive : 0 < m := pos
      nlinarith [sq_le_sq₀ (show 0 ≤ m/2 by linarith) (show 0 ≤ m-z R by linarith) |>.mpr
        (show m/2 ≤ m-z R by linarith)]
    · rw [bit_true a]; linarith [sq_nonneg (z R-m)]
  have eq : toss s t (fun R => (z R-m)^2) = toss s t (fun R => z R^2)-m^2 := by
    have e : (fun R => (z R-m)^2) = (fun R => z R^2 - (2*m)*z R + m^2) := by funext; ring
    rw [e,toss_add,toss_sub,toss_mul,toss_const]
    unfold m; ring
  rw [toss_add,eq,toss_mul] at pay
  rw [zero] at var
  have bound := mul_le_mul_of_nonneg_left test (show 0 ≤ m^2/4 by positivity)
  unfold m at pay var bound
  nlinarith [sq_pos_of_pos pos]

end
end GeodesicConsensus
