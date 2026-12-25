module
public import SlotFilter
public import SlotLine
public import SlotMoment

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Polynomial
open scoped Classical
noncomputable section
variable {G A : Type} [Fintype G] [Fintype A] [Nonempty A]

def start (f : (G → Cube A) → ℝ) :=
  mean (fun _ : G => fun _ : A => uni A) (fun a => f (fun i j => decide (j = a i)))

/-- Groupwise extension costs only the sum of the group degrees. -/
theorem row_line {d : ℕ} {f : Row G A → ℝ} (deg : Deg (ordinary _).coord d f) :
    ∃ h : ℝ[X], h.natDegree ≤ d-1 ∧ h.eval 0 = start (fun x => f (joint x)) ∧
      ∀ p : ℝ, 0 < p → h.eval p = mean (fun _ : G => law p) (fun x => f (joint x)) := by
  apply factor f deg (fun F => ∃ h : ℝ[X], h.natDegree ≤ d-1 ∧ h.eval 0 = start F ∧
    ∀ p : ℝ, 0 < p → h.eval p = mean (fun _ : G => law p) F)
  · rintro u v ⟨h,d₁,z₁,h₁⟩ ⟨g,d₂,z₂,h₂⟩
    refine ⟨h+g,(natDegree_add_le h g).trans (max_le d₁ d₂),?_,?_⟩
    · rw [eval_add,z₁,z₂]; unfold start; rw [mean_add]
    · intro p hp; rw [eval_add,h₁ _ hp,h₂ _ hp,mean_add]
  intro c n q size low
  choose H bound origin line using fun i => law_line (low i)
  refine ⟨C c * ∏ i, H i,natDegree_mul_le.trans ?_,?_,?_⟩
  · rw [natDegree_C,zero_add]
    refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ => bound i).trans ?_)
    by_cases nz : ∃ i, 0 < n i
    · obtain ⟨i,hi⟩ := nz
      have strict : ∑ j, (n j-1) < ∑ j, n j :=
        sum_lt_sum (fun _ _ => Nat.sub_le _ _) ⟨i,mem_univ _,by omega⟩
      omega
    · push Not at nz
      simp [fun i => Nat.eq_zero_of_le_zero (nz i)]
  · rw [eval_mul,eval_C,eval_prod]; simp_rw [origin]
    exact (disjoint_mean (fun _ : G => fun _ : A => uni A) c
      (fun i a => q i (fun j => decide (j=a)))).symm
  · intro p hp; rw [eval_mul,eval_C,eval_prod,disjoint_mean]; simp_rw [fun i => line i p hp]

omit [Nonempty A] in
theorem atom {p : ℝ} (hp : 0 < p) (one : p ≤ 1) (room : 2 ≤ (Fintype.card A:ℝ)*p) :
    (∀ x : Cube A, 0 ≤ law p x) ∧ 1/2 ≤ law p (fun _ : A => false) := by
  have den : 0 < (Fintype.card A:ℝ)*p := by linarith
  have half : 1 / ((Fintype.card A:ℝ)*p) ≤ 1/2 := (div_le_div_iff₀ den (by norm_num)).mpr (by linarith)
  have tail (x : Cube A) : 0 ≤ (1/((Fintype.card A:ℝ)*p))*(∏ i,coin p (x i)) := by
    apply mul_nonneg (by positivity); apply prod_nonneg
    intro i _; unfold coin; split <;> linarith
  constructor
  · intro x; apply add_nonneg _ (tail x)
    exact mul_nonneg (by linarith) (by split <;> norm_num)
  · unfold law; rw [ite_eq_left rfl,mul_one]
    exact le_add_of_le_of_nonneg (by linarith) (tail _)

/-- Extrapolate from actual broken inputs to the average singleton word. -/
theorem growth [Nonempty G] {a r : ℝ} (ha : 0 < a) (hm : a ≤ 1/2)
    (room : 2 ≤ (Fintype.card A:ℝ)*a) (hr : 1 < r)
    (reach : 2*a ≤ (1-a)*((r-1)^2/(2*r))) :
    Growth G A (Fintype.card G) (r ^ Fintype.card G) := by
  intro f deg unit
  obtain ⟨h,size,origin,line⟩ := row_line deg
  have low : Fintype.card G - 1 < Fintype.card G := Nat.sub_lt Fintype.card_pos (by decide)
  have bound : |h.eval 0| ≤ r ^ Fintype.card G := by
    apply line_bound (size.trans ((Nat.sub_le _ _).trans low.le)) ha.le hm hr reach
    intro p lo hi
    have hp := ha.trans_le lo
    obtain ⟨nn,mass⟩ := atom hp hi (room.trans (mul_le_mul_of_nonneg_left lo (by positivity)))
    rw [line p hp]
    exact filter_bound low deg unit _ (law_mass hp) nn mass
  rw [origin] at bound
  let μ (_ : G → A) := ∏ _ : G, uni A
  have total : ∑ z : G → A, μ z = 1 := by
    unfold μ; rw [← Fintype.prod_sum (κ:=fun _ : G => A) (fun _ _ => uni A)]
    exact prod_eq_one fun _ _ => uniform
  by_contra! bad
  apply (le_trans (le_abs_self _) bound).not_gt
  change _ < ∑ z : G → A, f (single z) * μ z
  calc
    _ = ∑ z : G → A, r ^ Fintype.card G * μ z := by rw [← mul_sum,total,mul_one]
    _ < _ := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro z _
      exact mul_lt_mul_of_pos_right (bad z) (prod_pos (fun _ _ => by unfold uni; positivity))

#check row_line
#print axioms row_line
#check growth
#print axioms growth
end
end PartialComposition.Secret.Linear.Slot
