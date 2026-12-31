module

public import PachSplitDeficit

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Split
open Real FacetWeights Orthant Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "κ" => Fin ((n+1)+2)

lemma old_step (n : ℕ) : s (n+1) ≤ s n := by
  unfold s
  rw [Nat.cast_succ]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma same_parent_cases {i j : κ} (hij : i ≠ j) (h : parent i = parent j) :
    i = 0 ∧ j = (0:ι).succ ∨ j = 0 ∧ i = (0:ι).succ := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact Or.inl ⟨rfl,congrArg Fin.succ (show j = 0 from h.symm)⟩
  | succ i =>
    cases j using Fin.cases with
    | zero => exact Or.inr ⟨rfl,congrArg Fin.succ (show i = 0 from h)⟩
    | succ j => exact (hij (congrArg Fin.succ (show i = j from h))).elim

lemma small_entry (hreg : T.Regular) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hu : c^2+t^2 = 1)
    {i j : κ} (h : parent i ≠ parent j) : |(simplex T hc ht hu).weights.H i j| ≤ s n := by
  let U := simplex T hc ht hu
  have hij : i ≠ j := fun he => h (congrArg parent he)
  have hc' : c ≤ 1 := by nlinarith [sq_nonneg t]
  have hi := factor_range hc hc' i
  have hj := factor_range hc hc' j
  have h₁ : 0 ≤ factor c i * factor c j := (mul_pos hi.1 hj.1).le
  have h₂ : factor c i * factor c j ≤ 1 := (mul_le_of_le_one_left hj.1.le hi.2).trans hj.2
  have hp : 0 ≤ s n := by unfold s; positivity
  have hp' : 0 ≤ s (n+1) := by unfold s; positivity
  change |U.weights.H i j| ≤ s n
  rw [← U.weights.gap_eq,U.gram,regular,ite_eq_right hij]
  change |-s (n+1) - normal T c t i ⬝ᵥ normal T c t j| ≤ s n
  rw [normal_dot,separated h,zero_mul,zero_add,T.normals_of_regular hreg,regular,ite_eq_right h,abs_le]
  constructor
  · linarith only [old_step n,mul_nonneg h₁ hp]
  · linarith only [hp',mul_le_mul_of_nonneg_right h₂ hp]

/-- There are just two exceptional ordered entries. Bounding all other
entries by `1/(N-2)` keeps even the full Frobenius norm bounded. -/
lemma distance_upper (hn : 2 ≤ n) (hreg : T.Regular) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hu : c^2+t^2 = 1) (h : 2*t^2 = s (n+1)) : (simplex T hc ht hu).weights.distance ≤ 3 := by
  let U := simplex T hc ht hu
  let p : κ := (0:ι).succ
  let δ (i j : κ) : ℝ := if i = j then 1 else 0
  have hsum (i : κ) : ∑ j, δ i j = 1 := by simp [δ]
  have hδ (i j : κ) : 0 ≤ δ i j := by unfold δ; split <;> norm_num
  have hpt (i j : κ) : (U.weights.H i j)^2 ≤ (s n)^2+δ 0 i*δ p j+δ p i*δ 0 j := by
    have h₁ := mul_nonneg (hδ 0 i) (hδ p j)
    have h₂ := mul_nonneg (hδ p i) (hδ 0 j)
    by_cases hij : i = j
    · rw [H,ite_eq_left hij]; linarith only [h₁,h₂,sq_nonneg (s n)]
    by_cases he : parent i = parent j
    · have hx : U.weights.H i j = -1 := by
        rw [← U.weights.gap_eq,U.gram,regular,ite_eq_right hij]
        change -s (n+1) - normal T c t i ⬝ᵥ normal T c t j = -1
        rw [tilted_pair T hu h hij he]; ring
      rw [hx]
      rcases same_parent_cases hij he with ⟨hi,hj⟩|⟨hj,hi⟩
      · rw [hi,hj,show δ 0 0 = 1 from ite_eq_left rfl,show δ p p = 1 from ite_eq_left rfl]
        rw [hi,hj] at h₂
        linarith only [sq_nonneg (s n),h₂]
      · rw [hi,hj,show δ 0 0 = 1 from ite_eq_left rfl,show δ p p = 1 from ite_eq_left rfl]
        rw [hi,hj] at h₁
        linarith only [sq_nonneg (s n),h₁]
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) (small_entry T hreg hc ht hu he) 2
    rw [sq_abs] at h₃
    change (U.weights.H i j)^2 ≤ _ at h₃
    linarith only [h₁,h₂,h₃]
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hpt i j
  simp only [sum_add_distrib,← mul_sum,hsum,mul_one,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hs
  have hstep : (((n:ℝ)+1)+2)*s n ≤ 2 := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [s,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (((n:ℝ)+1)+2)*s n by unfold s; positivity) hstep 2
  change U.weights.distance ≤ _
  apply le_of_sq_le_sq _ (by norm_num)
  rw [distance,frobenius_sq]
  linarith only [hs,hsq]

end PachSelection.FacetSimplex.Split
