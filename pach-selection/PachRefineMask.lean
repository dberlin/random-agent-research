module

public import PachLeverage

/-! Each local law has its own mask. A regularized feasible set is
compact; increasing just one coordinate tests its leverage. No fixed
point or simultaneous optimization over the other centers is needed. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Filter Topology
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

def localEnergy (ν : Ω → ℝ) (X : Ω → ι → ℝ) (w : Ω → ℝ) (v : ι → ℝ) :=
  ∑ j, ν j*w j*(v ⬝ᵥ X j)^2

lemma energy_mono {ν : Ω → ℝ} (nn : ∀ j, 0 ≤ ν j) (X : Ω → ι → ℝ)
    {w u : Ω → ℝ} (le : w ≤ u) (v : ι → ℝ) : localEnergy ν X w v ≤ localEnergy ν X u v :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le j) (nn j)) (sq_nonneg _)

lemma energy_continuous (ν : Ω → ℝ) (X : Ω → ι → ℝ) (v : ι → ℝ) :
    Continuous (fun w => localEnergy ν X w v) := by unfold localEnergy; fun_prop

def feasible (ν : Ω → ℝ) (X : Ω → ι → ℝ) (C t : ℝ) :=
  {w : Ω → ℝ | ∀ j, w j ∈ Set.Icc t 1} ∩
    {w | ∀ j v, w j*(v ⬝ᵥ X j)^2 ≤ C*localEnergy ν X w v + t*(v ⬝ᵥ X j)^2}

lemma feasible_compact (ν : Ω → ℝ) (X : Ω → ι → ℝ) (C t : ℝ) :
    IsCompact (feasible ν X C t) := by
  refine (isCompact_pi_infinite fun _ => isCompact_Icc).inter_right ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun v => ?_
  exact isClosed_le ((continuous_apply j).mul continuous_const)
    ((continuous_const.mul (energy_continuous ν X v)).add continuous_const)

variable {ν : Ω → ℝ} {X : Ω → ι → ℝ} {C t : ℝ}

lemma maximal_entry (nn : ∀ j, 0 ≤ ν j) (hC : 0 < C) (ht : 0 ≤ t)
    {w : Ω → ℝ} (hw : w ∈ feasible ν X C t)
    (top : ∀ u ∈ feasible ν X C t, ∑ j, u j ≤ ∑ j, w j)
    {j : Ω} (active : w j < 1) {L : ℝ} (hn : 0 ≤ L)
    (lev : ∀ v, (v ⬝ᵥ X j)^2 ≤ L*localEnergy ν X w v) : C ≤ w j*L := by
  classical
  by_contra! low
  let a := (C-w j*L)/(L+1)
  have ap : 0 < a := div_pos (sub_pos.mpr low) (by positivity)
  let b := min 1 (w j+a)
  have grow : w j < b := lt_min active (lt_add_of_pos_right _ ap)
  have pos := ht.trans (hw.1 j).1
  have bn := pos.trans grow.le
  have rate : b*L ≤ C := by
    have eq : a*(L+1) = C-w j*L := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,ap,mul_le_mul_of_nonneg_right (show b ≤ w j+a from min_le_right _ _) hn]
  let u := Function.update w j b
  have up : w ≤ u := by
    intro i
    by_cases e : i = j
    · subst i; simpa [u] using grow.le
    simp [u,e]
  have good : u ∈ feasible ν X C t := by
    constructor
    · intro i
      refine ⟨(hw.1 i).1.trans (up i),?_⟩
      by_cases e : i = j
      · subst i; rw [show u j = b from Function.update_self _ _ _]; exact min_le_left _ _
      exact (Function.update_of_ne e b w).le.trans (hw.1 i).2
    intro i v
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (energy_mono nn X up v) hC.le) le_rfl)
    by_cases e : i = j
    · subst i
      have ne : 0 ≤ localEnergy ν X w v := sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (nn k) (ht.trans (hw.1 k).1)) (sq_nonneg _)
      rw [show u j = b from Function.update_self _ _ _]
      refine (mul_le_mul_of_nonneg_left (lev v) bn).trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right rate ne).trans (le_add_of_nonneg_right (mul_nonneg ht (sq_nonneg _)))
    rw [show u i = w i from Function.update_of_ne e b w]
    exact hw.2 i v
  have strict : ∑ i, w i < ∑ i, u i := sum_lt_sum (fun i _ => up i)
    ⟨j,mem_univ _,by simpa [u] using grow⟩
  exact strict.not_ge (top u good)

theorem regular_mask (X : Ω → ι → ℝ) (nn : ∀ j, 0 ≤ ν j) (hC : 0 < C)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    ∃ w ∈ feasible ν X C t, C*(∑ j, ν j*(1-w j)) ≤ Fintype.card ι := by
  have init : (fun _ => t) ∈ feasible ν X C t := by
    refine ⟨fun _ => ⟨le_rfl,ht.2⟩,fun j v => le_add_of_nonneg_left ?_⟩
    exact mul_nonneg hC.le (sum_nonneg fun k _ => mul_nonneg (mul_nonneg (nn k) ht.1.le) (sq_nonneg _))
  obtain ⟨w,hw,top⟩ := (feasible_compact ν X C t).exists_isMaxOn ⟨_,init⟩
    (show ContinuousOn (fun u => ∑ j, u j) _ by fun_prop)
  have wp (j) := ht.1.trans_le (hw.1 j).1
  obtain ⟨L,hn,mass,lev⟩ := exists_cofactorLeverage (fun j => ν j*w j) X
    (fun j => mul_nonneg (nn j) (wp j).le)
  refine ⟨w,hw,le_trans ?_ mass⟩
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rcases (nn j).eq_or_lt with eq|pos
  · simp [← eq]
  rcases (hw.1 j).2.eq_or_lt with eq|lt
  · rw [eq,sub_self,mul_zero,mul_zero,mul_one]
    exact mul_nonneg pos.le (hn j)
  have price := maximal_entry nn hC ht.1.le hw (fun u hu => top hu) lt (hn j)
    (fun v => lev v j (mul_pos pos (wp j)))
  linarith only [mul_le_mul_of_nonneg_left price pos.le,mul_pos (mul_pos hC pos) (wp j)]

end PachSelection.Refine
