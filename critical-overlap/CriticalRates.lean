module
public import CriticalSource
public import Endpoint
public import Association
public import Occupation
public import Survival
public import OptEntropy

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Finset
open scoped Classical
namespace Walk

variable {α : Type} [Fintype α] (p : Walk α)

theorem half_line : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
    p.survive n h * √(n:ℝ) ≤ C*(1+h) := by
  obtain ⟨c,hc,he⟩ := p.endpoint
  obtain ⟨K,hK,hf⟩ := p.stopped_first
  refine ⟨(1+K)/c,by positivity,fun n h hh => ?_⟩
  have ha := p.positive_correlation n h hh
  have hn : 0 ≤ p.survive n h := by
    unfold survive avg
    refine sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun i _ => p.nonneg _) ?_
    unfold alive; split <;> norm_num
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  nlinarith only [ha,hf n h hh,mul_le_mul_of_nonneg_left (he n) hn,mul_nonneg hK.le hh]

theorem survival_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
    c ≤ p.survive n 0 * √(n:ℝ) ∧ p.survive n 0 * √(n:ℝ) ≤ C := by
  obtain ⟨C,hC,hu⟩ := p.half_line
  have h n : p.survive n 0 * √(n:ℝ) ≤ C := by simpa using hu n 0 le_rfl
  obtain ⟨c,hc,hl⟩ := p.survival_lower C hC h
  refine ⟨c,C,hc,hC,fun n hn => ⟨?_,h n⟩⟩
  cases n with
  | zero => omega
  | succ j => simpa using hl j

def reversedSign : Walk α where
  w := p.w
  z a := -p.z a
  nonneg := p.nonneg
  norm := p.norm
  centered := by simp [mul_neg,sum_neg_distrib,p.centered]
  spread := by simpa only [neg_sq] using p.spread

theorem max_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
    c*√(n:ℝ) ≤ p.avg n (p.maxPos n) ∧ p.avg n (p.maxPos n) ≤ C*√(n:ℝ) := by
  obtain ⟨c,hc,h⟩ := p.endpoint
  let v := p.mean (fun a => p.z a ^ 2)
  have hv : 0 < v := p.spread
  refine ⟨c,1+v,hc,by positivity,fun n hn => ⟨(h n).trans ?_,?_⟩⟩
  · apply avg_mono; intro x
    have hm := (p.maxPos_le_iff n x _).mp le_rfl
    refine max_le ?_ ?_
    · simpa using hm 0
    · simpa [pos,Fin.isLt] using hm (Fin.last n)
  · have hs : 0 < √(n:ℝ) := by positivity
    have he := p.avg_mono (n := n) (fun x => show √(n:ℝ)*p.maxPos n x ≤
        (n:ℝ) + (p.maxPos n x)^2 by
      nlinarith [sq_sqrt (Nat.cast_nonneg n),sq_nonneg (√(n:ℝ)-p.maxPos n x)])
    rw [avg_mul,avg_add,avg_const] at he
    apply le_of_mul_le_mul_left _ hs
    have ht : √(n:ℝ)*((1+v)*√(n:ℝ)) = (n:ℝ) + n*v := by
      rw [mul_left_comm,← sq,sq_sqrt (by positivity)]; ring
    rw [ht]; exact he.trans (add_le_add le_rfl (p.maxPos_square_le n))

end Walk

namespace CriticalSource
variable (s : CriticalSource)

open Filter

theorem peak_max (n : ℕ) :
    peakMean (s.law n) (s.mask n) = s.walk.reversedSign.avg n (s.walk.reversedSign.maxPos n) := by
  change _ = s.walk.avg n (s.walk.reversedSign.maxPos n)
  rw [← average_letters]
  unfold peakMean
  apply congrArg (average (s.mask n)); funext m
  apply congrArg (expect (s.law n)); funext x
  have hi (t : Time n) :
      (∑ i : Fin n with i.val < t.val, s.walk.reversedSign.z (letters n m x i)) =
        score (s.law n) m x t := by
    simp only [Walk.reversedSign,sum_neg_distrib,prefix_steps,neg_neg]
  apply le_antisymm
  · have hh := (s.walk.reversedSign.maxPos_le_iff n (letters n m x) _).mp le_rfl
    specialize hh (tau (s.law n) m x)
    rw [hi] at hh
    exact hh
  · apply (s.walk.reversedSign.maxPos_le_iff _ _ _).mpr
    intro t; rw [hi]; exact score_le_peak _ _ _ _

/-- For every fixed nondegenerate critical source the actual minimum
divergence, not merely its peak surrogate, has square-root order. -/
theorem critical_entropy_order :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      a*√(n:ℝ) ≤ bestKL (s.law n) (s.mask n) ∧ bestKL (s.law n) (s.mask n) ≤ b*√(n:ℝ) := by
  obtain ⟨c,C,hc,hC,h⟩ := s.walk.reversedSign.max_order
  refine ⟨c/2,C+c/2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,logLength_div_sqrt.eventually
    (gt_mem_nhds (show (0:ℝ) < c/2 by positivity))] with n hn hl
  have hl' := (div_lt_iff₀ (show 0 < √(n:ℝ) by positivity)).mp hl
  obtain ⟨h1,h2,h3⟩ := entropy_optimum (s.law n) (s.mask n) (s.mask_nonneg n) (s.mask_sum n)
  obtain ⟨h4,h5⟩ := h n hn
  rw [← peak_max] at h4 h5
  constructor <;> linarith

def optimum (n : ℕ) := bestOverlap (s.law n) (s.mask n)

def kept (n : ℕ) (m : Mask n) (x : Bits n) : ℝ :=
  if peak (s.law n) m x ≤ 0 then mass (s.law n) x else 0

lemma kept_bounds (n : ℕ) (m : Mask n) (x : Bits n) :
    0 ≤ s.kept n m x ∧ s.kept n m x ≤ mass (s.law n) x := by
  unfold kept; split <;> simp [(mass_pos (s.law n) x).le]

lemma energy_reward (n : ℕ) :
    average (s.mask n) (fun m => energy m (s.kept n m)) ≤ s.walk.reward n 0 := by
  rw [Walk.reward,← average_letters]
  apply sum_le_sum; intro m _; apply mul_le_mul_of_nonneg_left _ (s.mask_nonneg n m)
  refine sum_le_sum fun x _ => ?_
  have hload (t : Time n) : load m (s.kept n m) x t ≤ exp (score (s.law n) m x t) := by
    rw [← load_exp]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => (s.kept_bounds n m y).2)
      (by unfold factor; positivity)
  have he : s.walk.visits n 0 (letters n m x) = ∑ t, exp (score (s.law n) m x t) := by
    simp only [Walk.visits,prefix_steps,zero_add,neg_neg]
  simp only [he,Walk.alive,above_iff]
  by_cases hx : peak (s.law n) m x ≤ 0
  · rw [ite_eq_left hx,one_mul]
    have hkept : s.kept n m x = mass (s.law n) x := ite_eq_left hx
    rw [hkept]; exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hload t) (mass_pos _ _).le
  · have hkept : s.kept n m x = 0 := ite_eq_right hx
    rw [ite_eq_right hx,zero_mul,mul_zero,hkept,zero_mul]

/-- Retaining a constant fraction of the paths below the zero barrier is
sufficient, because their expected collision energy is of their own order. -/
lemma reward_lower (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a*s.walk.survive n 0 - a^2*s.walk.reward n 0 ≤ s.optimum n := by
  obtain ⟨f,hf,he⟩ := retained_mass (s.law n) (s.mask n) (s.mask_nonneg n)
    (fun m x => a*s.kept n m x) (fun m x => mul_nonneg ha (s.kept_bounds n m x).1)
    (fun m x => (mul_le_of_le_one_left (s.kept_bounds n m x).1 ha').trans (s.kept_bounds n m x).2)
  apply le_trans _ (he.trans ((attained _ _).choose_spec.2 f hf))
  rw [← peak_survival]
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (s.energy_reward n) (sq_nonneg a)) _)
  unfold average
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum; intro m _; dsimp only
  rw [← mul_sum,energy_scale]
  have hp : prob (s.law n) (fun x => peak (s.law n) m x ≤ 0) = ∑ x, s.kept n m x := rfl
  rw [hp]; exact le_of_eq (by ring)

lemma peak_upper (n : ℕ) (h : ℝ) : s.optimum n ≤ s.walk.survive n h + exp (-h) := by
  rw [← peak_survival]
  have ha := (attained (s.law n) (s.mask n)).choose_spec.1.causal
  have hh := sum_le_sum (s := univ) fun m _ => mul_le_mul_of_nonneg_left
    (overlap_barrier (s.law n) m ha h) (s.mask_nonneg n m)
  rw [show (∑ m, s.mask n m * (prob (s.law n) (fun x => peak (s.law n) m x ≤ h) + exp (-h))) =
      average (s.mask n) (fun m => prob (s.law n) (fun x => peak (s.law n) m x ≤ h)) + exp (-h)
    by simp only [average,mul_add,sum_add_distrib,← sum_mul,mask_sum,one_mul]] at hh
  exact hh

/-- No invariance principle or coupling hypothesis. The same input parameters
are used for all block lengths, with a separate deterministic encoder at each length. -/
theorem critical_overlap_bounds : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 0 < n →
    a ≤ s.optimum n * √(n:ℝ) ∧ s.optimum n * √(n:ℝ) ≤ b*(1+log (n:ℝ)) := by
  obtain ⟨C,hC,hupper⟩ := s.walk.half_line
  obtain ⟨D,hD,hD'⟩ := s.walk.reward_bound hC hupper
  obtain ⟨c,_,hc,_,hl⟩ := s.walk.survival_order
  let a := min 1 (c/(2*D))
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hal : a*(2*D) ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨a*c/2,C+1,by positivity,by positivity,fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hlog := log_nonneg hn1
  constructor
  · have ht := mul_le_mul_of_nonneg_right (s.reward_lower n a ha.le ha1) (sqrt_nonneg (n:ℝ))
    linarith only [ht, mul_le_mul_of_nonneg_left hal ha.le,
      mul_le_mul_of_nonneg_left (hl n hn).1 ha.le,mul_le_mul_of_nonneg_left (hD' n) (sq_nonneg a)]
  · have ht := mul_le_mul_of_nonneg_right (s.peak_upper n (log (n:ℝ))) (sqrt_nonneg (n:ℝ))
    rw [exp_neg,exp_log hn0,add_mul] at ht
    have hu : (n:ℝ)⁻¹*√(n:ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hn0,mul_one]
      nlinarith [sq_sqrt hn0.le]
    linarith only [ht,hu,hupper n _ hlog,hlog]

end CriticalSource
end
end CriticalOverlap
