module

public import Gain
public import ResetCost

@[expose] public section

namespace GeodesicConsensus
open Finset Real
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I] {t b A : ℝ}

lemma log_gain (ht : t ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) (short : -log b*t ≤ 1) :
    b*(-log b)*t/4 ≤ b - b^(2/(2-t)) := by
  have expo : 1+t/2 ≤ 2/(2-t) := by
    rw [le_div_iff₀ (by linarith [ht.2] : 0 < 2-t)]; nlinarith [sq_nonneg t]
  have bound := Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2.le expo
  rw [Real.rpow_add hb.1,Real.rpow_one,Real.rpow_def_of_pos hb.1 (t/2)] at bound
  let x := -log b*t/2
  have pos : 0 < x := div_pos (mul_pos (neg_pos.mpr (Real.log_neg hb.1 hb.2)) ht.1) (by norm_num)
  have small : x ≤ 1 := by unfold x; linarith
  have linear : exp (-x) ≤ 1-x/2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos x)]
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (by linarith : 0 ≤ 1-x/2)
    nlinarith
  rw [show log b*(t/2) = -x by unfold x; ring] at bound
  have h := bound.trans (mul_le_mul_of_nonneg_left linear hb.1.le)
  unfold x at h
  linarith

/-- A useful projection on a mask passing the live test, or on a single site
where a live-preserving sign can be chosen instead of the mark. -/
theorem projection_choice (H : Set (Word I)) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (pos : 0 < rare H) (short : -log (rare H)*t ≤ 1) (ok : Finset I → Prop)
    (survive : toss univ t (fun R => bit (¬ok R)) ≤ 3/4) :
    ∃ R : Finset I, (R.card = 1 ∨ ok R) ∧
      density H + rare H*(-log (rare H))*t/128 ≤ density (spread R H) := by
  have upper : rare H < 1 := by
    have e : rare H ≤ density H := min_le_left _ _
    have g : rare H ≤ 1-density H := min_le_right _ _
    linarith
  have logpos := neg_pos.mpr (Real.log_neg pos upper)
  have h := (log_gain ht ⟨pos,upper⟩ short).trans (rare_gain H ⟨ht.1.le,ht.2⟩)
  have strict := lt_of_lt_of_le (div_pos (mul_pos (mul_pos pos logpos) ht.1) (by norm_num : (0:ℝ) < 4)) h
  have good := mask_choice ⟨ht.1.le,ht.2.le⟩ univ _ (gain_diminishing (event H)) (gain_empty _) strict ok survive
  rcases good with ⟨i,_,g⟩ | ⟨R,_,test,g⟩
  · exact ⟨{i},Or.inl (card_singleton i),le_trans (by linarith) (gain_spread H {i})⟩
  · exact ⟨R,Or.inr test,le_trans (by linarith) (gain_spread H R)⟩

lemma avoid_budget (W : Finset I) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    toss univ t (fun R => bit (¬Disjoint R W)) ≤ (W.card:ℝ)*t := by
  have e (R : Finset I) : bit (¬Disjoint R W) = 1-bit (Disjoint R W) := by
    by_cases a : Disjoint R W <;> simp [a]
  simp_rw [e]
  rw [toss_sub,toss_const,probe_miss,univ_inter]
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith [ht.2]) W.card
  rw [← sub_eq_add_neg] at h
  linarith

variable {L : Set (Word I)} {D : Word I → Finset I}

/-- Inputs with at most N flags survive a simultaneous prescription unless
the common box fails to align or the chunk meets one of those flags. -/
theorem Refresh.survival (h : Refresh L D A) (ht : t ∈ Set.Ioc (0:ℝ) 1) (N : ℕ)
    (new : Finset I → Set (Word I))
    (safe : ∀ R x, x ∈ L → h.good R x → Disjoint R (D x) → x ∈ new R) :
    toss univ t (fun R => density (L \ new R)) ≤
      A*t*density L + (density {x ∈ L | N < (D x).card} + (N:ℝ)*t*density L) := by
  let fail := fun R x => bit (x ∈ L ∧ ¬h.good R x)
  let missed := fun R x => bit (x ∈ L ∧ ¬Disjoint R (D x))
  have step (R : Finset I) (_ : R ⊆ univ) : density (L \ new R) ≤ fair (fail R) + fair (missed R) := by
    unfold density
    rw [← fair_add]
    apply fair_mono; intro x
    have a : 0 ≤ fail R x := bit_nonneg _
    have b : 0 ≤ missed R x := bit_nonneg _
    by_cases lost : x ∈ L \ new R
    · rw [bit_true lost]
      by_cases good : h.good R x
      · have ne : ¬Disjoint R (D x) := fun g => lost.2 (safe R x lost.1 good g)
        unfold missed; rw [bit_true (And.intro lost.1 ne)]; linarith
      · unfold fail; rw [bit_true (And.intro lost.1 good)]; linarith
    · rw [bit_false lost]; exact add_nonneg a b
  have hp : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have avg := toss_mono hp step
  rw [toss_add,toss_fair _ _ missed] at avg
  refine avg.trans (add_le_add (h.price t ht) ?_)
  unfold density
  rw [← fair_mul,← fair_add]
  apply fair_mono; intro x
  by_cases live : x ∈ L
  · by_cases big : N < (D x).card
    · apply toss_bound hp; intro R _
      have a : x ∈ {y ∈ L | N < (D y).card} := ⟨live,big⟩
      rw [bit_true a,bit_true live]
      have := ht.1
      exact le_trans (show missed R x ≤ 1 by unfold missed bit; split <;> norm_num) (le_add_of_nonneg_right (by positivity))
    · have a : x ∉ {y ∈ L | N < (D y).card} := fun e => big e.2
      rw [bit_false a,bit_true live,mul_one,zero_add]
      simp only [missed,live,true_and]
      exact (avoid_budget (D x) hp).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt big) ht.1.le)
  · simp [missed,live,bit]

lemma mass_drop (L F : Set (Word I)) : density L - density F ≤ density (L \ F) := by
  unfold density; rw [← fair_sub]
  apply fair_mono; intro x
  by_cases a : x ∈ L <;> by_cases b : x ∈ F <;> simp [a,b]

/-- Pay for starts actually lost, so unrelated newly live signs cannot
cancel a bad mask's contribution to Markov's inequality. -/
theorem Refresh.failure (h : Refresh L D A) (ht : t ∈ Set.Ioo (0:ℝ) 1) {N : ℕ}
    (small : A*t ≤ 1/16) (probe : (N:ℝ)*t ≤ 1/16)
    (positive : 0 < density L) (few : density {x ∈ L | N < (D x).card} ≤ density L/4)
    (new : Finset I → Set (Word I))
    (safe : ∀ R x, x ∈ L → h.good R x → Disjoint R (D x) → x ∈ new R) :
    toss univ t (fun R => bit (¬density L/2 ≤ density (new R))) ≤ 3/4 := by
  have lower (R : Finset I) (_ : R ⊆ univ) :
      density L/2 * bit (¬density L/2 ≤ density (new R)) ≤ density (L \ new R) := by
    by_cases e : density L/2 ≤ density (new R)
    · rw [bit_false (not_not.mpr e),mul_zero]; exact density_nonneg _
    · rw [bit_true e,mul_one]; exact le_trans (by linarith) (mass_drop L (new R))
  have bound := (toss_mono ⟨ht.1.le,ht.2.le⟩ lower).trans (h.survival ⟨ht.1,ht.2.le⟩ N new safe)
  rw [toss_mul] at bound
  apply le_of_mul_le_mul_left _ (half_pos positive)
  linarith [mul_le_mul_of_nonneg_right small positive.le,mul_le_mul_of_nonneg_right probe positive.le]

/-- A large remaining dimension guarantees a genuine all-mark step at the
same sparse rate. No lower bound on the size of a nonempty step is needed. -/
lemma nonempty_retirement (U : Finset I) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (large : 3 ≤ (U.card:ℝ)*t) (ok : Finset I → Prop)
    (fail : toss univ t (fun R => bit (¬ok R)) ≤ 3/4) :
    ∃ R, ¬Disjoint R U ∧ ok R := by
  by_contra! bad
  have cover (R : Finset I) (_ : R ⊆ univ) : 1 ≤ bit (¬ok R) + bit (Disjoint R U) := by
    by_cases e : Disjoint R U
    · rw [bit_true e]; exact le_add_of_nonneg_left (bit_nonneg _)
    · rw [bit_true (bad R e)]; exact le_add_of_nonneg_right (bit_nonneg _)
  have avg := toss_mono (p := t) ⟨ht.1.le,ht.2.le⟩ cover
  rw [toss_const,toss_add,probe_miss,univ_inter] at avg
  have decay := mask_decay ht.2.le (d := 3) (N := U.card) (by norm_num; exact large)
  linarith

/-- Uniform rates for both the projection phase and the all-mark stretch. -/
def sparseRate (u : ℕ) : ℝ := 1/(64*(signCost u:ℝ))

lemma scale_pos (u : ℕ) : (0:ℝ) < scale u := by
  exact_mod_cast (show 0 < scale u from lt_of_lt_of_le (by omega) (scale_lower u))

lemma sparseRate_mem (u : ℕ) : sparseRate u ∈ Set.Ioo (0:ℝ) 1 := by
  have e : (1:ℝ) ≤ scale u := by exact_mod_cast (show 1 ≤ scale u from le_trans (by omega) (scale_lower u))
  unfold sparseRate signCost
  push_cast
  have pos := scale_pos u
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith [show 0 ≤ (depth u:ℝ)*scale u by positivity])⟩

theorem Refresh.sparse (plan : Refresh L D A) {u : ℕ} (hu : 1 ≤ u) (wide : 64*A ≤ scale u)
    (mass : (1/2:ℝ)^(4*depth u) ≤ density L)
    (new : Finset I → Set (Word I))
    (safe : ∀ R x, x ∈ L → plan.good R x → Disjoint R (D x) → x ∈ new R) :
    toss univ (sparseRate u) (fun R => bit (¬density L/2 ≤ density (new R))) ≤ 3/4 := by
  have lower : (2:ℝ) ≤ scale u := by exact_mod_cast (show 2 ≤ scale u from le_trans (by omega) (scale_lower u))
  have pos := scale_pos u
  have dp : 0 < density L := lt_of_lt_of_le (by positivity) mass
  have s : (scale u:ℝ) ≤ signCost u := by
    unfold signCost; push_cast; nlinarith [show 0 ≤ (depth u:ℝ)*scale u by positivity]
  have p := pos.trans_le s
  apply plan.failure (sparseRate_mem u) (N := signCost u) _ _ dp _ new safe
  · unfold sparseRate; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  · unfold sparseRate; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht : 1/(scale u:ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨by positivity,(div_le_one pos).mpr (by linarith)⟩
  have tiny : A*(1/(scale u:ℝ)) ≤ 1/64 := by rw [← mul_div_assoc,div_le_iff₀ pos]; linarith
  have dec := mask_decay (t := (1/(scale u:ℝ))/2) (by linarith [ht.2]) (N := signCost u)
    (d := 4*depth u+4+4) (by unfold signCost; push_cast; field_simp; linarith [show (0:ℝ) ≤ depth u by positivity])
  have low : (2:ℝ)^(4*depth u+4)*(1-(1/(scale u:ℝ))/2)^signCost u ≤ 1/16 := by
    refine (mul_le_mul_of_nonneg_left dec (by positivity : (0:ℝ) ≤ 2^(4*depth u+4))).trans_eq ?_
    rw [pow_add _ (4*depth u+4) 4,← mul_assoc,← mul_pow]; norm_num
  have pack : (1/2:ℝ)^(4*depth u+4) ≤ density L/16 := by rw [pow_add]; linarith
  exact (plan.high_degree ht (4*depth u+4) (signCost u)).trans
    (by linarith [mul_le_mul_of_nonneg_right tiny dp.le,mul_le_mul_of_nonneg_right low dp.le])

end
end GeodesicConsensus
