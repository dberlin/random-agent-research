module
public import Estimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace BinaryBound
open Filter Asymptotics Real
open scoped Classical Topology

variable {n s q : ℕ}

def group (s : ℕ) := (s+59)/60

theorem ceil_group (s : ℕ) : s ≤ top (group s) ∧ top (group s) ≤ s+59 := by unfold top group; omega

private theorem extra {s m a : ℝ} (p : 0<s) (h : s ≤ m) (e : m ≤ s+a) (b : a≤s) (l : 0≤log s) :
    m*log m ≤ s*log s + a*log s + 2*a := by
  have w := log_le_sub_one_of_pos (div_pos (p.trans_le h) p)
  rw [log_div (by linarith) p.ne'] at w
  have u := mul_le_mul_of_nonneg_right w p.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne'] at u
  have r := sub_nonneg.mpr (log_le_log p h)
  nlinarith [mul_le_mul_of_nonneg_right (show m ≤ 2*s by linarith) r, mul_le_mul_of_nonneg_right e l]

theorem estimate (hp : 0<s) (hq : top (group s)<q) (he : q ≤ s^2)
    (small : 1200+((n:ℝ)+70)*(log s+10) ≤ 0.0001*s) :
    log (budget n q (group s):ℝ) ≤ s*log s + 1.8057*s*log 2 := by
  obtain ⟨a,b⟩ := ceil_group s
  have l := log_natCast_nonneg s
  have z := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) l
  have hn : 100*n ≤ group s := by
    have g : 6000*(n:ℝ) ≤ s := by linarith
    have w : 6000*n ≤ s := by exact_mod_cast g
    unfold top at a; omega
  have r := budget_log hn hq
  have qc : (q:ℝ)≤(s:ℝ)^2 := by exact_mod_cast he
  have qpos : 0 < q := by omega
  have gl := log_le_log (by positivity) qc
  rw [log_pow,Nat.cast_ofNat] at gl
  have x : (s:ℝ) ≤ top (group s) := by exact_mod_cast a
  have y : (top (group s):ℝ) ≤ s+59 := by exact_mod_cast b
  have t := extra (m:=(n:ℝ)+top (group s)+1) (a:=(n:ℝ)+60) (by positivity : 0 < (s:ℝ))
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by linarith) (by linarith) l
  have g := mul_le_mul_of_nonneg_right y (log_pos (by norm_num : (1:ℝ)<2)).le
  have d := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) s)
  linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000),Nat.cast_nonneg (α:=ℝ) n]

noncomputable def M (n s : ℕ) := (Finset.univ.filter (fun f : Table n => Circuit s f)).card

theorem count_le_radix (hn : 3 ≤ n) (hq : top (group s)<q) : M n s ≤ budget n q (group s) := by
  apply le_trans _ (Finset.card_range (budget n q (group s))).le
  apply le_trans _ (Finset.card_image_le (f:=decode n q))
  apply Finset.card_le_card
  intro f u
  obtain ⟨z,hz,w⟩ := cover hn (ceil_group s).1 hq (Finset.mem_filter.mp u).2
  exact Finset.mem_image.mpr ⟨z,Finset.mem_range.mpr hz,w⟩

theorem count_le (hn : 3 ≤ n) (s : ℕ) : M n s ≤ budget n (s+60) (group s) :=
  count_le_radix hn (by have := ceil_group s; omega)

private theorem negligible (C : ℝ) (hC : 0≤C) :
    ∀ᶠ s : ℕ in atTop,1200+(C*log s+70)*(log s+10) ≤ 0.0001*s := by
  have e := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).pow (n:=2) (by omega)
  have a := (e.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show 0<(0.0001:ℝ)/(1200+(C+70)*11) by positivity)
  filter_upwards [a,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)] with s y l
  change 1≤log (s:ℝ) at l
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log (s:ℝ))),
    ← sqrt_eq_rpow,sq_sqrt (Nat.cast_nonneg s),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s)] at y
  rw [div_mul_eq_mul_div,(le_div_iff₀ (by positivity))] at y
  have v := mul_le_mul (show C*log s + 70 ≤ (C+70)*log s by linarith)
    (show log s+10 ≤ 11*log s by linarith) (by linarith) (by positivity)
  nlinarith [show 1≤log (s:ℝ)^2 by nlinarith]

/-- Stronger than the asserted little-o remainder: it can be taken to be
identically zero, with slack in the rounded linear coefficient. -/
theorem function_count (arity : ℕ → ℕ)
    (h : (fun s => (arity s:ℝ)) =O[atTop] fun s => logb 2 (s:ℝ)) :
    ∀ᶠ s : ℕ in atTop, logb 2 (M (arity s) s:ℝ) ≤ s*logb 2 (s:ℝ)+1.806*s := by
  obtain ⟨C,hC,v⟩ := h.exists_pos
  have p := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [v.bound,negligible (C/log 2) (by positivity),eventually_ge_atTop 100] with s hs hsmall large
  have sl := log_natCast_nonneg s
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),logb,abs_of_nonneg (div_nonneg sl p.le)] at hs
  have e : (arity s:ℝ)≤ C/log 2 * log s := by convert hs using 1; ring
  have j : 1200+((arity s:ℝ)+70)*(log s+10) ≤ 0.0001*s := by
    apply le_trans _ hsmall; gcongr
  have ss : (100:ℝ)≤s := by exact_mod_cast large
  unfold logb; rw [div_le_iff₀ p]
  by_cases m : M (arity s) s=0
  · rw [m,Nat.cast_zero,log_zero]; positivity
  have mp : 0<(M (arity s) s:ℝ) := by positivity
  by_cases hn : 3≤arity s
  · have q := estimate (n:=arity s) (q:=s+60) (by omega) (by have := ceil_group s; omega) (by nlinarith) j
    have z := log_le_log mp (Nat.cast_le.mpr (count_le hn s))
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ p.ne']
    exact z.trans (q.trans (by gcongr; norm_num))
  · have b : M (arity s) s ≤ 2^2^arity s := by
      unfold M; exact le_trans (Finset.card_filter_le ..) (by simp [Table])
    have g : (M (arity s) s:ℝ) ≤ 16 := by
      have u : 2^2^arity s ≤ 16 := by interval_cases arity s <;> norm_num
      exact_mod_cast b.trans u
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ p.ne']
    apply (log_le_sub_one_of_pos mp).trans
    nlinarith [log_two_gt_d9,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) sl]

noncomputable def denominator (n : ℕ) : ℝ := n - logb 2 n + 1.806
noncomputable def cutoff (n : ℕ) := ⌊(2:ℝ)^n / denominator n⌋₊

def decoder (n : ℕ) (x : BitVec (2^n-1)) : Table n := decode n (2^n+1) x.toNat

private theorem cut_bounds : ∀ᶠ n : ℕ in atTop,
    1000000 ≤ n ∧ 0.99999*n ≤ denominator n ∧ denominator n ≤ 2*n ∧ n^3 ≤ cutoff n := by
  have a := (isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (by norm_num : (0:ℝ)<0.000001)
  have b := (tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<0.5))
  filter_upwards [a,b,eventually_ge_atTop 1000000] with n l e h
  have m : (1000000:ℝ)≤n := by exact_mod_cast h
  simp only [Function.comp_apply,id,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),abs_of_nonneg (log_natCast_nonneg _)] at l
  have r : logb 2 (n:ℝ) ≤ 0.00001*n := by
    rw [logb,div_le_iff₀ (by linarith [log_two_gt_d9])]; nlinarith [log_two_gt_d9]
  have u : 0.99999*n ≤ denominator n := by unfold denominator; linarith
  have v : denominator n ≤ 2*n := by unfold denominator; linarith [logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : (1:ℝ)≤n)]
  refine ⟨h,u,v,Nat.le_floor ?_⟩
  rw [le_div_iff₀ (by linarith),Nat.cast_pow]
  change (n:ℝ)^4 / 2^n < 0.5 at e
  rw [div_lt_iff₀ (by positivity)] at e
  apply (mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ)≤(n:ℝ)^3)).trans; linarith

theorem budget_slack : ∀ᶠ n : ℕ in atTop,
    3≤n ∧ top (group (cutoff n)) < 2^n+1 ∧
    log (budget n (2^n+1) (group (cutoff n)):ℝ) ≤ 2^n*log 2 - 0.0001*cutoff n := by
  filter_upwards [cut_bounds] with n h
  obtain ⟨hn,d,e,s⟩ := h
  let m := cutoff n
  have nr : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have t : (n:ℝ)^3 ≤ m := by exact_mod_cast s
  have big : (1000000:ℝ)*n ≤ m := by nlinarith [mul_nonneg (sub_nonneg.mpr nr) (show (0:ℝ)≤(n:ℝ)^2 by positivity)]
  have p : 0 < (m:ℝ) := by linarith
  have dp : 0<denominator n := by linarith
  have b : (m:ℝ) * denominator n ≤ 2^n := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
  have g : (m:ℝ)+60 ≤ 2^n := by nlinarith
  have q : top (group m)<2^n+1 := by
    have h : m+60≤2^n := by exact_mod_cast g
    have := ceil_group m; omega
  refine ⟨by omega,q,?_⟩
  have z : (2:ℝ)^n < (m+1:ℝ)*denominator n := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)
  have u : (2:ℝ)^n+1 ≤ (m:ℝ)^2 := by nlinarith
  have lm := log_le_log p (show (m:ℝ) ≤ (2:ℝ)^n/denominator n from (le_div_iff₀ dp).mpr b)
  rw [log_div (by positivity) dp.ne', log_pow] at lm
  have r : log (n:ℝ) - log (denominator n) ≤ 0.0001 := by
    have t := log_le_sub_one_of_pos (div_pos np dp)
    rw [log_div np.ne' dp.ne'] at t
    have a : (n:ℝ)/denominator n ≤ 1.0001 := (div_le_iff₀ dp).mpr (by linarith)
    linarith
  have ml : log m ≤ (n:ℝ) := by nlinarith [log_natCast_nonneg n,log_two_lt_d9]
  have er : 1200+((n:ℝ)+70)*(log m+10) ≤ 0.0001*m := by
    have w : (1000000:ℝ)*n^2 ≤ (n:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right nr (sq_nonneg (n:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left ml (by positivity : (0:ℝ)≤n+70)]
  have y := estimate (n:=n) (s:=m) (by exact_mod_cast p) q (by exact_mod_cast u) er
  have L := log_pos (by norm_num : (1:ℝ)<2)
  have diff : log m + 1.8057*log 2 ≤ denominator n * log 2 - 0.0001 := by
    unfold denominator logb; rw [add_mul,sub_mul,div_mul_cancel₀ _ L.ne']; linarith [log_two_gt_d9]
  have a := mul_le_mul_of_nonneg_left diff p.le
  have v := mul_le_mul_of_nonneg_right b L.le
  change log (budget n (2^n+1) (group m):ℝ) ≤ 2^n*log 2 - 0.0001*m
  linarith only [a,v,y]

theorem cutoff_atTop : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁:=id) ?_ tendsto_id
  filter_upwards [cut_bounds] with n h
  exact (Nat.le_self_pow (by decide : 3≠0) n).trans h.2.2.2

theorem budget_fits : ∀ᶠ n : ℕ in atTop,
    3≤n ∧ top (group (cutoff n)) < 2^n+1 ∧ budget n (2^n+1) (group (cutoff n)) ≤ 2^(2^n-1) := by
  filter_upwards [budget_slack,cutoff_atTop.eventually (eventually_ge_atTop 10000)] with n h big
  refine ⟨h.1,h.2.1,?_⟩
  have u : (10000:ℝ)≤cutoff n := by exact_mod_cast big
  have fin : (budget n (2^n+1) (group (cutoff n)):ℝ) ≤ 2^(2^n-1 : ℕ) := by
    rw [← log_le_log_iff (by unfold budget; positivity) (by positivity),log_pow,Nat.cast_sub (Nat.one_le_pow n 2 (by decide))]
    push_cast
    linarith [log_two_lt_d9,h.2.2]
  exact_mod_cast fin

/-- The denominator counts all Boolean functions on named binary inputs,
not just the image of the decoder. -/
noncomputable def fraction (n : ℕ) : ℝ :=
  (M n (cutoff n):ℝ) / Fintype.card (Table n)

theorem fraction_exp : ∀ᶠ n : ℕ in atTop, fraction n ≤ exp (-(0.0001*cutoff n)) := by
  filter_upwards [budget_slack] with n h
  have p : (0:ℝ)<budget n (2^n+1) (group (cutoff n)) := by unfold budget; positivity
  have t := Real.exp_le_exp.mpr h.2.2
  rw [exp_log p,sub_eq_add_neg,exp_add,show (2:ℝ)^n=↑((2:ℕ)^n) by simp,← log_pow] at t
  have card : Fintype.card (Table n)=2^2^n := by simp [Table]
  unfold fraction
  rw [card,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity),mul_comm]
  rw [exp_log (by positivity)] at t
  exact (Nat.cast_le.mpr (count_le_radix h.1 h.2.1)).trans t

theorem fraction_bound : ∀ᶠ n : ℕ in atTop, fraction n ≤ (2:ℝ)^(-(cutoff n:ℝ)/10000) := by
  filter_upwards [fraction_exp] with n h
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  refine h.trans (exp_le_exp.mpr ?_)
  nlinarith [log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) (cutoff n)]

theorem fraction_tendsto_zero : Tendsto fraction atTop (𝓝 0) := by
  have h : Tendsto (fun n => (cutoff n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp cutoff_atTop
  have g := h.const_mul_atTop (by norm_num : (0:ℝ)<0.0001)
  have small : Tendsto (fun n => -(0.0001*cutoff n:ℝ)) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [g.eventually (eventually_ge_atTop (-b))] with n e
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp small) (Eventually.of_forall fun n => by unfold fraction; positivity)
    fraction_exp

theorem hard_fraction_tendsto_one : Tendsto (fun n => 1-fraction n) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub fraction_tendsto_zero

theorem decoder_covers : ∀ᶠ n : ℕ in atTop, ∀ f : Table n,Circuit (cutoff n) f →
    ∃ x : BitVec (2^n-1),decoder n x=f := by
  filter_upwards [budget_fits] with n h f g
  obtain ⟨z,w,t⟩ := cover h.1 (ceil_group _).1 h.2.1 g
  exact ⟨BitVec.ofNat _ z,by rw [decoder,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (w.trans_le h.2.2),t]⟩

#print axioms function_count
#print axioms budget_fits
#print axioms decoder_covers
#print axioms fraction_bound
#print axioms fraction_tendsto_zero
#print axioms hard_fraction_tendsto_one
end BinaryBound
