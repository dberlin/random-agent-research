import RegularNoise
import EntropyBridge

noncomputable section
namespace GrowingBudget.Law.Noise
open Finset Real
open scoped Classical
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L)
  {x : Input m} (I J : Finset (Fin r)) {δ : ℝ}

/-- One fixed sum of child scores. `2*d` is the proposed merge penalty. -/
def fails (H n d : ℕ) (a : Pair m) : Prop :=
  μ.score H a I + μ.score H a J = n ∧ n + 2*d < μ.score H a (I ∪ J)

lemma score_lower {H : ℕ} (j : Fin m) (b : Bool) (hs : μ.score H (x,j) I < H) :
    1/(2:ℝ)^(μ.score H (x,j) I) ≤ μ.freq I x j b := by
  have hp := (exp_pos _).trans (μ.score_lt hs)
  apply le_trans _ (show μ.minority (x,j) I ≤ μ.freq I x j b by
    rw [μ.minority_freq]; cases b; exact min_le_right ..; exact min_le_left ..)
  have h : -log (μ.minority (x,j) I) / log 2 ≤ μ.score H (x,j) I := by
    unfold score at hs ⊢
    rw [ite_eq_right hp.ne', min_lt_iff] at hs
    rw [ite_eq_right hp.ne', min_eq_right ((hs.resolve_left (lt_irrefl _)).le)]
    exact Nat.le_ceil _
  rw [div_le_iff₀ (by positivity : 0 < log 2)] at h
  rw [← log_le_log_iff (by positivity) hp, one_div, log_inv, log_pow]
  linarith

lemma score_upper {H l : ℕ} (j : Fin m) (hs : l < μ.score H (x,j) I) :
    μ.minority (x,j) I ≤ 1/(2:ℝ)^l := by
  by_cases e : μ.minority (x,j) I = 0
  · rw [e]; positivity
  have hp : 0 < μ.minority (x,j) I := lt_of_le_of_ne (by unfold minority; positivity) (Ne.symm e)
  unfold score at hs
  rw [ite_eq_right e, lt_min_iff] at hs
  have hl := Nat.lt_ceil.mp hs.2
  rw [lt_div_iff₀ (by positivity : 0 < log 2)] at hl
  rw [← log_le_log_iff hp (by positivity), one_div,log_inv,log_pow]
  linarith

lemma score_cap (H : ℕ) (a : Pair m) : μ.score H a I ≤ H := by
  unfold score; split; exact le_rfl; exact min_le_left ..

def part (δ : ℝ) (x : Input m) (j : Fin m) := ∑ b, weight μ I J δ x j b

lemma unchanged (hx : x ∈ μ.X) (δ : ℝ) (j : Fin m) :
    0 < weight μ I J δ x j (x j) := by
  have hi := μ.freq_pos hx I j
  have hj := μ.freq_pos hx J j
  unfold weight step back
  simp only [ite_true,mul_one]
  split <;> positivity

lemma part_pos (hx : x ∈ μ.X) (δ : ℝ) (j : Fin m) : 0 < part μ I J δ x j :=
  (unchanged μ I J hx δ j).trans_le (single_le_sum (f := weight μ I J δ x j)
    (fun _ _ => sqrt_nonneg _) (mem_univ _))

lemma part_pair (x : Input m) (δ : ℝ) (j : Fin m) : part μ I J δ x j =
    weight μ I J δ x j (x j) + weight μ I J δ x j (!(x j)) := by
  unfold part; rw [Fintype.sum_bool]; cases x j <;> simp [add_comm]

lemma high_gain (j : Fin m) (hj : j ∈ μ.live)
    {H n d : ℕ} (hfail : fails μ I J H n d (x,j))
    (ed : δ = 1/(2:ℝ)^(n+2*d)) (hc : δ < μ.freq (I ∪ J) x j (x j)) :
    (δ*2^d/2) ≤ weight μ I J δ x j (!(x j)) := by
  have hlt := hfail.2.trans_le (score_cap μ (I ∪ J) H _)
  have he := hfail.1
  have lo := mul_le_mul (score_lower μ I (x:=x) (H:=H) j (!(x j)) (by omega))
    (score_lower μ J (x:=x) (H:=H) j (!(x j)) (by omega)) (by positivity) (μ.freq_nn ..)
  rw [one_div,one_div,← mul_inv,← pow_add,he] at lo
  have low : μ.freq (I ∪ J) x j (!(x j)) ≤ δ := by
    have h := score_upper μ (I ∪ J) (x:=x) j hfail.2
    rw [μ.minority_freq, ← ed] at h
    cases e : x j <;> simp [e] at hc ⊢ <;> rcases min_le_iff.mp h with h|h <;> linarith
  unfold weight back step
  simp only [ite_eq_left low, Bool.eq_not_self, ite_false, ite_eq_left hj]
  apply le_sqrt_of_sq_le
  have hp : 0 < δ := by rw [ed]; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo
    (by norm_num : 0 ≤ (1:ℝ)/2)) hp.le)
  rw [ed,pow_add, mul_comm 2 d, pow_mul]
  field_simp
  norm_num

lemma log_gain {g : ℝ} (h : 0 ≤ g) (h' : g ≤ 1) : g ≤ 2*log (1+g) := by
  have hp : 0 < 1+g := by positivity
  have l := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at l
  have m : (1+g)⁻¹ ≤ 1-g/2 := by rw [inv_le_iff_one_le_mul₀ hp]; nlinarith
  linarith

lemma bit_gain (hx : x ∈ μ.X) (j : Fin m) (hj : j ∈ μ.live) (H n d : ℕ)
    (ed : δ = 1/(2:ℝ)^(n+2*d)) :
    (if fails μ I J H n d (x,j) then δ*2^d/2 else 0) -
      (if μ.freq (I ∪ J) x j (x j) ≤ δ then 3 else 0) ≤
    2*log (part μ I J δ x j) - log (μ.freq I x j (x j)) - log (μ.freq J x j (x j)) := by
  have pos := part_pos μ I J hx δ j
  have a := μ.freq_pos hx I j
  have b := μ.freq_pos hx J j
  let g := δ*2^d/2
  have gn : 0 ≤ g := by unfold g; rw [ed]; positivity
  have gp : g ≤ 1 := by
    unfold g
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show d ≤ n+2*d by omega)
    rw [ed,one_div,inv_mul_eq_div]
    linarith [(div_le_one (by positivity : (0:ℝ) < 2^(n+2*d))).mpr h]
  let q := √(μ.freq I x j (x j) * μ.freq J x j (x j))
  have qp : 0 < q := sqrt_pos.mpr (mul_pos a b)
  have logq : 2*log q = log (μ.freq I x j (x j)) + log (μ.freq J x j (x j)) := by
    rw [← log_mul a.ne' b.ne', ← sq_sqrt (mul_pos a b).le, log_pow]; norm_num [q]
  by_cases rare : μ.freq (I ∪ J) x j (x j) ≤ δ
  · have h : q/2 ≤ part μ I J δ x j := by
      rw [part_pair]
      apply le_add_of_le_of_nonneg _ (sqrt_nonneg _)
      unfold weight back step
      simp only [ite_eq_left rare, ite_true, mul_one]
      apply le_sqrt_of_sq_le
      unfold q
      rw [div_pow,sq_sqrt (mul_pos a b).le]
      nlinarith
    have hl := log_le_log (half_pos qp) h
    rw [log_div qp.ne' (by norm_num)] at hl
    rw [ite_eq_left rare]
    change (if _ then g else _) - _ ≤ _
    split <;> linarith [log_two_le]
  · have base : weight μ I J δ x j (x j) = q := by simp [q,weight,step,back,rare]
    rw [ite_eq_right rare]
    by_cases hf : fails μ I J H n d (x,j)
    · have h : q*(1+g) ≤ part μ I J δ x j := by
        rw [part_pair,base,mul_add,mul_one]
        have q1 : q ≤ 1 := sqrt_le_one.mpr
          ((mul_le_of_le_one_left b.le (μ.freq_le hx I j _)).trans (μ.freq_le hx J j _))
        exact add_le_add le_rfl ((mul_le_of_le_one_left gn q1).trans
          (high_gain μ I J j hj hf ed (lt_of_not_ge rare)))
      have hl := log_le_log (mul_pos qp (by positivity)) h
      rw [log_mul qp.ne' (by positivity)] at hl
      rw [ite_eq_left hf]
      change g - _ ≤ _
      linarith [log_gain gn gp]
    · have h : q ≤ part μ I J δ x j := by
        rw [part_pair,base]; exact le_add_of_nonneg_right (sqrt_nonneg _)
      rw [ite_eq_right hf]
      linarith [log_le_log qp h]

/-- A rare realized symbol costs at most `2δ` in probability at each position. -/
lemma rare_sum (j : Fin m) (hd : 0 ≤ δ) :
    ∑ x ∈ μ.X, (if μ.freq I x j (x j) ≤ δ then (3:ℝ) else 0) ≤ (μ.X.card:ℝ)*(6*δ) := by
  rw [μ.redistribute I, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro z hz
  have cp := μ.cell_pos hz I
  let C := μ.cell z I
  let g := fun b => if μ.freq I z j b ≤ δ then (3:ℝ) else 0
  have eq (x) (hx : x ∈ C) : (if μ.freq I x j (x j) ≤ δ then (3:ℝ) else 0) = g (x j) := by
    simp only [g,freq,μ.cell_same hx]
    rfl
  have each (b : Bool) : (∑ x ∈ C.filter (fun x => x j = b), g (x j)) ≤ 3*δ*C.card := by
    rw [sum_congr rfl (fun x hx => congrArg g (mem_filter.mp hx).2), sum_const,nsmul_eq_mul]
    unfold g
    split
    · rename_i h
      have := (div_le_iff₀ cp).mp h
      unfold C
      linarith
    · simp; positivity
  rw [div_le_iff₀ cp,sum_congr rfl eq, ← sum_fiberwise_of_maps_to (t:=univ) (g:=fun x : Input m => x j)
    (fun _ _ => mem_univ _), Fintype.sum_bool]
  change _ ≤ 6*δ*C.card
  linarith only [each true, each false]

lemma part_off (hx : x ∈ μ.X) (hd : δ < 1) (j : Fin m) (hj : j ∉ μ.live) :
    part μ I J δ x j = 1 := by
  rw [part_pair]
  simp [weight,step,back,μ.freq_fixed hx _ hj, not_le.mpr hd,hj]

lemma code_pos (hx : x ∈ μ.X) (δ : ℝ) : 0 < code μ I J δ x :=
  mul_pos (sqrt_pos.mpr (mul_pos (μ.cell_pos hx I) (μ.cell_pos hx J)))
    (prod_pos fun j _ => part_pos μ I J hx δ j)

lemma gain_id (hx : x ∈ μ.X) (hd : δ < 1) :
    (∑ j ∈ μ.live, (2*log (part μ I J δ x j) - log (μ.freq I x j (x j)) -
      log (μ.freq J x j (x j)))) =
    2*log (code μ I J δ x) + -log (μ.reference (univ \ I) x) + -log (μ.reference (univ \ J) x) := by
  have ext : (∏ j ∈ μ.live, part μ I J δ x j) = ∏ j, part μ I J δ x j :=
    prod_subset (subset_univ _) (fun j _ hj => part_off μ I J hx hd j hj)
  have hI := μ.cell_pos hx I
  have hJ := μ.cell_pos hx J
  have hS := mul_pos hI hJ
  have lr (K : Finset (Fin r)) : log (μ.reference (univ \ K) x) =
      log (μ.cell x K).card + ∑ j ∈ μ.live, log (μ.freq K x j (x j)) := by
    unfold reference
    rw [show univ \ (univ \ K) = K by ext; simp]
    have e : ∀ j ∈ μ.live, μ.freq K x j (x j) ≠ 0 := fun j _ => (μ.freq_pos hx K j).ne'
    change log (((μ.cell x K).card:ℝ) * ∏ j ∈ μ.live, μ.freq K x j (x j)) = _
    rw [log_mul (μ.cell_pos hx K).ne' (prod_ne_zero_iff.mpr e),log_prod e]
  have pn : ∀ j ∈ μ.live, part μ I J δ x j ≠ 0 := fun j _ => (part_pos μ I J hx δ j).ne'
  change _ = 2*log (√(((μ.cell x I).card:ℝ) * (μ.cell x J).card) * ∏ j, part μ I J δ x j) + _ + _
  rw [← ext,log_mul (sqrt_pos.mpr hS).ne' (prod_ne_zero_iff.mpr pn),log_prod pn,
    log_sqrt hS.le, log_mul hI.ne' hJ.ne', lr, lr, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  ring

lemma log_code_sum (hd : 0 ≤ δ) :
    ∑ x ∈ μ.X, log (code μ I J δ x) ≤ (μ.X.card:ℝ) * (μ.live.card * δ) := by
  let u := μ.live.card * δ
  have e (x) (hx : x ∈ μ.X) : log (code μ I J δ x) - u ≤ code μ I J δ x / exp u - 1 := by
    have hp := code_pos μ I J hx δ
    have h := log_le_sub_one_of_pos (div_pos hp (exp_pos u))
    rwa [log_div hp.ne' (exp_pos u).ne', log_exp] at h
  have h := sum_le_sum e
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have bound := (div_le_iff₀ (exp_pos u)).mpr (code_mass μ I J hd)
  change _ ≤ (μ.X.card:ℝ) * u
  linarith

/-- Probability bound for one pair of groups and one sum of scores. -/
theorem bucket {H n d : ℕ} (hd : 0 < d) (hn : n + 2*d < H)
    (hi : μ.totalCorrelation (univ \ I) ≤ μ.X.card * ((μ.live.card:ℝ) / 2^H))
    (hj : μ.totalCorrelation (univ \ J) ≤ μ.X.card * ((μ.live.card:ℝ) / 2^H)) :
    (((μ.X ×ˢ μ.live).filter (fails μ I J H n d)).card:ℝ) ≤
      (μ.X.card:ℝ) * μ.live.card * 20 / 2^d := by
  let δ : ℝ := 1/2^(n+2*d)
  have dp : 0 < δ := by unfold δ; positivity
  have dm : δ < 1 := by
    unfold δ
    exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  let a := fun x j => if fails μ I J H n d (x,j) then δ*2^d/2 else 0
  let b := fun x j => if μ.freq (I ∪ J) x j (x j) ≤ δ then (3:ℝ) else 0
  have step (x) (hx : x ∈ μ.X) : (∑ j ∈ μ.live, a x j) - ∑ j ∈ μ.live, b x j ≤
      2*log (code μ I J δ x) + -log (μ.reference (univ \ I) x) + -log (μ.reference (univ \ J) x) := by
    rw [← sum_sub_distrib, ← gain_id μ I J hx dm]
    exact sum_le_sum (fun j hj => bit_gain μ I J hx j hj H n d rfl)
  have h := sum_le_sum step
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have rare : (∑ x ∈ μ.X, ∑ j ∈ μ.live, b x j) ≤ (μ.live.card:ℝ) * (μ.X.card*(6*δ)) := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => rare_sum μ (I ∪ J) j dp.le
  have count : (∑ x ∈ μ.X, ∑ j ∈ μ.live, a x j) =
      (((μ.X ×ˢ μ.live).filter (fails μ I J H n d)).card:ℝ) * (δ*2^d/2) := by
    rw [← nsmul_eq_mul, ← sum_const,sum_filter,sum_product]
  have scale : (μ.X.card:ℝ)*((μ.live.card:ℝ)/2^H) ≤ μ.X.card*(μ.live.card*δ) := by
    unfold δ
    rw [← div_eq_mul_one_div]
    gcongr
    norm_num
  rw [count] at h
  unfold totalCorrelation at hi hj
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ dp
  linarith only [h,hi,hj,rare,scale,log_code_sum μ I J dp.le]

#print axioms bucket
end GrowingBudget.Law.Noise
