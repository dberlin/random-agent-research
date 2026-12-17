import Scales

/-! Approximate and prescribed-bit recovery lower bounds on uniform distinct
unbalanced semiprimes. A single word is the special case of duplicated taps.
The circuit may be chosen with independent random coins before seeing N. -/
namespace ModularFactorBounds
open Real Filter Asymptotics Finset
open scoped Classical Topology
noncomputable section

variable {n p S d k l : ℕ} {α β ε θ δ ρ A : ℝ}

def allBits (k : ℕ) : Positions k k := Function.Embedding.refl _

/-- AND uses one OR gate and free input/output inversions. -/
theorem gate_and (a : Word l) :
    (!gate p false (fun i => !(a i))) = decide (∀ i, a i = true) := by
  apply Bool.eq_iff_iff.mpr
  simp [gate,anyBit]

theorem gate_mod (a : Word l) :
    gate p true a = true ↔ p ∣ (univ.filter (fun i => a i = true)).card := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [gate, ↓reduceIte, bit, sum_boole, decide_eq_true_eq]

def successCount (n : ℕ) (z : Positions l k) (ρ : ℝ) (out : Bool × Fin l → Signal) : ℕ :=
  ((promise n k).filter fun N => ∃ b : Bool,
    errors (fun i => out (b,i) N) (target z N.minFac) ≤ ρ*l).card

/-- The number of draws and their probabilities are arbitrary. A draw is a
whole circuit, not a function of the particular promised input. -/
def Recovery (p n S d : ℕ) (z : Positions l k) (ρ δ : ℝ) : Prop :=
  ∃ (q : ℕ) (μ : Fin q → ℝ) (out : Fin q → Bool × Fin l → Signal),
    (∀ j, 0 ≤ μ j) ∧ (∑ j, μ j) = 1 ∧ (∀ j, Circuit p n S d (out j)) ∧
    δ*(promise n k).card ≤ ∑ j, μ j * successCount n z ρ (out j)

theorem deterministic {z : Positions l k} {out : Bool × Fin l → Signal}
    (hc : Circuit p n S d out) (hs : Recovers n z ρ δ out) : Recovery p n S d z ρ δ := by
  refine ⟨1,fun _ => 1,fun _ => out,by simp,by simp,fun _ => hc,?_⟩
  simpa only [Fin.sum_univ_one,one_mul] using
    (show δ * _ ≤ (successCount n z ρ out : ℝ) from hs)

theorem one_word {z : Positions l k} {out : Fin l → Signal}
    (hc : Circuit p n S d out) (hs : δ*(promise n k).card ≤ (hits n z ρ out).card) :
    Recovery p n S d z ρ δ := by
  obtain ⟨G,net,hw⟩ := hc
  apply deterministic (out := fun i => out i.2) ⟨G,net,fun i => hw i.2⟩
  simpa [Recovers,hits] using hs

theorem fixed_draw {z : Positions l k} (hr : Recovery p n S d z ρ δ) :
    ∃ out, Circuit p n S d out ∧ Recovers n z ρ δ out := by
  obtain ⟨q,μ,out,hμ,ht,hc,hs⟩ := hr
  by_contra! hn
  have pos : ∃ j, 0 < μ j := by
    by_contra! he
    have : (∑ j, μ j) ≤ 0 := sum_nonpos fun j _ => he j
    linarith
  obtain ⟨j,hj⟩ := pos
  have hlt (i) : (successCount n z ρ (out i) : ℝ) < δ*(promise n k).card :=
    not_le.mp (hn _ (hc i))
  have h := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hμ i))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (hlt j) hj⟩
  rw [← sum_mul,ht,one_mul] at h
  exact h.not_ge hs

theorem randomized_finite [Fact p.Prime] {H w : ℕ} {z : Positions w k}
    (hk : 3 ≤ k) (hn : 4*k ≤ n) (hbig : 128*n^2 ≤ 2^(k-1)) (hlarge : 1048576*2^H ≤ n)
    (hδ : 0 < δ) (hθ : 0 < θ) (hθ' : θ < 1/2) (hgap : ρ + 2/(2:ℝ)^H ≤ θ)
    (hl : 0 < l) (hw : l ≤ w) (hent : log ((n:ℝ)^4/δ) ≤ l*entropyGap θ)
    (hs : Recovery p n S d z ρ δ) :
    √((n:ℝ)/k) ≤ 96 * p * l * (degreeBound p S d H : ℝ) := by
  obtain ⟨_,hc,hr⟩ := fixed_draw hs
  exact recovery_finite hk hn hbig hlarge hδ hθ hθ' hgap hl hw hent hc hr

/-- The error-count convention is precisely the claimed agreement fraction. -/
theorem agreement_iff (a b : Word l) : errors a b ≤ (1/2-ε)*l ↔
    (1/2+ε)*l ≤ ((univ.filter fun i => a i = b i).card : ℝ) := by
  have h : errors a b + ((univ.filter fun i => a i = b i).card : ℝ) = l := by
    unfold errors; rw [← sum_boole,← sum_add_distrib]
    have eq (i) : miss (a i) (b i) + (if a i = b i then (1:ℝ) else 0) = 1 := by
      unfold miss; split <;> norm_num
    simp [eq]
  constructor <;> intro <;> linarith

theorem exact_iff (a b : Word l) : errors a b ≤ (0:ℝ)*l ↔ a = b := by
  have h (i : Fin l) (_ : i ∈ (univ : Finset _)) : 0 ≤ miss (a i) (b i) := by
    unfold miss; split <;> norm_num
  have h0 : errors a b ≤ 0 ↔ errors a b = 0 :=
    ⟨fun he => le_antisymm he (sum_nonneg h), fun he => he.le⟩
  rw [zero_mul,h0,errors,sum_eq_zero_iff_of_nonneg h]
  simp [miss,funext_iff]

private theorem budget_ge_one {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n ∧ δ n ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ budget δ n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [budget,logBits,le_div_iff₀ log_two,one_mul]
  apply log_le_log (by norm_num)
  rw [le_div_iff₀ (hδ n).1]
  exact (mul_le_of_le_one_right (by norm_num) (hδ n).2).trans
    (hn'.trans (le_self_pow₀ (by linarith) (by decide)))

private theorem approx_scale [Fact p.Prime] (hd : 2 ≤ d) (hα : 0 < α) (hα' : α < 1)
    (hε : 0 < ε) {δ V : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hδ : ∀ n, 0 < δ n ∧ δ n ≤ 1) (hV : Tendsto V atTop atTop)
    (hwidth : ∀ C : ℝ, 0 < C → ∀ᶠ n in atTop, C*budget δ n ≤ width α n)
    (hscale : ∀ᶠ n in atTop, V n * budget δ n ≤ K * radius α n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      Recovery p n S d (allBits (width α n)) (1/2-ε) (δ n) → exp (c*scalePower d (V n)) ≤ S := by
  let θ := 1/2-min ε (1/2)/2
  have ht : 0 < min ε (1/2) := by positivity
  have hθ : 0 < θ := by unfold θ; linarith [min_le_right ε (1/2)]
  have hθ' : θ < 1/2 := by unfold θ; linarith
  have hρ : 1/2-ε < θ := by unfold θ; linarith [min_le_left ε (1/2)]
  have hg : 0 < entropyGap θ := sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith))
  let C := log 2 / entropyGap θ
  have hC : 0 < C := div_pos log_two hg
  let l (n) := ⌈C * budget δ n⌉₊
  have hparam : ∀ᶠ n : ℕ in atTop, 0 < δ n ∧ 0 < l n ∧ l n ≤ width α n ∧
      log ((n:ℝ)^4/δ n) ≤ l n * entropyGap θ ∧ V n*l n ≤ (C+1)*K*radius α n := by
    filter_upwards [budget_ge_one hδ,hwidth C hC,hV.eventually_ge_atTop 0,hscale] with n hu hk hv hs
    have hu' : 0 < budget δ n := by linarith
    refine ⟨(hδ n).1,Nat.ceil_pos.mpr (mul_pos hC hu'),Nat.ceil_le.mpr hk,?_,?_⟩
    · have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (C * budget δ n)) hg.le
      change _ ≤ (⌈C * budget δ n⌉₊:ℝ)*entropyGap θ
      apply le_trans _ h
      unfold C budget logBits
      have := log_two; field_simp; exact le_rfl
    · have hupp : (l n:ℝ) ≤ (C+1)*budget δ n := by
        have h : (l n:ℝ) < C*budget δ n+1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      nlinarith only [mul_le_mul_of_nonneg_left hupp hv,
        mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C+1)]
  obtain ⟨c,hc,hc'⟩ := scale_transfer (p := p) hd hα hα' hV (show 0 < (C+1)*K by positivity)
    hθ hθ' hρ hparam
  refine ⟨c,hc,?_⟩
  filter_upwards [hc'] with n h
  intro S hs; obtain ⟨out,hr,hs⟩ := fixed_draw hs
  exact h S _ out hr hs

/-- Theorem 1. Here k = ⌊n^α⌋, u = log₂(n⁴/δ) and radius = √(n/k).
The implicit Ω constant and threshold are uniform over all circuit choices. -/
theorem approximate_recovery_lower_bound [Fact p.Prime] (hd : 2 ≤ d)
    (hα : 0 < α) (hα' : α < 1) (hε : 0 < ε)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n ∧ δ n ≤ 1)
    (hu : budget δ =o[atTop] (fun n => min (width α n : ℝ) (radius α n))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      Recovery p n S d (allBits (width α n)) (1/2-ε) (δ n) →
      exp (c * scalePower d (radius α n / budget δ n)) ≤ S := by
  have small (C : ℝ) (hC : 0 < C) : ∀ᶠ n in atTop,
      C * budget δ n ≤ min (width α n : ℝ) (radius α n) := by
    filter_upwards [hu.def (inv_pos.mpr hC)] with n h
    have h0 : 0 ≤ min (width α n:ℝ) (radius α n) := le_min (by positivity) (sqrt_nonneg _)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,← div_eq_inv_mul,le_div_iff₀ hC] at h
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (le_abs_self _) hC.le).trans h
  have hV : Tendsto (fun n => radius α n / budget δ n) atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    filter_upwards [small (max b 1) (by positivity),budget_ge_one hδ] with n h hu'
    rw [le_div_iff₀ (by linarith : 0 < budget δ n)]
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith)).trans (le_min_iff.mp h).2
  refine approx_scale hd hα hα' hε (show (0:ℝ) < 1 by norm_num) hδ hV ?_ ?_
  · intro C hC; exact (small C hC).mono fun _ h => (le_min_iff.mp h).1
  · filter_upwards [budget_ge_one hδ] with n h
    rw [div_mul_cancel₀ _ (by linarith : budget δ n ≠ 0),one_mul]

/-- Stretched-exponential success for every exponent in the stated range. -/
theorem stretched_recovery_lower_bound [Fact p.Prime] (hd : 2 ≤ d)
    (hα : 0 < α) (hα' : α < 1) (hε : 0 < ε)
    (hβ : 0 < β) (hβ' : β < min α ((1-α)/2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      Recovery p n S d (allBits (width α n)) (1/2-ε) ((2:ℝ)^(-((n:ℝ)^β))) →
      exp (c*(n:ℝ)^(((1-α)/2-β)/(↑(d-1):ℝ))) ≤ S := by
  let δ (n : ℕ) := (2:ℝ)^(-((n:ℝ)^β))
  have hδ (n) : 0 < δ n ∧ δ n ≤ 1 := by
    unfold δ
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact neg_nonpos.mpr (by positivity))⟩
  have h2 := log_two
  have hu : ∀ᶠ n : ℕ in atTop, budget δ n ≤ 5*(n:ℝ)^β := by
    filter_upwards [log_smaller hβ (inv_pos.mpr h2),eventually_ge_atTop 1] with n hn hp
    have hn' : (0:ℝ) < n := by exact_mod_cast hp
    rw [← div_eq_inv_mul,div_le_iff₀ h2] at hn
    rw [budget,logBits,log_div (by positivity) (hδ n).1.ne',log_pow,div_le_iff₀ h2]
    unfold δ; rw [log_rpow (by norm_num)]; push_cast; linarith
  let V (n : ℕ) := (n:ℝ)^((1-α)/2-β)
  have hV : Tendsto V atTop atTop := power_grows (sub_pos.mpr (lt_min_iff.mp hβ').2)
  have hwidth (C : ℝ) (hC : 0 < C) : ∀ᶠ n in atTop, C*budget δ n ≤ width α n := by
    filter_upwards [hu,power_below_width hα (lt_min_iff.mp hβ').1 (C*5)] with n hn hw
    rw [mul_assoc] at hw; exact (mul_le_mul_of_nonneg_left hn hC.le).trans hw
  have hs : ∀ᶠ n in atTop, V n * budget δ n ≤ 5 * radius α n := by
    filter_upwards [hu,radius_lower hα,eventually_ge_atTop 1] with n hn hr hp
    have hn' : (0:ℝ) < n := by exact_mod_cast hp
    apply le_trans (mul_le_mul_of_nonneg_left hn (by unfold V; positivity : 0 ≤ V n))
    unfold V; rw [mul_left_comm,← Real.rpow_add hn',sub_add_cancel]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)
  obtain ⟨c,hc,h⟩ := approx_scale (p := p) hd hα hα' hε (by norm_num : (0:ℝ)<5) hδ hV hwidth hs
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  rw [div_eq_mul_inv ((1-α)/2-β),Real.rpow_mul (by positivity : (0:ℝ) ≤ n)]
  exact hn

/-- Title bound for k = ⌊n^(1/3)⌋ and success 2^(-n^(1/6)). -/
theorem cube_root_recovery [Fact p.Prime] (hd : 2 ≤ d) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      Recovery p n S d (allBits ⌊(n:ℝ)^(1/3:ℝ)⌋₊) (1/2-ε) ((2:ℝ)^(-((n:ℝ)^(1/6:ℝ)))) →
      exp (c*(n:ℝ)^((1:ℝ)/(6*(↑(d-1):ℝ)))) ≤ S := by
  have e : ((1-(1/3:ℝ))/2-1/6)/(↑(d-1):ℝ) = (1:ℝ)/(6*(↑(d-1):ℝ)) := by
    rw [div_mul_eq_div_div]; ring
  rw [← e]
  exact stretched_recovery_lower_bound hd (by norm_num) (by norm_num) hε
    (by norm_num) (by norm_num)

/-- Any prescribed set of this many distinct positions, in any order. -/
def prescribed (A : ℝ) (n : ℕ) := ⌈(A+5)*logBits n⌉₊

/-- Neither the uniform promise nor the set of possible position choices is
empty in the asymptotic regime. -/
theorem eventual_nonempty (hα : 0 < α) (hα' : α < 1) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, (promise n (width α n)).Nonempty ∧
      Nonempty (Positions (prescribed A n) (width α n)) := by
  have h2 := log_two
  filter_upwards [growth_conditions hα hα' 0,
    log_smaller (show 0 < α/2 by linarith) (show 0 < (A+5)/log 2 by positivity),
    power_below_width hα (show α/2 < α by linarith) 1] with n hg hl hw
  obtain ⟨hk,hn,hbig,_⟩ := hg
  constructor
  · have h := promise_card hk (by omega) hbig
    rw [← card_pos]
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
    exact (show 0 < (2:ℕ)^n by positivity).not_ge h
  · apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_fin,prescribed,Nat.ceil_le]
    rw [div_mul_eq_mul_div,mul_div_assoc] at hl
    rw [one_mul] at hw
    exact hl.trans hw

private theorem small_entropy (hA : 0 ≤ A) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ (A+4)*log 2 ≤ (A+5)*entropyGap θ := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), binEntropy t < log 2 / (A+5) := by
    have h0 : binEntropy 0 < log 2 / (A+5) := by
      rw [binEntropy_zero]; exact div_pos log_two (by positivity)
    exact ((binEntropy_continuous.tendsto 0).eventually_lt_const h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ,hθ,h'⟩ := (h.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)))).exists
  rw [lt_div_iff₀ (by positivity : 0 < A+5)] at hθ
  refine ⟨θ,h'.1,h'.2,?_⟩
  unfold entropyGap; linarith

private theorem ratio_grows (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun n : ℕ => radius α n/log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [log_smaller (show 0 < (1-α)/2 by linarith)
    (show 0 < max b 1 by positivity),radius_lower hα,log_grows.eventually_gt_atTop 0]
    with n h hr hn
  rw [le_div_iff₀ hn]
  exact (mul_le_mul_of_nonneg_right (le_max_left ..) hn.le).trans (h.trans hr)

/-- Exact prescribed-bit corollary, with the stated +5 in the ceiling.
The choice of positions can vary with n and even with the circuit. -/
theorem prescribed_recovery_lower_bound [Fact p.Prime] (hd : 2 ≤ d)
    (hα : 0 < α) (hα' : α < 1) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      ∀ z : Positions (prescribed A n) (width α n),
      Recovery p n S d z 0 ((n:ℝ)^(-A)) →
      exp (c*scalePower d (radius α n/log n)) ≤ S := by
  obtain ⟨θ,hθ,hθ',hg⟩ := small_entropy hA
  let K := (A+5)/log 2 + 1
  have h2 := log_two
  have hK : 0 < K := by unfold K; positivity
  let V (n : ℕ) := radius α n/log n
  let δ (n : ℕ) := (n:ℝ)^(-A)
  have hparam : ∀ᶠ n : ℕ in atTop, 0 < δ n ∧ 0 < prescribed A n ∧
      prescribed A n ≤ prescribed A n ∧
      log ((n:ℝ)^4/δ n) ≤ prescribed A n*entropyGap θ ∧
      V n * prescribed A n ≤ K*radius α n := by
    filter_upwards [log_grows.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hlog hp
    have hn : (0:ℝ) < n := by exact_mod_cast hp
    have hp' : 0 < log n := by linarith
    have hy : 0 < (A+5)*logBits n := mul_pos (by positivity) (div_pos hp' h2)
    refine ⟨by unfold δ; positivity,Nat.ceil_pos.mpr hy,le_rfl,?_,?_⟩
    · have hpos : 0 ≤ entropyGap θ :=
        sub_nonneg.mpr binEntropy_le_log_two
      apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil ((A+5)*logBits n)) hpos)
      unfold δ logBits
      rw [log_div (by positivity) (by positivity), log_pow, log_rpow hn]; push_cast
      field_simp
      linarith only [hg]
    · have hu : (prescribed A n:ℝ) ≤ K*log n := by
        have h : (prescribed A n:ℝ) < (A+5)*logBits n+1 := Nat.ceil_lt_add_one hy.le
        unfold K; unfold logBits at h
        rw [add_mul,div_mul_eq_mul_div,one_mul]
        rw [← mul_div_assoc] at h
        linarith
      have hr : 0 ≤ radius α n := sqrt_nonneg _
      unfold V
      apply le_trans (mul_le_mul_of_nonneg_left hu (div_nonneg hr hp'.le))
      rw [mul_left_comm,div_mul_cancel₀ _ hp'.ne']
  obtain ⟨c,hc,h⟩ := scale_transfer (p := p) hd hα hα' (ratio_grows hα hα') hK
    hθ hθ' (show 0 < θ from hθ) hparam
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro S z hs; obtain ⟨out,hr,hs⟩ := fixed_draw hs
  exact hn S z out hr hs

theorem cube_root_prescribed [Fact p.Prime] (hd : 2 ≤ d) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : ℕ,
      ∀ z : Positions (prescribed A n) ⌊(n:ℝ)^(1/3:ℝ)⌋₊,
      Recovery p n S d z 0 ((n:ℝ)^(-A)) →
      exp (c*scalePower d ((n:ℝ)^(1/3:ℝ)/log n)) ≤ S := by
  obtain ⟨c,hc,h⟩ := prescribed_recovery_lower_bound (p := p) hd
    (show (0:ℝ)<1/3 by norm_num) (by norm_num) hA
  refine ⟨c,hc,?_⟩
  filter_upwards [h,radius_lower (show (0:ℝ)<1/3 by norm_num),log_grows.eventually_gt_atTop 0]
    with n hn hr hp
  rw [show ((1:ℝ)-1/3)/2 = 1/3 by norm_num] at hr
  intro S z hs
  exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hr hp.le) (by positivity)) hc.le))
    (hn S z hs)

/-- No polynomial-size family reaches the success threshold in the title. -/
theorem polynomial_size_exclusion [Fact p.Prime] (hd : 2 ≤ d) (hε : 0 < ε)
    (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, (S:ℝ) ≤ (n:ℝ)^A →
      ¬ Recovery p n S d (allBits ⌊(n:ℝ)^(1/3:ℝ)⌋₊) (1/2-ε) ((2:ℝ)^(-((n:ℝ)^(1/6:ℝ)))) := by
  obtain ⟨c,hc,h⟩ := cube_root_recovery (p := p) hd hε
  have hj : 0 < d-1 := by omega
  let γ := (1:ℝ)/(6*(↑(d-1):ℝ))
  have hγ : 0 < γ := by unfold γ; positivity
  filter_upwards [h,log_smaller hγ (show 0 < (A+1)/c by positivity),
    log_grows.eventually_gt_atTop 0,eventually_ge_atTop 1] with n hn hlog hp hn'
  intro S hS hs
  have h0 : (0:ℝ) < n := by exact_mod_cast hn'
  have he : exp (c*(n:ℝ)^γ) ≤ (n:ℝ)^A := (hn S hs).trans hS
  rw [rpow_def_of_pos h0 A, exp_le_exp] at he
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hlog
  linarith

#print axioms recovery_finite
#print axioms randomized_finite
#print axioms gate_and
#print axioms gate_mod
#print axioms eventual_nonempty
#print axioms deterministic
#print axioms one_word
#print axioms agreement_iff
#print axioms exact_iff
#print axioms prescribed_recovery_lower_bound
#print axioms cube_root_prescribed
#print axioms polynomial_size_exclusion
#print axioms approximate_recovery_lower_bound
#print axioms stretched_recovery_lower_bound
#print axioms cube_root_recovery

end
end ModularFactorBounds
