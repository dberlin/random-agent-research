import Columns

noncomputable section
namespace ResidueMatching
open Finset Real
variable {n X Q r : ℕ} {w : ℕ → ℝ}

/-- The reserve set and its density, without the common window. -/
def A (n x : ℕ) : Prop := ∃ p ∈ band n, p^2 ∣ x
def B (n x : ℕ) : ℝ := (∑ p ∈ band n, hit (p^2) x) / (n:ℝ)^2

def H (R : Finset ℕ) (b : ℕ → ℝ) (x : ℕ) : ℝ := ∑ r ∈ R, b r * (r * hit r x)

structure Mixture (X : ℕ) (R : Finset ℕ) (b : ℕ → ℝ) : Prop where
  primes : ∀ r ∈ R, largePrime X r
  nonneg : ∀ r ∈ R, 0 ≤ b r
  total : ∑ r ∈ R, b r = 1

variable {R : Finset ℕ} {b : ℕ → ℝ}
lemma hit_nn (d x) : 0 ≤ hit d x := by unfold hit; split <;> norm_num
lemma H_nn (hb : Mixture X R b) (x : ℕ) : 0 ≤ H R b x :=
  sum_nonneg fun r hr => mul_nonneg (hb.nonneg r hr) (mul_nonneg (by positivity) (hit_nn r x))
lemma B_nn (n x : ℕ) : 0 ≤ B n x :=
  div_nonneg (sum_nonneg fun p _ => hit_nn (p^2) x) (by positivity)
lemma B_off {x : ℕ} (h : ¬ A n x) : B n x = 0 := by
  unfold B; rw [sum_eq_zero,zero_div]
  exact fun p hp => by simp [hit, show ¬ p^2 ∣ x from fun he => h ⟨p,hp,he⟩]
lemma B_on {x : ℕ} (h : A n x) : 1/(n:ℝ)^2 ≤ B n x := by
  obtain ⟨p,hp,hx⟩ := h
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : hit (p^2) x = 1 := by simp [hit,hx]
  exact h1.ge.trans (single_le_sum (f:=fun p => hit (p^2) x) (fun _ _ => hit_nn _ _) hp)
lemma B_le (hn : 0 < n) (x : ℕ) : B n x ≤ 1/n := by
  have h := sum_le_card_nsmul (band n) (fun p => hit (p^2) x) 1
    (fun _ _ => by unfold hit; split <;> norm_num)
  simp only [nsmul_eq_mul,mul_one] at h
  refine (div_le_div_of_nonneg_right (h.trans (by exact_mod_cast card_band n :
    ((band n).card:ℝ) ≤ n)) (sq_nonneg (n:ℝ))).trans_eq ?_
  field_simp

private lemma count_hit (s : Scale n X Q) {p : ℕ} (hp : p ∈ band n) :
    ∑ x ∈ segment X, hit (p^2) x ≤ (X:ℝ)/n^2 := by
  obtain ⟨hl,_,pr⟩ := mem_band.mp hp
  let t := (segment X).filter fun x => p^2 ∣ x
  have key (x) (hx : x ∈ t) : 1 ≤ x / p^2 ∧ x / p^2 ≤ X / p^2 := by
    obtain ⟨h,hd⟩ := mem_filter.mp hx
    rw [segment,mem_Ico] at h
    have hpos : 0 < x := by have := s.enough; have := s.np; omega
    exact ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos pr.pos 2), Nat.div_le_div_right h.2.le⟩
  have hc : t.card ≤ (Icc 1 (X/p^2)).card := by
    apply card_le_card_of_injOn (fun x => x/p^2) (fun x hx => mem_Icc.mpr (key x hx))
    intro x hx y hy hxy
    have hx' : p^2 ∣ x := (mem_filter.mp hx).2
    have hy' : p^2 ∣ y := (mem_filter.mp hy).2
    exact (Nat.div_mul_cancel hx').symm.trans
      ((congrArg (fun j => j*p^2) hxy).trans (Nat.div_mul_cancel hy'))
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hle : t.card*n^2 ≤ X := by
    refine (Nat.mul_le_mul hc (Nat.pow_le_pow_left hl.le _)).trans
      (Nat.div_mul_le_self _ _)
  have hn := s.np
  rw [le_div_iff₀ (by positivity)]
  simpa [t,hit,← sum_filter] using (show (t.card:ℝ)*n^2 ≤ X by exact_mod_cast hle)

lemma B_sum (s : Scale n X Q) : ∑ x ∈ segment X, B n x ≤ (X:ℝ)/n^3 := by
  have hn := s.np
  unfold B; rw [← sum_div,sum_comm]
  have h := sum_le_card_nsmul (band n) (fun p => ∑ x ∈ segment X, hit (p^2) x)
    ((X:ℝ)/n^2) (fun _ hp => count_hit s hp)
  rw [nsmul_eq_mul] at h
  refine (div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_band n : ((band n).card:ℝ) ≤ n) (by positivity)))
    (sq_nonneg (n:ℝ))).trans_eq ?_
  field_simp

lemma large_gt (s : Scale n X Q) (hr : largePrime X r) : Q < r ∧ 4*n^2 < r := by
  have hn := s.nr
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast s.qpos
  have hn3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hn 3
  have h1 := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (n:ℝ)^3)
  have h2 := mul_le_mul_of_nonneg_left hn3 (by positivity : 0 ≤ (Q:ℝ))
  have h3 : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
  constructor
  · exact_mod_cast (show (Q:ℝ) < r by linarith [hr.2.1,s.cut])
  · exact_mod_cast (show 4*(n:ℝ)^2 < r by linarith [hr.2.1,s.cut])

private lemma single_AP (s : Scale n X Q) (hw : Window n X w) (hr : largePrime X r)
    (a : F Q) {d : ℕ} (hd : 0 < d) (hdn : d ≤ 4*n^2) :
    ‖AP X w a d - r * AP X w a (r*d)‖ ≤ 1/2 := by
  have hk := (den_bounds a).1
  have hq := (den_bounds a).2
  have h1 := (AP_est hw (cycle a) hk hd (s.small hq hdn)).trans (s.err (s.dsmall hdn))
  have hprod := s.product hq hr.2.2 hdn
  have hrd : r*d ≤ X := (Nat.le_mul_of_pos_left _ (show 0 < 4096*n*den a by have := s.np; positivity)).trans
    (by simpa only [mul_assoc] using hprod)
  have h2 := (AP_est hw (cycle a) hk (mul_pos hr.1.pos hd) hprod).trans (s.err hrd)
  have cop := (hr.1.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hk (hq.trans_lt (large_gt s hr).1))).symm
  have he : (a:ℂ)^(r*d) = 1 ↔ (a:ℂ)^d = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨cop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  simp only [he,Nat.cast_mul] at h2
  have h := (norm_sub_le_norm_sub_add_norm_sub ((d:ℂ)*AP X w a d)
    (if (a:ℂ)^d = 1 then (lengthR X:ℂ) else 0) ((r:ℂ)*d*AP X w a (r*d)))
  rw [norm_sub_rev] at h2
  have hle := h.trans (add_le_add h1 h2)
  rw [show (d:ℂ)*AP X w a d - r*d*AP X w a (r*d) = d*(AP X w a d - r*AP X w a (r*d))
    by ring, norm_mul, Complex.norm_natCast] at hle
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hd : (1:ℝ) ≤ d)).trans
    (hle.trans_eq (by norm_num))

/-- Linearize the discrepancy in the multiplier, so the same progression
estimate applies to the reserve and to the unrestricted term. -/
def test (X : ℕ) (w : ℕ → ℝ) (z : ℂ) : (ℕ → ℝ) →ₗ[ℝ] ℂ where
  toFun f := moment X (fun x => (w x:ℂ) * f x) z
  map_add' f g := by simp [moment,mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [moment,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      Complex.real_smul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private lemma mixture_AP (s : Scale n X Q) (hw : Window n X w) (hb : Mixture X R b)
    (a : F Q) {d : ℕ} (hd : 0 < d) (hdn : d ≤ 4*n^2) :
    ‖test X w a (hit d * (1-H R b))‖ ≤ 1/2 := by
  have he : hit d * (1-H R b) = ∑ r ∈ R, b r • (hit d - (r:ℝ) • hit (r*d)) := by
    ext x
    simp only [Pi.mul_apply, Pi.sub_apply,Pi.one_apply, Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_sub, mul_one, H, mul_sum]
    have h1 : hit d x = ∑ r ∈ R, b r * hit d x := by rw [← sum_mul,hb.total,one_mul]
    conv_lhs => lhs; rw [h1]
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro r hr
    have cop := (hb.primes r hr).1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hd (hdn.trans_lt (large_gt s (hb.primes r hr)).2))
    have hm : hit (r*d) x = hit r x * hit d x := by
      have iff : r*d ∣ x ↔ r ∣ x ∧ d ∣ x := ⟨fun h => ⟨dvd_of_mul_right_dvd h,
        dvd_of_mul_left_dvd h⟩, fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases h : r ∣ x <;> by_cases h' : d ∣ x <;> simp [hit,iff,h,h']
    rw [hm]; ring
  rw [he,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ R, b r * (1/2) := by
      apply sum_le_sum; intro r hr
      rw [map_smul,map_sub,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb.nonneg r hr),
        Complex.real_smul,Complex.ofReal_natCast]
      exact mul_le_mul_of_nonneg_left (single_AP s hw (hb.primes r hr) a hd hdn) (hb.nonneg r hr)
    _ = _ := by rw [← sum_mul,hb.total,one_mul]

def initial (n : ℕ) (R : Finset ℕ) (b : ℕ → ℝ) (x : ℕ) :=
  B n x + (1-B n x)*H R b x

def residual (n X : ℕ) (w : ℕ → ℝ) (R : Finset ℕ) (b : ℕ → ℝ) (a : F Q) :=
  (∑ x ∈ segment X, (a:ℂ)^x) - test X w a (initial n R b)

private lemma initial_error (s : Scale n X Q) (hw : Window n X w) (hb : Mixture X R b)
    (a : F Q) : ‖test X w a 1 - test X w a (initial n R b)‖ ≤ 1 := by
  have hn := s.np
  let g := fun d => hit d * (1-H R b)
  have he : (1:ℕ → ℝ) - initial n R b = g 1 - ((n:ℝ)^2)⁻¹ • ∑ p ∈ band n, g (p^2) := by
    ext x
    simp only [g, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Pi.mul_apply, initial, B, ← sum_mul, show hit 1 x = 1 by simp [hit]]
    ring
  rw [← map_sub,he,map_sub,map_smul,map_sum]
  have h1 := mixture_AP s hw hb a (d:=1) (by decide) (by nlinarith)
  have h2 : ‖∑ p ∈ band n, test X w a (g (p^2))‖ ≤ (n:ℝ)*(1/2) := by
    refine (norm_sum_le _ _).trans ?_
    have h := sum_le_card_nsmul (band n) (fun p => ‖test X w a (g (p^2))‖) (1/2)
      (fun p hp => mixture_AP s hw hb a (pow_pos (mem_band.mp hp).2.2.pos 2)
        (by nlinarith [(mem_band.mp hp).2.1]))
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_band n) (by norm_num))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_
  have h3 := s.nr
  field_simp; nlinarith

lemma residual_est (s : Scale n X Q) (hw : Window n X w) (hb : Mixture X R b) :
    mass (W (Q:=Q)) (residual n X w R b) ≤ 20*(n:ℝ)^2*Q^2 := by
  have hx (a : F Q) :
      ‖(∑ x ∈ segment X, (a:ℂ)^x) - test X w a 1‖ ≤ fee a + 1 := by
    have he : test X w a 1 = moment X (liftR w) a := by simp [test,moment,liftR]
    rw [he]
    by_cases h : (a:ℂ) = 1
    · simp [h,hw.total,fee,← s.size]
    refine (norm_sub_le _ _).trans (add_le_add (geometric _ _ (unit_norm a) h) ?_)
    have h1 := s.product (den_bounds a).2 (r:=1)
      (by push_cast; linarith [s.qle,show (1:ℝ) ≤ Q by exact_mod_cast s.qpos])
      (d:=1) (by have := s.np; nlinarith)
    simp only [mul_one] at h1
    have ht := hw.decay (den_bounds a).1 h1 (cycle a) h
    exact ht.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by exact_mod_cast s.xp : (1:ℝ) ≤ X)) |>.trans_eq (by norm_num))
  calc
    _ ≤ ∑ a : F Q, 2 * (W a * (fee a + 1)) := by
      apply sum_le_sum; intro a _
      rw [← mul_assoc,mul_comm (2:ℝ),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Wge a))
      exact (norm_sub_le_norm_sub_add_norm_sub _ (test X w a 1) _).trans
        ((add_le_add (hx a) (initial_error s hw hb a)).trans (by linarith [fee_nn a]))
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [budget (n:=n) s.np s.qpos.ne' (s.qX.trans_eq s.Xeq)]

end ResidueMatching
