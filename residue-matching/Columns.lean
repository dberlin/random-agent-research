import Moments

noncomputable section
namespace ResidueMatching
open Finset Real
variable {n X Q : ℕ} {w : ℕ → ℝ}

lemma Scale.product (s : Scale n X Q) {k r d : ℕ} (hk : k ≤ Q) (hr : (r:ℝ) ≤ 2*√(X:ℝ))
    (hd : d ≤ 4*n^2) : 4096*n*(k*(r*d)) ≤ X := by
  have hk' : (k:ℝ) ≤ Q := by exact_mod_cast hk
  have hd' : (d:ℝ) ≤ 4*(n:ℝ)^2 := by exact_mod_cast hd
  have h : 4096*(n:ℝ)*(k*(r*(d:ℝ))) ≤ X := by
    calc
      _ ≤ 4096*(n:ℝ)*(Q*((2*√(X:ℝ))*(4*n^2))) := by gcongr
      _ ≤ (65536 * (Q:ℝ) * n^3) * √(X:ℝ) := by
        linarith [show 0 ≤ (Q:ℝ)*n^3*√(X:ℝ) by positivity]
      _ ≤ _ := (mul_le_mul_of_nonneg_right s.cut (sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (by positivity))
  exact_mod_cast h

lemma Scale.small (s : Scale n X Q) {k d : ℕ} (hk : k ≤ Q) (hd : d ≤ 4*n^2) :
    4096*n*(k*d) ≤ X := by
  have h : (1:ℝ) ≤ Q := by exact_mod_cast s.qpos
  have h1 := s.product hk (r := 1) (by push_cast; linarith [s.qle]) hd
  simpa using h1

lemma Scale.length (s : Scale n X Q) : 1 ≤ lengthR X := by
  unfold lengthR
  have : 2 ≤ X := by have := s.enough; have := s.n16; omega
  linarith [show (2:ℝ) ≤ X by exact_mod_cast this]

lemma Scale.dsmall (s : Scale n X Q) {d : ℕ} (hd : d ≤ 4*n^2) : d ≤ X := by
  have h := s.small (k := 1) s.qpos hd
  rw [one_mul] at h
  exact (Nat.le_mul_of_pos_left d (by have := s.np; positivity)).trans h

lemma Scale.err (s : Scale n X Q) {d : ℕ} (hd : d ≤ X) :
    (d:ℝ)*(1/(X:ℝ)^5) ≤ 1/4 := by
  have hx : (4:ℝ) ≤ X := by exact_mod_cast (show 4 ≤ X by have := s.enough; have := s.n16; omega)
  have hp := s.xr
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h : (X:ℝ)^2 ≤ (X:ℝ)^5 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [show (d:ℝ) ≤ X by exact_mod_cast hd]

lemma budget_small (s : Scale n X Q) :
    ∑ a : F Q, W a ≤ lengthR X := by
  have h := budget (n:=n) s.np s.qpos.ne' (s.qX.trans_eq s.Xeq)
  refine le_trans ?_ (h.trans ((le_mul_of_one_le_right (by positivity) ?_).trans s.tiny))
  · exact sum_le_sum fun a _ => le_mul_of_one_le_right (zero_le_one.trans (Wge a))
      (by linarith [fee_nn a])
  · have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) s.nr 4; linarith

private lemma resonance_count (b : F Q) {d : ℕ} (hd : 0 < d) (C : ℝ) (hC : 0 ≤ C) :
    ∑ a : F Q, (if ((a:ℂ)/b)^d = 1 then C else 0) ≤ d*C := by
  let t := univ.filter fun a : F Q => ((a:ℂ)/b)^d = 1
  have h := sum_over_roots (s:=t) (fun a : F Q => (a:ℂ)/b)
    (fun _ _ he => Subtype.ext ((div_left_inj' (unit_ne b)).mp he)) hd
    (fun _ ha => (mem_filter.mp ha).2) (fun _ => C) (fun _ => hC)
  rw [← sum_filter]; simpa [t] using h

private lemma transfer (a b : F Q) {d : ℕ} (he : orderOf ((a:ℂ)/b) = d)
    (hc : (den b).Coprime d) : W a = W b / (d:ℝ)^2 := by
  have ha : den a = den b * d := by
    have h := (Commute.all (b:ℂ) ((a:ℂ)/b)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [he]; exact hc)
    rw [mul_div_cancel₀ _ (unit_ne b),he] at h
    exact h
  rw [W,W,ha,Nat.cast_mul,mul_pow,div_div]

private lemma shifted_W (a b : F Q) {p : ℕ} (hp : p.Prime) (hpb : ¬p ∣ den b) :
    W a * ‖(if ((a:ℂ)/b)^(p^2) = 1 then (1:ℂ) else 0) - (if a = b then 1 else 0)‖ ≤
      (if ((a:ℂ)/b)^p = 1 then W b / (p:ℝ)^2 else 0) +
      (if ((a:ℂ)/b)^(p^2) = 1 then W b / ((p^2:ℕ):ℝ)^2 else 0) := by
  have hb : 0 ≤ W b := zero_le_one.trans (Wge b)
  by_cases he : a = b
  · subst a; simp [div_self (unit_ne b)]; positivity
  have hc := (hp.coprime_iff_not_dvd.mpr hpb).symm
  by_cases hz : ((a:ℂ)/b)^(p^2) = 1
  · simp only [hz,he,↓reduceIte,sub_zero,norm_one,mul_one]
    obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hz)
    interval_cases i
    · rw [pow_zero] at h
      have h1 := pow_orderOf_eq_one ((a:ℂ)/b)
      rw [h,pow_one] at h1
      exact (he (Subtype.ext ((div_eq_one_iff_eq (unit_ne b)).mp h1))).elim
    · rw [pow_one] at h
      have h1 := pow_orderOf_eq_one ((a:ℂ)/b)
      rw [h] at h1
      rw [transfer a b h hc]; simp only [h1,↓reduceIte]; exact le_add_of_nonneg_right (by positivity)
    · rw [transfer a b h (hc.pow_right 2)]
      exact le_add_of_nonneg_left (by split <;> positivity)
  · simp only [hz,he,↓reduceIte,sub_zero,norm_zero,mul_zero,add_zero]; split <;> positivity

private lemma aliases (b : F Q) {p : ℕ} (hp : p.Prime) (hp16 : 16 ≤ p) (hpb : ¬p ∣ den b) :
    ∑ a : F Q, W a * ‖(if ((a:ℂ)/b)^(p^2) = 1 then (1:ℂ) else 0) -
      (if a = b then 1 else 0)‖ ≤ W b/4 := by
  have hb := Wge b
  have hp' : (16:ℝ) ≤ p := by exact_mod_cast hp16
  have hp2 : (16:ℝ) ≤ ((p^2:ℕ):ℝ) := by push_cast; nlinarith
  have part (d : ℕ) (hd : (16:ℝ) ≤ d) : (d:ℝ)*(W b/(d:ℝ)^2) ≤ W b/8 := by
    have h : (0:ℝ) < d := by linarith
    field_simp; nlinarith
  refine (sum_le_sum (fun a _ => shifted_W a b hp hpb)).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add ((resonance_count b hp.pos _ (by unfold W; positivity)).trans (part p hp'))
    ((resonance_count b (pow_pos hp.pos 2) _ (by unfold W; positivity)).trans
      (part (p^2) hp2))).trans_eq (by ring)

def entry (X : ℕ) (w : ℕ → ℝ) (a b : F Q) (p : ℕ) :=
  ((p^2:ℕ):ℂ) * AP X w ((a:ℂ)/b) (p^2) / (lengthR X:ℂ)

lemma column (s : Scale n X Q) (hw : Window n X w) (b : F Q) {p : ℕ}
    (h : p ∈ band n) (hpb : ¬p ∣ den b) :
    ∑ a : F Q, W a * ‖entry X w a b p - (if a = b then 1 else 0)‖ ≤ W b/2 := by
  obtain ⟨hl,hr,pr⟩ := mem_band.mp h
  have hd : p^2 ≤ 4*n^2 := by nlinarith
  have hp := pow_pos pr.pos 2
  have hL := s.length
  have pos : 0 < lengthR X := by linarith
  have err (a : F Q) : ‖entry X w a b p -
      (if ((a:ℂ)/b)^(p^2) = 1 then (1:ℂ) else 0)‖ ≤ (1/4)/lengthR X := by
    have hz : ((a:ℂ)/b)^(den a * den b) = 1 := by
      rw [div_pow,pow_mul,cycle,mul_comm (den a),pow_mul,cycle,one_pow,one_pow,div_one]
    have hq := s.product (den_bounds a).2 (r:=den b) (by
      have h1 : (den b:ℝ) ≤ Q := by exact_mod_cast (den_bounds b).2
      linarith [s.qle,sqrt_nonneg (X:ℝ)]) hd
    have est := (AP_est hw hz (mul_pos (den_bounds a).1 (den_bounds b).1) hp
      (by simpa only [mul_assoc] using hq)).trans (s.err (s.dsmall hd))
    have hne : (lengthR X:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    rw [entry, div_sub' hne, norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    split <;> rename_i h' <;> simpa [h'] using est
  let A := fun a : F Q => if ((a:ℂ)/b)^(p^2) = 1 then (1:ℂ) else 0
  calc
    _ ≤ ∑ a : F Q, (W a * ((1/4)/lengthR X) + W a * ‖A a - (if a = b then 1 else 0)‖) := by
      apply sum_le_sum; intro a _
      rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Wge a))
      exact (norm_sub_le_norm_sub_add_norm_sub _ (A a) _).trans (add_le_add_left (err a) _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      have h1 := aliases b pr (s.n16.trans hl.le) hpb
      have h2 := mul_le_mul_of_nonneg_right (budget_small s)
        (by positivity : 0 ≤ (1/4)/lengthR X)
      rw [mul_div_cancel₀ _ pos.ne'] at h2
      unfold A; linarith [Wge b]
end ResidueMatching
