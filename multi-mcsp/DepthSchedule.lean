module

public import DepthCutoff
public import LadderScale

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Filter Multi.LadderRounding Multi.TwistedLadder

/-- Enlarging the fan-in envelope to charge equality to a whole output word
    never costs another layer in the circuits for its individual bits. -/
theorem Gate.enlarge {I X : Type} {a : I → X → Prop} {w W d : ℕ} {f : X → Prop}
    (h : Gate a w d f) (hw : w ≤ W) : Gate a W d f := by
  induction h with
  | const p => exact .const p
  | pos i => exact .pos i
  | neg i => exact .neg i
  | conj cap _ ih => exact .conj (cap.trans hw) ih
  | disj cap _ ih => exact .disj (cap.trans hw) ih

private lemma power_width {C n a : ℕ} (hn : 0 < n) (ha : (C:ℝ)*Real.logb 2 n ≤ a) :
    n^C ≤ 2^a := by
  have eq : (2:ℝ)^((C:ℝ)*Real.logb 2 n) = (n:ℝ)^C := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (Nat.cast_pos.mpr hn), Real.rpow_natCast]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha
  rw [eq, Real.rpow_natCast] at h
  exact_mod_cast h

private lemma depth_room {C R d t b : ℕ} {L n c : ℝ} (hr : 1 ≤ R)
    (tl : (t:ℝ) ≤ ((C:ℝ)+2)*L) (linear : c*n ≤ b)
    (saved : L^(d+1) ≤ c / (12*R*((C:ℝ)+2)^(d+1)) * n) :
    R * t^d * (12*t) ≤ b := by
  have h : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at saved
  have pay : 12*(R:ℝ)*(t:ℝ)^(d+1) ≤ b := calc
    _ ≤ 12*R*(((C:ℝ)+2)*L)^(d+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) tl _) (by positivity)
    _ = L^(d+1)*(12*R*((C:ℝ)+2)^(d+1)) := by rw [mul_pow]; ring
    _ ≤ _ := saved.trans linear
  rw [show R * t^d * (12*t) = 12*R*t^(d+1) by rw [pow_succ]; ring]
  exact_mod_cast pay

/-- Simultaneous address, fan-in and cutoff bands for fixed depth. A polynomial
    fan-in bound suffices; there is no lower bound on the supplied fan-in cap. -/
theorem depth_schedule {ι : Type*} {l : Filter ι} {C R : ℕ} (d : ℕ) {c : ℝ}
    (P : ι → Params) {u v w : ι → ℕ}
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C) (hr : 1 ≤ R)
    (linear : ∀ᶠ i in l, c * ((P i).n:ℝ) ≤ (P i).b)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (P i).n ∧
      (v i:ℝ) ≤ C * Real.logb 2 (P i).n ∧ w i ≤ (P i).n^C) :
    ∀ᶠ i in l,
      let L := Real.logb 2 (P i).n
      let t := ⌈(C:ℝ)*L⌉₊+1
      2 ≤ t ∧ u i ≤ t ∧ v i ≤ t ∧ (P i).b ≤ 2^t ∧ max (w i) (2^u i + v i) ≤ 2^t ∧
        R*t^d*(12*t) ≤ (P i).b ∧ 1 ≤ L ∧ L ≤ t ∧ (t:ℝ) ≤ ((C:ℝ)+2)*L := by
  have save := pay_log_pow hn (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < c / (12*R*((C:ℝ)+2)^(d+1))) (d+1)
  filter_upwards [hn.eventually_ge_atTop C, linear, width, save] with i ni bi wi si
  rw [Real.rpow_one] at si
  let L := Real.logb 2 (P i).n
  let a := ⌈(C:ℝ)*L⌉₊
  have nb : (P i).b ≤ (P i).n := by have := (P i).n_eq; omega
  obtain ⟨ht,ut,vt,bt,hi,_⟩ := width_rounding hC ni
    (nb.trans (Nat.le_mul_of_pos_left _ (by omega))) wi.1 wi.2.1
  have hl : 1 ≤ L := log_one (hC.trans ni)
  have ceil : (C:ℝ)*L ≤ a := Nat.le_ceil _
  have lo : L ≤ ((a+1:ℕ):ℝ) := by
    push_cast
    nlinarith [show (2:ℝ) ≤ C by exact_mod_cast hC]
  have upper : ((a+1:ℕ):ℝ) ≤ ((C:ℝ)+2)*L := by
    change (a:ℝ) ≤ ((C:ℝ)+1)*L at hi
    push_cast; linarith
  have inc : (2:ℕ)^a ≤ 2^(a+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have rows : 2^u i + v i ≤ 2^(a+1) := by
    have hu : 2^u i ≤ 2^a := Nat.pow_le_pow_right (by decide) ut
    have hv : v i ≤ a := vt
    have := Nat.lt_two_pow_self (n := a)
    rw [pow_succ]; omega
  have cap := wi.2.2.trans ((power_width (by omega) ceil).trans inc)
  exact ⟨ht.trans (Nat.le_succ _),ut.trans (Nat.le_succ _),vt.trans (Nat.le_succ _),bt.trans inc,
    max_le cap rows, depth_room hr upper bi si, hl, lo, upper⟩

end Multi.DepthLadder
