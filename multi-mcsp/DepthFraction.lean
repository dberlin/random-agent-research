module

public import DepthSchedule

@[expose] public section
noncomputable section
namespace Multi.DepthLadder
open Classical Finset Filter Multi.ParityEdges Multi.TwistedLadder
open Multi.UnorderedGraphTest (fits_mono)

/-- One explicit positive constant for both the gate threshold and the
    exponent of the exceptional fraction. -/
def rate (C R d : ℕ) : ℝ := 1 / (24 * R * ((C:ℝ)+2)^(d+1))

theorem rate_pos (C d : ℕ) {R : ℕ} (hr : 1 ≤ R) : 0 < rate C R d := by
  unfold rate; positivity

private theorem compare_cutoff {b C R d t k : ℕ} {L : ℝ} (hr : 1 ≤ R)
    (hL : 1 ≤ L) (lo : L ≤ t) (hi : (t:ℝ) ≤ ((C:ℝ)+2)*L)
    (lt : b < 2 * (R * t^d * (12*t)) * k) :
    ⌊rate C R d * (b:ℝ) / L^(d+1)⌋₊ < k ∧
      rate C R d * (b:ℝ) / L^d ≤ ((4*t*k:ℕ):ℝ) := by
  have hL' : 0 < L := by linarith
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have lt' : (b:ℝ) < 2 * (R * (t:ℝ)^d * (12*t)) * k := by exact_mod_cast lt
  have low : rate C R d * (b:ℝ) < k * L^(d+1) := by
    rw [rate, one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    calc
      _ < 2 * (R * (t:ℝ)^d * (12*t)) * k := lt'
      _ = 24 * R * (t:ℝ)^(d+1) * k := by rw [pow_succ]; ring
      _ ≤ 24 * R * (((C:ℝ)+2)*L)^(d+1) * k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) (by positivity))
        (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have pos := rate_pos C d hr
  refine ⟨(Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ (by positivity)).mpr low), ?_⟩
  push_cast
  rw [div_le_iff₀ (by positivity)]
  refine low.le.trans ?_
  rw [pow_succ]
  have scal : L ≤ 4*(t:ℝ) := by linarith
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left scal
    (by positivity : 0 ≤ L^d)) (Nat.cast_nonneg k)).trans_eq (by ring)

/-- Constant-depth form of Theorem 12. The only outside premise is the
    single-output depth-(d+1) parity estimate `DepthDecay`. The threshold
    and exponential tail hold simultaneously on both parity classes. -/
theorem eventual_depth_tails {ι : Type*} {l : Filter ι} {C R d : ℕ} {c : ℝ}
    (external : DepthDecay d R) (P : ι → Params) {u v w : ι → ℕ}
    (hn : Tendsto (fun i => (P i).n) l atTop) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * ((P i).n:ℝ) ≤ (P i).b)
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (P i).n ∧
      (v i:ℝ) ≤ C * Real.logb 2 (P i).n ∧ w i ≤ (P i).n^C)
    (out : ∀ i, Cube (P i).b → Answer (u i) (v i)) (decode : ∀ i, (Fin (v i) → Bool) → ℕ)
    (bits : ∀ᶠ i in l, ∃ hu : 1 ≤ u i, ∀ j,
      Gate (edges (P i)) (w i) d (fun x => word hu (v i) (out i x) j = true))
    (correct : ∀ᶠ i in l, ∀ x, Fits {(out i x).1} (decode i (out i x).2) ↔ parity x = false) :
    ∀ᶠ i in l, ∀ side : Bool,
      let L := Real.logb 2 (P i).n
      let s := ⌊rate C R d * ((P i).b:ℝ) / L^(d+1)⌋₊
      prob side (univ.filter fun x => Fits {(out i x).1} s ∨ decode i (out i x).2 ≤ s) ≤
        1 / (2:ℝ)^(rate C R d * ((P i).b:ℝ) / L^d) := by
  have schedule := depth_schedule d P hn hc hC external.2.1 linear width
  filter_upwards [schedule,bits,correct] with i band gates answers
  obtain ⟨ht,ut,vt,bt,cap,room,hL,lo,hi⟩ := band
  obtain ⟨hu,each⟩ := gates
  obtain ⟨_,_,_,lt⟩ := cutoff_bounds external.2.1 ht room bt
  obtain ⟨small,decay⟩ := compare_cutoff external.2.1 hL lo hi lt
  intro side L s
  have tail := cutoff_tails external ht hu ut vt (le_max_right _ _) cap room bt (out i)
    (fun j => (each j).enlarge (le_max_left _ _)) (decode i) answers side
  refine le_trans ?_ (tail.trans ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨onSide,hm⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨onSide,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have hs : s < cutoff (P i).b R (⌈(C:ℝ)*L⌉₊+1) d := small
    rcases (mem_filter.mp hm).2 with hf|hb
    · exact Or.inl (fits_mono hf (show s ≤ cutoff (P i).b R (⌈(C:ℝ)*L⌉₊+1) d - 1 by omega))
    · exact Or.inr (hb.trans_lt hs)
  · have pow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) decay
    rw [Real.rpow_natCast] at pow
    exact one_div_le_one_div_of_le (by positivity) pow

end Multi.DepthLadder
