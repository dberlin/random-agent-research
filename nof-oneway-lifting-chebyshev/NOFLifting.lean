module

public import NOFProtocol
public import NOFRegimes
public import NOFFrame

@[expose] public section
noncomputable section
open Real Classical
namespace NOF

variable {Y X : Type} [Fintype Y] [Fintype X]

/-- The actual box LP attains its minimum and the dual attains the same
value, with the positive-part constraints of Lemma 2. -/
theorem partition_strong_duality (f : Task Y X) {ε : ℝ} (h : 0 ≤ ε) :
    ∃ (p : Box f ε) (d : Dual f), (∑ h, p.W h) = prt f ε ∧ d.value ε = prt f ε ∧
      ∀ h : X → Bool, ∑ y, max 0 (d.ψ y + ∑ x, d.μ x y * hit (h x) (f.bit y x)) ≤ 1 := by
  obtain ⟨_,d,col,hw,hd⟩ := optimum LP.duality f h
  obtain ⟨p,hp⟩ := col.box
  exact ⟨p,d,hp.trans hw,hd,d.positive_parts⟩

theorem partition_mono (f : Task Y X) {ε ε' : ℝ} (h₀ : 0 ≤ ε') (h : ε' ≤ ε) :
    prt f ε ≤ prt f ε' := by
  obtain ⟨p,hp⟩ := optimal_box f h₀
  let p' : Box f ε := { p with good := fun y x hy => (sub_le_sub_left h 1).trans (p.good y x hy) }
  exact (prt_le p').trans_eq hp

/-- General public-coin characterization, with the dyadic rounding loss. -/
theorem rounding [Nonempty Y] (f : Task Y X) {ε ε' : ℝ} (h₀ : 0 ≤ ε') (h : ε' < ε)
    (h₁ : ε < 1/2) : (R f ε : ℝ) ≤ logb 2 (prt f ε') + logb 2 (log (1/(ε-ε'))) + 2 := by
  let δ := ε - ε'
  have hd : 0 < δ := sub_pos.mpr h
  have ht : 2 < 1/δ := (lt_div_iff₀ hd).mpr (by unfold δ; linarith)
  have hv := one_le_prt LP.duality f h₀
  have hp : 0 < prt f ε' := by linarith
  have hl : 1/2 < log (1/δ) := by
    linarith [log_two_gt_d9, log_lt_log (by norm_num : (0:ℝ)<2) ht]
  have hl' : 0 < log (1/δ) := by linarith
  let x := prt f ε' * log (1/δ)
  have hx : 1/2 < x := by unfold x; nlinarith
  have hx' : 0 < x := by linarith
  have h2 : (1:ℝ)<2 := by norm_num
  have hp2 := log_pos h2
  have he : logb 2 (prt f ε') + logb 2 (log (1/(ε-ε'))) = logb 2 x := by
    unfold x δ logb; rw [log_mul hp.ne' hl'.ne',add_div]
  rw [he]
  by_cases hR : R f ε ≤ 1
  · have he' : -1 < logb 2 x := by
      rw [logb,lt_div_iff₀ hp2]
      have hc := log_lt_log (by norm_num : (0:ℝ)<1/2) hx
      rw [log_div (by norm_num) (by norm_num),log_one] at hc
      linarith
    linarith [show (R f ε : ℝ) ≤ 1 by exact_mod_cast hR]
  let m := R f ε - 2
  have hm : R f ε = m+2 := by unfold m; omega
  have hc : (2:ℝ)^m < x := by
    by_contra! hle
    have hn : 2^m + 1 ≤ (2:ℕ)^(m+1) := by
      rw [pow_succ]; have := Nat.two_pow_pos m; omega
    have hs := sample_cost LP.duality f h₀ hd (n := 2^m) (by push_cast; exact hle) hn
    rw [show ε'+δ=ε by unfold δ;ring] at hs
    omega
  have hlog := log_lt_log (by positivity) hc
  rw [log_pow] at hlog
  have hlb : (m:ℝ) < logb 2 x := (lt_div_iff₀ hp2).mpr hlog
  rw [hm]; push_cast; linarith

theorem quarter_rounding [Nonempty Y] (f : Task Y X) :
    (R f (1/3) : ℝ) ≤ logb 2 (prt f (1/4)) + 4 := by
  have h := rounding f (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1/3) (by norm_num)
  rw [show (1:ℝ)/(1/3-1/4)=12 by norm_num] at h
  have h12 : log (12:ℝ) ≤ 4 := by
    have hl := log_le_log (by norm_num : (0:ℝ)<12) (by norm_num : (12:ℝ) ≤ 2^4)
    rw [log_pow] at hl; norm_num at hl; linarith [log_two_lt_d9]
  have he := log_le_log (log_pos (by norm_num : (1:ℝ)<12)) h12
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at he
  have hb : logb 2 (log 12) ≤ 2 := by
    rw [logb,div_le_iff₀ (log_pos (by norm_num))]; norm_num at he; exact he
  linarith

theorem partition_bounds [Nonempty Y] (f : Task Y X) {ε : ℝ} (hε : 0 ≤ ε) :
    1 ≤ prt f ε ∧ prt f ε ≤ min (Fintype.card Y : ℝ) (2 ^ R f ε) :=
  ⟨one_le_prt LP.duality f hε, le_min (sender_bound f hε) (alice_bound (alice_opt f hε))⟩

variable {q k r : ℕ} [Fact q.Prime]

abbrev lifted (k r : ℕ) (f : Task Y (ZMod q)) := f.lift (gip (k := k) (r := r))

theorem partition_transfer [Nonempty Y] (f : Task Y (ZMod q)) (hk : 2 ≤ k) (hq : k-1 < q)
    (hr : threshold q k (prt f (1/4)) ≤ r) :
    prt f (1/4) ≤ 2 * 2 ^ RN (lifted k r f) (1/6) := by
  obtain _|n := k
  · omega
  let V := prt f (1/4)
  let c := RN (lifted (n+1) r f) (1/6)
  have hv : 1 ≤ V := (partition_bounds f (by norm_num : (0:ℝ)≤1/4)).1
  have hv' : 0 < V := by linarith
  have p := parameters (by omega : 0 < n) (by omega : n < q) hv hr
  obtain ⟨_,d,_,_,ed⟩ := optimum LP.duality f (by norm_num : (0:ℝ)≤1/4)
  let g := gip (k := n+1) (q := q) (r := r)
  have h := d.public_bound (Nat.succ_pos n) p (Law.uniform _) (weight g q)
    (fun x z => by unfold weight; split <;> positivity)
    (fun x T hT => gip_discrepancy n hT x) g (fun x z he => by
      by_contra h; simp [weight,h] at he)
    (players_opt f g (Nat.succ_pos n) (by norm_num : (0:ℝ)≤1/6))
  rw [ed] at h
  have hm := d.mass_nn
  change V + d.mass/24 ≤ (2:ℝ)^c * (1 + d.mass * (1/(12*V))) at h
  change V ≤ (2:ℝ) * 2^c
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + d.mass * (1/(12*V)))
  rw [mul_assoc 2]
  have he : V * (1 + d.mass * (1/(12*V))) = V + d.mass/12 := by field_simp
  rw [he]; linarith

/-- Theorem 1, including the relaxed prime range q > k−1. -/
theorem lifting [Nonempty Y] (f : Task Y (ZMod q)) (hk : 2 ≤ k) (hq : k-1 < q)
    (hr : threshold q k (prt f (1/4)) ≤ r) :
    R f (1/3) - 5 ≤ RN (lifted k r f) (1/6) ∧ RN (lifted k r f) (1/6) ≤ R f (1/6) := by
  refine ⟨?_, upper f _ (by omega) (by norm_num)⟩
  have hv := (partition_bounds f (by norm_num : (0:ℝ) ≤ 1/4)).1
  have H := log_le_log (by linarith : 0 < prt f (1/4)) (partition_transfer f hk hq hr)
  rw [log_mul (by norm_num) (by positivity),log_pow] at H
  have hb : logb 2 (prt f (1/4)) ≤ 1 + (RN (lifted k r f) (1/6) : ℝ) := by
    rw [logb,div_le_iff₀ (log_pos (by norm_num))]; linarith
  have hc : (R f (1/3) : ℝ) ≤ (RN (lifted k r f) (1/6) : ℝ) + 5 := by
    linarith [quarter_rounding f]
  exact Nat.sub_le_iff_le_add.mpr (by exact_mod_cast hc)

theorem lifting_of_bound [Nonempty Y] (f : Task Y (ZMod q)) (hk : 2 ≤ k) (hq : k-1 < q)
    {W : ℝ} (hw : prt f (1/4) ≤ W) (hr : threshold q k W ≤ r) :
    R f (1/3) - 5 ≤ RN (lifted k r f) (1/6) ∧ RN (lifted k r f) (1/6) ≤ R f (1/6) := by
  apply lifting f hk hq
  obtain _|n := k
  · omega
  exact (threshold_mono (by omega : 0 < n) hq (partition_bounds f (by norm_num)).1 hw).trans hr

theorem lifting_min [Nonempty Y] (f : Task Y (ZMod q)) (hk : 2 ≤ k) (hq : k-1 < q)
    (hr : threshold q k (min (Fintype.card Y : ℝ) (2 ^ R f (1/4))) ≤ r) :
    R f (1/3) - 5 ≤ RN (lifted k r f) (1/6) ∧ RN (lifted k r f) (1/6) ≤ R f (1/6) :=
  lifting_of_bound f hk hq (partition_bounds f (by norm_num)).2 hr

theorem lifting_small [Nonempty Y] (f : Task Y (ZMod q)) (hk : 2 ≤ k) (hq : k-1 < q)
    (hy : Fintype.card Y ≤ q) (hr : threshold q k q ≤ r) :
    R f (1/3) - 5 ≤ RN (lifted k r f) (1/6) ∧ RN (lifted k r f) (1/6) ≤ R f (1/6) :=
  lifting_of_bound f hk hq ((sender_bound f (by norm_num : (0:ℝ)≤1/4)).trans (by exact_mod_cast hy)) hr

theorem lifting_empty [IsEmpty Y] (f : Task Y (ZMod q)) (hk : 2 ≤ k) (r : ℕ) :
    R f (1/3) = 0 ∧ RN (lifted k r f) (1/6) = 0 ∧ R f (1/6) = 0 := by
  have he {ε : ℝ} (hε : 0 ≤ ε) : R f ε = 0 := Nat.eq_zero_of_le_zero
    (cost_le (send_all f hε (by simp)))
  exact ⟨he (by norm_num),Nat.eq_zero_of_le_zero ((upper f _ (by omega) (by norm_num)).trans_eq
    (he (by norm_num))),he (by norm_num)⟩

end NOF
