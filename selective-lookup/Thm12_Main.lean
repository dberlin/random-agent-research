module

public import Thm12_DirectionCost
public import Thm12_Savings
public import Thm12_Thresholds
public import Thm12_Size

/-! # Theorem 12: one net for all restrictions at all admissible scales -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset Filter Real
open scoped Classical
noncomputable section

private lemma eventually_power {r : ℝ} (hr : 0 < r) (K : ℝ) :
    ∀ᶠ b : ℕ in atTop, K ≤ (b : ℝ)^r := eventually_atTop.mpr (ev_const_le_rpow r K hr)

private lemma eventually_root (K : ℝ) : ∀ᶠ b : ℕ in atTop, K ≤ Real.sqrt ((2 : ℝ)^b) := by
  have h := eventually_atTop.mpr (ev_rpow_le_two_pow 0 K (1/2) (by norm_num))
  filter_upwards [h] with b hb
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
  simpa using hb

lemma Data.low_activity {b B : ℕ} (D : Data b B) {lam P : ℝ}
    (hl : 0 < lam) (hb : 1 ≤ (b : ℝ)) (hjt : D.JT = JT0 lam P) (hr : D.R = 1024)
    (hv : ∀ j, 0 < (D.tm j).v) (hc : ∀ j, D.Ct j = ⌈(2 : ℝ)^b / (D.tm j).v⌉₊)
    (hmap : ∀ j : Fin D.JT, ∀ X : Fin (2 ^ b) → Bool, WS (2 ^ b) (Ltb lam b j) ≤ Thm6B.wt X →
        Thm6B.wt X ≤ TS (2 ^ b) (Ltb lam b j) →
        |(∑ p : Fin (D.tm j).v, tableSign (mapVal (D.tm j).f (D.tm j).h X p)) /
          (D.tm j).v| ≤ 1 / 3)
    (y : Word b → Bool) (hlo : tZero P b ≤ wtT y) (hhi : wtT y ≤ capH (lam/2) b) :
    128 * 2 ^ b ≤ D.gOf y := by
  obtain ⟨j,hj,hw,ht⟩ := table_window hl hb hlo hhi
  let i : Fin D.JT := ⟨j, by omega⟩
  have hy : Thm6B.wt (Thm6B.Yt y) = wtT y := Thm6B.wt_Yt y
  rw [← hy] at hw ht
  have h := D.card_act_ge_third y i _ _ (hv i) (by rw [hc]; exact Nat.le_ceil _) hw ht (hmap i)
  rw [hr] at h
  push_cast at h
  have h' : 256 * (2 : ℝ)^b ≤ (D.act y).card := by linarith [show (0 : ℝ) ≤ 2^b by positivity]
  have h'' : 256 * 2^b ≤ (D.act y).card := by exact_mod_cast h'
  unfold Data.gOf; omega

set_option maxHeartbeats 3200000 in
/-- The constants and lower cutoff are chosen before the exponent `A`. -/
theorem coreExistence : CoreExistence := by
  intro lam Δ P C₀ hl hd _ hC₀
  let C := C₀ + 1
  let Jt := JT0 lam P
  let K := cfgPrice C lam Jt
  have hC : 0 < C := by unfold C; positivity
  have hc : 0 < cOf C := by unfold cOf; positivity
  have hK : 0 ≤ K := by unfold K cfgPrice; positivity
  have hp : 0 < netPrice C Jt := by unfold netPrice mapPrice; positivity
  refine ⟨cc Δ, cc_pos Δ hd, netPrice C Jt, hp, eventually_atTop.mp ?_⟩
  have hmu : lam / 2 ≤ muT lam Jt := sig_ge (by positivity) Jt
  obtain ⟨N,hN⟩ := theorem12Regime (lam/2) Δ (muT lam Jt) (by positivity) hd hmu 1 1 one_pos one_pos
  have hlog := eventually_atTop.mpr (ev_log_le_rpow (lam/2) (4*(2*(lam+1)+K)) (by positivity))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2,
    eventually_power (by positivity : 0 < lam) 16,
    eventually_power (by positivity : 0 < lam/32) 16,
    eventually_power (by positivity : 0 < lam/32) (2^34),
    eventually_power (by positivity : 0 < lam/2) (31 / Δ),
    eventually_power (by positivity : 0 < lam/80) (2 * (4*C + 324) / epsOf Δ),
    eventually_root 8, eventually_root (16/Δ), hlog]
    with b hNb hb h16 h16' hsamp h31 hlarge h8 h16d hlogb
  intro A ha hu B hB
  have hb2 : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : 1 ≤ (b : ℝ) := by linarith
  have hb0 : 0 < (b : ℝ) := by linarith
  have hn : ((B * b : ℕ) : ℝ) ≤ C * 2^b := by
    push_cast; unfold C
    linarith [(le_div_iff₀ hb0).mp hB, show (0 : ℝ) ≤ 2^b by positivity]
  have hn' : ((2 ^ b : ℕ) : ℝ) ≤ C * 2 ^ b := by
    push_cast; exact le_mul_of_one_le_left (by positivity) (by unfold C; linarith)
  have hsc := fun i => @scale_address lam A b i hl ha hb2 hu h16
  have htb := fun i => @scale_table lam P b i hl hb2 (hN b hNb).1 h16'
  have hwa (i : ℕ) (hi : i < numScales lam A) :
      16 ≤ Lsc lam b i ∧ 2 * Lsc lam b i ^ (1.3 : ℝ) ≤ 2^b :=
    ⟨(hsc i hi).1, scale_size (hsc i hi).1 (hsc i hi).2.1⟩
  obtain ⟨D,hJ,hjt,hr,hV,hVt,ham,haGood,htm,htGood⟩ := exists_data lam P C b B (numScales lam A)
    hC.le hn hn' (fun i hi => ⟨(hsc i hi).1, by
      have := (hwa i hi).2; linarith [show (0 : ℝ) ≤ 2^b by positivity], (hsc i hi).2.2⟩)
    (fun j hj => ⟨(htb j hj).1, by
      have := scale_size (htb j hj).1 (htb j hj).2.1
      linarith [show (0 : ℝ) ≤ 2^b by positivity], (htb j hj).2.2⟩)
  have hJ1 : 1 ≤ D.J := by rw [hJ,numScales]; omega
  have hi (i : Fin D.J) : i.val < numScales lam A := hJ ▸ i.isLt
  have hj (j : Fin D.JT) : j.val < JT0 lam P := hjt ▸ j.isLt
  have haddr (i : Fin D.J) : 0 < (D.am i).v ∧
      ((D.am i).v : ℝ) * (D.am i).K ≤ mapPrice (cOf C) * 2^b := by
    rw [(ham i).1,(ham i).2]
    exact scale_wires hc (hsc _ (hi i)).1 (hsc _ (hi i)).2.1
  have htab (j : Fin D.JT) : 0 < (D.tm j).v ∧
      ((D.tm j).v : ℝ) * (D.tm j).K ≤ mapPrice (cOf C) * 2^b := by
    rw [(htm j).1,(htm j).2.1]
    exact scale_wires hc (htb _ (hj j)).1 (htb _ (hj j)).2.1
  have hCt := fun j => (htm j).2.2
  have hlow := D.low_activity hl hb1 hjt hr (fun j => (htab j).1) hCt htGood
  have hhigh (y : Word b → Bool) : 512 * wtT y ≤ D.gOf y := by
    have h := D.card_act_ge_wt y; rw [hr] at h; unfold Data.gOf; omega
  obtain ⟨q,hq,hpow,hγ⟩ := sample_parameter hb1 hl hsamp
  obtain ⟨ht,hht,htm',htM,hk,hsq⟩ := thresholds hb1 hl hd h8 h31 (scale_upper hb2 hu ha)
  have hg := D.cfg_cost hC hl hb1 hn (by rw [hJ]; exact scales_count hl ha hb2 hu) hV hVt
  rw [hjt] at hg
  have hcfg := cfg_count D hb1 hl hK hg hlogb htM
  have hm : ((2 ^ b : ℕ) : ℝ) ≤ capH (lam/2) b * (2 : ℝ) ^ (256*q) := by
    push_cast; exact htM.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hsum := D.aggregate q _ _ _ hq ht htm' hm hlow hhigh hcfg
  have hQ := D.per_table Δ q _ _ _ hq ht hht hk hsq hlow hhigh htm'
  let W := fun i : Fin D.J => WS (2^b) (Lsc lam b i)
  let U := fun i : Fin D.J => TS (2^b) (Lsc lam b i)
  let r := fun i => rOf (B*b) (W i - 1)
  let idx := fun m => (⟨iSc lam b D.J m, iSc_lt _ _ _ _ hJ1⟩ : Fin D.J)
  let rf := fun m => r (idx m)
  have hw2 (i : Fin D.J) : 2 ≤ W i := ws_two (hwa _ (hi i)).1 (hwa _ (hi i)).2
  obtain ⟨N',hwf,hty,hwire,hsep⟩ := D.net_of_data' (tZero P b) (capH lam b) (capH lam b)
    (16*q) r ((b : ℝ)^(-(lam/16))) (fun y => 2 * D.Qfun (2*q) (2^b + 4*capH (lam/2) b) y)
    (tauf Δ b rf) (sFn Δ b) (fun S => idx S.card) W U (fun i => (haddr i).1) haGood hw2
    (fun i => rOf_spec (B*b) (W i - 1) (by have := hw2 i; omega))
    (fun _ h => window_upper hb0 h) (by positivity) hγ (sFn_le Δ b) (tauf_nonneg Δ b rf)
    (tauf_mono Δ b rf hd) (fun _ _ _ _ _ h _ => tauf_bound Δ b rf hd h16d _ _ _ h)
    hQ (fun y => mul_nonneg (by norm_num) (D.Qfun_nonneg _ _ y)) hsum
  refine ⟨N',hwf,hty,?_,?_⟩
  · have hw := D.wire_cost hC hn hJ1 hr hVt (fun i => (haddr i).2) htab hCt hwire
    rw [hJ,hjt] at hw; exact hw
  intro free pin h hfree hok
  have htau : TauOK Δ b (rf (mOf lam b free.card)) (mOf lam b free.card) (2*h) := by
    change TauOK Δ b (rOf (B*b) (WS (2^b) (Lsc lam b (iSc lam b D.J (mOf lam b free.card))) - 1)) _ _
    rw [hJ]
    exact probe_tau hl ha hd hC.le hb1 hn hlarge hfree hok hwa
  have ht' : 2*h ≤ capH lam b := by
    have h1 := htau.1
    have h2 : (0 : ℝ) ≤ (Real.sqrt 2 + Δ) * Real.sqrt (2^b) := by positivity
    have h3 : ((2*h : ℕ) : ℝ) ≤ mOf lam b free.card := by linarith
    exact (Nat.cast_le.mp h3).trans (min_le_right _ _)
  have hres := hsep free pin (mOf lam b free.card) (2*h) (min_le_right _ _) ht' (min_le_left _ _)
  simp only [tauf,htau,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat] at hres
  exact hres

end
end SelectiveLookup.Thm12
