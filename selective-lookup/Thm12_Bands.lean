module

public import Thm12_Scales
public import Wires5

/-! # Theorem 12 converse: one cheap band among every seventh scale -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset Real
open scoped Classical
noncomputable section

def bandLo (L : ℝ) := ⌈L ^ (1/3 : ℝ)⌉₊
def bandHi (L : ℝ) := ⌈L ^ (4/3 : ℝ)⌉₊

lemma disjoint_bands {b : ℕ} {lam : ℝ} (hl : 0 < lam) (hb : 1 ≤ (b : ℝ))
    {i j : ℕ} (h : i < j) : bandHi (Lsc lam b (7*i)) ≤ bandLo (Lsc lam b (7*j)) := by
  have he : sig lam (7*i) * 4 ≤ sig lam (7*j) := by
    refine le_trans ?_ (sig_mono hl (by omega : 7*i + 7 ≤ 7*j))
    unfold sig; rw [pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  apply Nat.ceil_mono
  unfold Lsc
  rw [← Real.rpow_mul (by positivity : 0 ≤ (b : ℝ)), ← Real.rpow_mul (by positivity : 0 ≤ (b : ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)

lemma cheap_band {b B : ℕ} (C : Circuit b B 5) {lam ν : ℝ} {J : ℕ}
    (hl : 0 < lam) (hb : 1 ≤ (b : ℝ)) (hj : 1 ≤ J) (hν : 0 < ν)
    (hw : (C.wires : ℝ) ≤ ν / 7 * 2^b * J) :
    ∃ i < J, (medWires C (bandLo (Lsc lam b i)) (bandHi (Lsc lam b i)) : ℝ) ≤ ν * 2^b ∧
      (medOut C (bandLo (Lsc lam b i)) (bandHi (Lsc lam b i)) : ℝ) ≤ ν * 2^b := by
  let T := range ((J+6)/7)
  let L := fun i => Lsc lam b (7*i)
  have ht : T.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨s,hs,h⟩ := Wires5.exists_med_le C T (fun i => bandLo (L i)) (fun i => bandHi (L i))
    (fun _ _ _ _ h => disjoint_bands hl hb h) ht
  have hcard : (J : ℝ) ≤ 7 * T.card := by
    exact_mod_cast (show J ≤ 7 * T.card by unfold T; rw [card_range]; omega)
  have hcount : (0 : ℝ) < T.card := by exact_mod_cast ht.card_pos
  have hu := h.trans (show C.outWires 0 + C.outWires 2 ≤ C.wires by rw [← Wires5.outWires_add]; omega)
  have he := ((Nat.cast_le (α := ℝ)).mpr hu).trans hw
  rw [Nat.cast_mul,Nat.cast_add] at he
  have hf := (mul_le_mul_iff_left₀ hcount).mp (he.trans (show ν / 7 * 2^b * J ≤ ν * 2^b * T.card by
    linarith only [mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ ν * 2^b)]))
  refine ⟨7*s,by have := mem_range.mp hs; omega,?_,?_⟩
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hf
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hf

lemma band_cost {M L D ν : ℝ} {a : ℕ} (hν : 0 < ν) (hl : 1 ≤ L)
    (hd : 1 ≤ D) (hD : D^2 ≤ L ^ (1/3 : ℝ)) (hlarge : 18 / ν ≤ D)
    (ha : (a : ℝ) ≤ 2 * (M / L)) :
    (a : ℝ) * D * (1 + bandLo L)^2 ≤ ν * M := by
  let u := L ^ (1/3 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hl (by norm_num)
  have h0 : 0 < L := by linarith
  have hu3 : u ^ 3 = L := by
    unfold u; rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hu' : (bandLo L : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ u)).le
  have h1 : (1 + (bandLo L : ℝ))^2 ≤ (3*u)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : 18 * D ≤ ν * u := by
    have h := (div_le_iff₀ hν).mp hlarge
    nlinarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ D),mul_le_mul_of_nonneg_left hD hν.le]
  have hm : 0 ≤ M / L := by linarith [Nat.cast_nonneg (α := ℝ) a]
  calc (a : ℝ) * D * (1 + bandLo L)^2 ≤ 2 * (M/L) * D * (3*u)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right ha (by linarith)) h1 (by positivity) (by positivity)
    _ = 18 * D * (M/L * u^2) := by ring
    _ ≤ ν * u * (M/L * u^2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ν * M := by
      rw [show ν * u * (M/L * u^2) = ν * M / L * u^3 by ring,hu3,div_mul_cancel₀ _ h0.ne']

lemma band_hubs {b B : ℕ} (C : Circuit b B 5) {L D : ℝ} {m : ℕ} (hl : 1 ≤ L) (hd : 1 ≤ D)
    (hD : D^2 ≤ L ^ (1/3 : ℝ)) (hm : (2 : ℝ)^b / L ≤ 2 * m)
    (hw : (C.wires : ℝ) ≤ (2 : ℝ)^b * D / 8) :
    4 * hubTotal C (Hub5 C (bandHi L)) ≤ m := by
  have h0 : 0 < L := by linarith
  have hd0 : 0 < D := by linarith
  have hhi : L * D ≤ (bandHi L : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num, Real.rpow_add h0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by nlinarith) h0.le
  have hhi0 : 0 < (bandHi L : ℝ) := lt_of_lt_of_le (by positivity) hhi
  have hu := (Wires5.hubTotal_mul_le C (bandHi L)).trans
    (show C.outWires 1 + C.outWires 2 ≤ C.wires by rw [← Wires5.outWires_add]; omega)
  have h := ((Nat.cast_le (α := ℝ)).mpr hu).trans hw
  rw [Nat.cast_mul] at h
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ h0).mp hm) hd0.le
  have h2 := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg m)
  have hh : 4 * (hubTotal C (Hub5 C (bandHi L)) : ℝ) ≤ m := by
    rw [← mul_le_mul_iff_left₀ hhi0]; linarith only [h,h1,h2]
  exact_mod_cast hh

lemma log_scale_count {b : ℕ} {lam A : ℝ} (hl : 0 < lam) (ha : lam ≤ A)
    (hb : 2 ≤ (b : ℝ)) (hu : A ≤ b / (2 * logb 2 b)) :
    (numScales lam A : ℝ) ≤ (1 + (1 + |log lam|) / log (5/4)) * (1 + log b) := by
  have hlog : 1 ≤ logb 2 b := by
    rw [Real.logb, one_le_div (log_pos one_lt_two)]; exact log_le_log two_pos hb
  have he : A ≤ (b : ℝ) := hu.trans (div_le_self (by positivity) (by linarith))
  have h5 : 0 < log (5/4) := log_pos (by norm_num)
  have hx := log_nonneg (show 1 ≤ (b : ℝ) by linarith)
  have h0 := log_nonneg ((one_le_div hl).mpr ha)
  unfold numScales; rw [Nat.cast_add,Nat.cast_one]
  refine (add_le_add_right (Nat.floor_le (div_nonneg h0 h5.le)) 1).trans ?_
  rw [log_div (by linarith) hl.ne', add_mul, one_mul, div_mul_eq_mul_div]
  have h : log A - log lam ≤ (1 + |log lam|) * (1 + log b) := by
    nlinarith [log_le_log (by linarith : 0 < A) he,neg_le_abs (log lam),abs_nonneg (log lam)]
  linarith [div_le_div_of_nonneg_right h h5.le]

end
end SelectiveLookup.Thm12
