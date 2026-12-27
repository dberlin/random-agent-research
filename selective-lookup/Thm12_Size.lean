module

public import Thm12_Scales

/-! # Theorem 12: uniform cost of the padded two-layer maps and actual wires -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset
noncomputable section

def mapPrice (c : ℝ) : ℝ := (c+1)^2 + (c+1)

def netPrice (C : ℝ) (Jt : ℕ) : ℝ :=
  17*C + 3 + Jt * 16 + (1 + Jt) * mapPrice (cOf C) +
    4 * 1024 * (1 + Jt * (cOf C + 2))

def cfgPrice (C lam : ℝ) (Jt : ℕ) : ℝ :=
  2*C + 3 + 2 * (4 / lam + Jt) * (cOf C + 1)

lemma scale_wires {M L c : ℝ} (hc : 0 < c) (hL : 16 ≤ L) (hu : L ^ 2 ≤ M) :
    0 < vS c M L ∧ (vS c M L : ℝ) * KS c M L ≤ mapPrice c * M := by
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hu
  let x := L ^ (3/4 : ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow h1 (by norm_num)
  have hx0 : 0 < x := by linarith
  have hxm : x ≤ M := by
    refine le_trans ?_ hu
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have he : L ^ (3/2 : ℝ) = x^2 := by
    unfold x; rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  let v := vS c M L
  have hv : (v : ℝ) < c * M / x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hxv : (v : ℝ) * x ≤ (c+1)*M := by
    have h := (lt_div_iff₀ hx0).mp (show (v : ℝ) - 1 < c*M/x by linarith)
    linarith
  have hK : (KS c M L : ℝ) ≤ (v : ℝ) * L ^ (3/2 : ℝ) / M + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  rw [he] at hK
  refine ⟨Nat.ceil_pos.mpr (by positivity), (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg v)).trans ?_⟩
  have hvM : (v : ℝ) ≤ (c+1)*M := (le_mul_of_one_le_right (Nat.cast_nonneg v) hx).trans hxv
  calc (v : ℝ) * ((v : ℝ) * x ^ 2 / M + 1) = (v * x)^2 / M + v := by ring
    _ ≤ ((c+1)*M)^2 / M + (c+1)*M := add_le_add
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxv 2) hM.le) hvM
    _ = mapPrice c * M := by unfold mapPrice; field_simp

lemma ceil_mul_le {c M : ℝ} (hc : 0 < c) (hM : 1 ≤ M) : (⌈c*M⌉₊ : ℝ) ≤ (c+1)*M := by
  linarith [Nat.ceil_lt_add_one (mul_nonneg hc.le (by linarith : 0 ≤ M))]

namespace Data
variable {b B : ℕ} (D : Data b B)

lemma cfg_cost {C lam : ℝ} (hC : 0 < C) (hl : 0 < lam) (hb : 1 ≤ (b : ℝ))
    (hn : ((B*b : ℕ) : ℝ) ≤ C * 2^b) (hJ : (D.J : ℝ) ≤ 4 / lam * b)
    (hV : D.V = ⌈cOf C * 2 ^ b⌉₊) (ht : D.Vt = ⌈cOf C * 2 ^ b⌉₊) :
    ((B*b : ℕ) : ℝ) + D.gatesD.card ≤ cfgPrice C lam D.JT * 2^b * b := by
  have hc : 0 < cOf C := by unfold cOf; positivity
  have hv := ceil_mul_le hc (one_le_pow₀ (n := b) one_le_two)
  have hg : D.gatesD.card ≤ B*b + 2^b + D.W12 + D.W12 := by
    simpa [sum_range_succ, base, mkN] using D.card_gatesD
  rw [W12,hV,ht] at hg
  have hg' := (Nat.cast_le (α := ℝ)).mpr hg
  push_cast at hg'
  have h₁ := mul_le_mul hJ hv (by positivity) (by positivity)
  have h₂ := mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg D.JT) hb) hv
    (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2*C+3) * 2^b)
  push_cast at hn ⊢
  unfold cfgPrice
  linarith only [hg',hn,h₁,h₂,h₃]

lemma wire_cost {C : ℝ} {N : Net5 b B} (hC : 0 < C)
    (hn : ((B*b : ℕ) : ℝ) ≤ C * 2^b) (hJ : 1 ≤ D.J) (hR : D.R = 1024)
    (ht : D.Vt = ⌈cOf C * 2 ^ b⌉₊)
    (ha : ∀ i, ((D.am i).v : ℝ) * (D.am i).K ≤ mapPrice (cOf C) * 2^b)
    (hm : ∀ j, 0 < (D.tm j).v ∧ ((D.tm j).v : ℝ) * (D.tm j).K ≤ mapPrice (cOf C) * 2^b)
    (hCt : ∀ j, D.Ct j = ⌈(2 : ℝ)^b / (D.tm j).v⌉₊)
    (hw : N.wireCount = (B * b + 2 ^ b) + (D.J * (16 * (B * b)) + 2 ^ b + D.JT * (16 * 2 ^ b)) +
        ((∑ i : Fin D.J, (D.am i).v * (D.am i).K) + 2 ^ b +
          ∑ j : Fin D.JT, (D.tm j).v * (D.tm j).K) + 4 * (D.J * D.E)) :
    (N.wireCount : ℝ) ≤ netPrice C D.JT * 2 ^ b * D.J := by
  have hc : 0 < cOf C := by unfold cOf; positivity
  have hp : 0 ≤ mapPrice (cOf C) := by unfold mapPrice; positivity
  have hv := ceil_mul_le hc (one_le_pow₀ (n := b) one_le_two)
  have hcopy (j : Fin D.JT) : (D.Ct j : ℝ) * (D.tm j).v ≤ (cOf C + 2) * 2^b := by
    have h0 : (0 : ℝ) < (D.tm j).v := by exact_mod_cast (hm j).1
    have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 : ℝ)^b / (D.tm j).v)
    have hu' := mul_lt_mul_of_pos_right hu h0
    rw [add_mul, div_mul_cancel₀ _ h0.ne'] at hu'
    have hh := (Nat.cast_le (α := ℝ)).mpr (D.hVt j)
    rw [ht] at hh
    rw [hCt]; linarith
  have hA := sum_le_sum (s := univ) (fun i _ => ha i)
  have hT := sum_le_sum (s := univ) (fun j _ => (hm j).2)
  have hE := sum_le_sum (s := univ) (fun j _ => hcopy j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hA hT hE
  have hJ' : (1 : ℝ) ≤ D.J := by exact_mod_cast hJ
  have h₁ := mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg D.J (α := ℝ))
  have h₂ := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg D.J (α := ℝ))
  have h₃ := le_mul_of_one_le_right (by positivity : 0 ≤ (C + 3 + D.JT * 16 + D.JT * mapPrice (cOf C)) * 2^b) hJ'
  rw [hw,D.E_eq,hR,netPrice]
  push_cast at hn h₂ ⊢
  linarith only [hn,hA,hT,h₁,h₂,h₃]

end Data
end
end SelectiveLookup.Thm12
