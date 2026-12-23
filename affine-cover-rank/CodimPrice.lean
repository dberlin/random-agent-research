import Codimension

namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

def codimFactor (α δ H : ℝ) : ℝ :=
  1 + 200 * (10 + 6*H + 3*logb 2 (1/δ))^2 / α

theorem codim_price {n s c : ℕ} {α δ H : ℝ} (f : Cube n → ℝ) (hf : f ≠ 0)
    (X Y : Finset (Cube n)) (D : Fin s → Space n) (a : Fin s → Cube n)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i) (cap : ∀ i, dim (perp (D i)) ≤ c)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (hn : 1 ≤ n) (ha : 0 < α) (large : α*n ≤ logb 2 (sp f))
    (hc : 1+(c:ℝ) ≤ H*logb 2 (2+n)) :
    let y := logb 2 (2+(tbl f X Y).rank)
    let q := logb 2 (2*(n:ℝ))
    let Q := codimFactor α δ H
    1 ≤ Q ∧ (n:ℝ) ≤ 1 + Q*q*(q+y) := by
  intro y q Q
  let r : ℝ := (tbl f X Y).rank
  let l := ⌈3 * ((c:ℝ) + 2 + logb 2 (1/δ))⌉₊
  let M := 2 * (2:ℝ)^l * r
  let B := 10 + 6*H + 3*logb 2 (1/δ)
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 1 ≤ q := by
    have h := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ 2*n by linarith)
    rwa [logb_self_eq_one (by norm_num)] at h
  have hp : 0 < H := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hc) (logb_nonneg (by norm_num) (by linarith))
  have hlog : logb 2 (2+n) ≤ 2*q := by
    have h := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : (0:ℝ)<2+n)
      (show (2:ℝ)+n ≤ 2*(2*n) by linarith)
    rw [logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num)] at h
    exact h.trans (by change 1+q ≤ _; linarith)
  have width := hc.trans (mul_le_mul_of_nonneg_left hlog hp.le)
  have hd := logb_inv_nonneg hδ h1
  have hb : 1 ≤ B := by unfold B; linarith
  have bl : 1 + (l:ℝ) ≤ B*q := by
    have ceil : (l:ℝ) < 3 * ((c:ℝ) + 2 + logb 2 (1/δ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    unfold B
    linarith only [ceil,width,hq,mul_le_mul_of_nonneg_left hq hd]
  have bc : (c:ℝ)+1 ≤ B*q := by
    have low : 3 * ((c:ℝ) + 2 + logb 2 (1/δ)) ≤ (l:ℝ) := Nat.le_ceil _
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have rp : 0 < r := by linarith
  have hy : 0 ≤ y := logb_nonneg (by norm_num) (show 1 ≤ 2+r by linarith)
  have bm : logb 2 M ≤ B*q+y := by
    unfold M
    rw [logb_mul (by positivity) rp.ne',logb_mul (by norm_num) (by positivity),
      logb_pow,logb_self_eq_one (by norm_num),mul_one]
    exact add_le_add bl (logb_le_logb_of_le (by norm_num) rp (show r ≤ 2+r by linarith))
  have b3 : logb 2 (3*M) ≤ 2 + (B*q+y) := by
    rw [logb_mul (by norm_num) (by unfold M; positivity)]
    refine add_le_add ?_ bm
    have h := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ)<3)
      (by norm_num : (3:ℝ) ≤ 2^2)
    rw [logb_pow,logb_self_eq_one (by norm_num)] at h
    norm_num at h; exact h
  have t : 1 ≤ B*q := one_le_mul_of_one_le_of_one_le hb hq
  have short : 24*logb 2 (3*M) + 48*((c:ℝ)+1) + 1 ≤ 98*(B*q+y) := by
    have b2 : 2 ≤ B := by unfold B; linarith
    linarith only [b3,bc,hy,hq,mul_le_mul_of_nonneg_right b2 (show 0 ≤ q by linarith)]
  have bound := large.trans (codimension_direct f hf X Y D a pieces cap hδ h1 floor)
  change α*n ≤ 1 + logb 2 M + 2*((c+1:ℕ):ℝ)*(24*logb 2 (3*M) + 48*((c+1:ℕ):ℝ) + 1) at bound
  push_cast at bound
  have u : 0 ≤ B*q+y := by linarith
  have price : α*n ≤ 200*(B*q)*(B*q+y) := by
    linarith only [bound,bm,t,hy,mul_le_mul_of_nonneg_left short (show 0 ≤ 2*((c:ℝ)+1) by positivity),
      mul_le_mul_of_nonneg_right bc u,mul_le_mul_of_nonneg_right t u]
  have q0 : 0 ≤ q := by linarith
  have qeq : Q = 1 + 200*B^2/α := rfl
  rw [qeq]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  calc
    (n:ℝ) ≤ 200*B^2/α*q*(q+y) := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
      have bigger : B*q+y ≤ B*(q+y) := by linarith only [mul_le_mul_of_nonneg_right hb hy]
      linarith only [price,mul_le_mul_of_nonneg_left bigger (show 0 ≤ 200*(B*q) by linarith)]
    _ ≤ 1 + (1 + 200*B^2/α)*q*(q+y) := by
      linarith only [mul_nonneg q0 (add_nonneg q0 hy)]

end
end AffineCoverRank.Flats
