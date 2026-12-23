import AffineSampler
import AffinePrivate
import SmallFloor
import Bounds

/-! Theorem 2 without pruning the row cover. At each sum, isolate sampled
representations against their chosen flat. A large sample of private points
would contradict the binary degree bound. -/
namespace AffineCoverRank.Flats
open Finset Real
open scoped Classical
noncomputable section
variable {n c s : ℕ} {δ : ℝ}

/-- A dense subset of a union of narrow affine pieces is dense on at least
one piece, regardless of how many pieces were used. -/
theorem dense_piece (S : Finset (Cube n)) (D : Fin s → Space n) (a : Fin s → Cube n)
    (cap : ∀ i, dim (perp (D i)) ≤ c) (cover : ∀ x ∈ S, ∃ i, x + a i ∈ D i)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (many : δ * 2 ^ n ≤ (S.card : ℝ)) :
    let l := ⌈3 * (c + 2 + logb 2 (1 / δ))⌉₊
    ∃ i, (2:ℝ)^n < 2 * 2^l * (S.filter fun x => x+a i ∈ D i).card := by
  intro l
  have hs : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) many
  obtain ⟨x₀,hx₀⟩ := card_pos.mp (show 0 < S.card by exact_mod_cast hs)
  obtain ⟨i₀,_⟩ := cover x₀ hx₀
  have choose_piece (x : Cube n) : ∃ i, x ∈ S → x+a i ∈ D i := by
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := cover x hx
      exact ⟨i,fun _ => hi⟩
    · exact ⟨i₀,fun h => (hx h).elim⟩
  choose owner ho using choose_piece
  by_contra! small
  let B (x : Cube n) := S.filter fun u => u + a (owner x) ∈ D (owner x)
  obtain ⟨A,b,J,hm,hit,iso⟩ := isolate_sample (l := l) S B (fun x _ => small (owner x))
  let i (y : Cube l) := owner (A y + b)
  have bound := private_flats (c := c) A b J (fun y => D (i y)) (fun y => a (i y))
    (fun y _ => cap _) (fun y hy => ho _ (hit y hy))
    (fun y hy y' hy' hn he => iso y hy y' hy' hn (mem_filter.mpr ⟨hit y' hy',he⟩))
  have bj : (J.card : ℝ) ≤ ∑ j ∈ range (c+1), (l.choose j : ℝ) := by exact_mod_cast bound
  have p : 0 < (2:ℝ)^l := by positivity
  have cheap : 2 * (J.card:ℝ) ≤ δ / 2 * 2^l := by
    refine (mul_le_mul_of_nonneg_left bj (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact (div_le_iff₀ p).mp (codim_choice hδ h1 c)
  have q : 0 < (2:ℝ)^n := by positivity
  linarith only [hm,mul_le_mul_of_nonneg_left many p.le,mul_le_mul_of_nonneg_left cheap q.le,
    mul_pos (mul_pos hδ p) q]

private lemma codim_estimate {l : ℕ} {r L : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hl : l = ⌈3 * (c + 2 + logb 2 (1 / δ))⌉₊) (hr : 1 ≤ r)
    (bound : let M := 2 * (2:ℝ)^l * r
             L ≤ 1 + logb 2 M + 2*((c+1:ℕ):ℝ)*(24*logb 2 (3*M) + 48*((c+1:ℕ):ℝ) + 1)) :
    L ≤ Mδ (δ/2) * (8 + 3 * logb 2 (1/δ))^3 * (1+c)^2 * (1+c+logb 2 r) := by
  have hpos : 0 < δ/2 := by positivity
  have hle : δ/2 ≤ 1 := by linarith
  have ha : 195 ≤ Aδ (δ/2) := by
    unfold Aδ
    apply (le_div_iff₀ hpos).mpr
    nlinarith [one_le_log_four_div hpos hle, logb_inv_nonneg hpos hle]
  have hu : 195 ≤ Uδ (δ/2) := by
    unfold Uδ
    have h : 1 ≤ (3 + logb 2 (1 / (δ/2)))^2 := by nlinarith [logb_inv_nonneg hpos hle]
    nlinarith
  have hm : 244 ≤ Mδ (δ/2) := by
    unfold Mδ
    nlinarith [logb_nonneg (by norm_num : (1:ℝ)<2) (one_le_Uδ hpos hle)]
  have he : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  refine codim_arith (s' := (2:ℝ)^l) (r' := r) c hδ h1 (by linarith) he (by rw [hl]) hr le_rfl ?_
  let a := logb 2 (2 * (2:ℝ)^l)
  let b := logb 2 (2 * (2:ℝ)^l * r)
  have ea : a = 1 + (l:ℝ) := by
    unfold a
    rw [logb_mul (by norm_num) (by positivity),logb_pow,logb_self_eq_one (by norm_num),mul_one]
  have a1 : 1 ≤ a := by rw [ea]; simp
  have ab : a ≤ b := by
    unfold b
    rw [logb_mul (by positivity) (by linarith : r ≠ 0)]
    exact le_add_of_nonneg_right (logb_nonneg (by norm_num) hr)
  have wle : (c:ℝ)+1 ≤ a := by
    have lo : 3 * ((c:ℝ)+2+logb 2 (1/δ)) ≤ (l:ℝ) := by rw [hl]; exact Nat.le_ceil _
    linarith [logb_inv_nonneg hδ h1]
  have h3 : logb 2 (3 * (2 * (2:ℝ)^l * r)) ≤ 2*b + 1 := by
    have p3 : logb 2 3 ≤ 2 := by
      have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<3)
        (by norm_num : (3:ℝ) ≤ 2^2)
      rw [logb_pow,logb_self_eq_one (by norm_num)] at h
      norm_num at h; exact h
    rw [logb_mul (by norm_num) (by positivity)]
    change logb 2 3 + b ≤ _
    linarith
  have hb : 0 ≤ b := by linarith
  have narrow : 24*logb 2 (3 * (2 * (2:ℝ)^l * r)) + 48*((c:ℝ)+1) + 1 ≤ 121*b := by linarith
  dsimp only at bound
  push_cast at bound
  change L ≤ 1 + b + 2*((c:ℝ)+1)*(24*logb 2 (3 * (2 * (2:ℝ)^l * r)) + 48*((c:ℝ)+1) + 1) at bound
  calc
    L ≤ 244*a*b := by
      nlinarith only [bound,mul_le_mul_of_nonneg_left narrow (show 0 ≤ 2*((c:ℝ)+1) by positivity),
        mul_le_mul_of_nonneg_right wle hb,mul_le_mul_of_nonneg_right a1 hb,ab,a1]
    _ ≤ Mδ (δ/2)*a^2*b := mul_le_mul_of_nonneg_right
      (mul_le_mul hm (by nlinarith) (by linarith) (by linarith)) hb

/-- Direct logarithmic floor dependence, with no bound on the number of pieces. -/
theorem codimension_direct (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i) (cap : ∀ i, dim (perp (D i)) ≤ c)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let l := ⌈3 * (c + 2 + logb 2 (1 / δ))⌉₊
    let M := 2 * (2:ℝ)^l * (tbl f X Y).rank
    logb 2 (sp f) ≤ 1 + logb 2 M + 2*((c+1:ℕ):ℝ)*(24*logb 2 (3*M) + 48*((c+1:ℕ):ℝ) + 1) := by
  intro l M
  let r : ℝ := (tbl f X Y).rank
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hm : 1 ≤ 2 * (2:ℝ)^l * r := by nlinarith [one_le_pow₀ (n := l) (by norm_num : (1:ℝ) ≤ 2)]
  apply mere_cover f hf (show 1 ≤ c+1 by omega) hm
  intro z
  let S := X.filter fun x => x + z ∈ Y
  obtain ⟨i,hbig⟩ := dense_piece S D a cap (fun x hx => (pieces x).mp (mem_filter.mp hx).1)
    hδ h1 (floor z)
  let T := S.filter fun x => x + a i ∈ D i
  have price := piece_charge f X Y T (D i) (a i) z (fun x hx => (pieces x).mpr ⟨i,hx⟩)
    (fun x hx => by
      obtain ⟨hS,hD⟩ := mem_filter.mp hx
      exact ⟨hD, (mem_filter.mp hS).2⟩)
  refine ⟨perp (D i), by have := cap i; omega, ?_⟩
  have hd : (2:ℝ)^dim (D i) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (dim_le _)
  have q := price.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  change (2:ℝ)^n < 2 * 2^l * T.card at hbig
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  unfold r
  linarith only [mul_le_mul_of_nonneg_right hbig.le (Nat.cast_nonneg (α := ℝ) (localSp f (perp (D i)) z)),
    mul_le_mul_of_nonneg_left q (show 0 ≤ 2 * (2:ℝ)^l by positivity)]

/-- Theorem 2 with its published constant, starting at the original matrix. -/
theorem codimension_rank (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i) (cap : ∀ i, dim (perp (D i)) ≤ c)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    logb 2 (sp f) ≤ Mδ (δ/2) * (8 + 3 * logb 2 (1/δ))^3 * (1+c)^2 *
      (1+c+logb 2 (tbl f X Y).rank) :=
  codim_estimate hδ h1 rfl (by exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1)
    (codimension_direct f hf X Y D a pieces cap hδ h1 floor)

end
end AffineCoverRank.Flats
