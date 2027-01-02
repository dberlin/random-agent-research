module

public import ChartPrimitive

@[expose] public section
namespace SphericalCovering.ChartPi
open Real ChartPrimitive

/-! # A 2304-bit enclosure of π

For each reciprocal in Machin's formula, sum the positive and negative terms
separately in fixed point. The two downward roundings in a pair cost at most
one unit in either direction. Only natural arithmetic enters the kernel check. -/

private def part (s b j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => part s b j n + s / (b^(4*n+j) * (4*n+j))

private lemma term (s : ℕ) {b k : ℕ} (hb : 0 < b) (hk : 0 < k) :
    let q := s / (b^k * k)
    (q:ℝ) ≤ s * ((b:ℝ)⁻¹ ^ k / k) ∧ s * ((b:ℝ)⁻¹ ^ k / k) ≤ (q:ℝ) + 1 := by
  let d := b^k * k
  have hd : 0 < d := by unfold d; positivity
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  dsimp only
  rw [inv_pow, ← mul_div_assoc, ← div_eq_mul_inv, div_div, ← Nat.cast_pow, ← Nat.cast_mul,
    le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self s d,
    by exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (s/d))).le⟩

private lemma pair (n : ℕ) (x : ℝ) :
    atanPoly (2*(n+1)) x = atanPoly (2*n) x + x^(4*n+1) / ((4*n+1:ℕ):ℝ) -
      x^(4*n+3) / ((4*n+3:ℕ):ℝ) := by
  rw [show 2*(n+1) = 2*n+1+1 by omega, atanPoly, atanPoly, pow_succ (-1:ℝ),
    show (-1:ℝ)^(2*n) = 1 by rw [pow_mul]; norm_num,
    show 2*(2*n)+1 = 4*n+1 by omega, show 2*(2*n+1)+1 = 4*n+3 by omega]
  simp only [one_mul, neg_one_mul, neg_div, sub_eq_add_neg]

private lemma rounded (s : ℕ) {b : ℕ} (hb : 0 < b) (n : ℕ) :
    |s * atanPoly (2*n) (b:ℝ)⁻¹ - ((part s b 1 n:ℝ) - part s b 3 n)| ≤ (n:ℝ) := by
  induction n with
  | zero => simp [atanPoly, part]
  | succ n ih =>
    have h₁ := term s hb (show 0 < 4*n+1 by omega)
    have h₃ := term s hb (show 0 < 4*n+3 by omega)
    rw [part, part, Nat.cast_add, Nat.cast_add, Nat.cast_succ n, pair]
    rw [abs_le] at ih ⊢
    constructor <;> linarith only [ih.1, ih.2, h₁.1, h₁.2, h₃.1, h₃.2]

private lemma scaled {s b n : ℕ} (hb : 0 < b) (hs : s ≤ b^(4*n+1)) :
    |s * arctan (b:ℝ)⁻¹ - ((part s b 1 n:ℝ) - part s b 3 n)| ≤ (n:ℝ)+1 := by
  have ht := mul_le_mul_of_nonneg_left (atanPoly_error (2*n) (b:ℝ)⁻¹) (Nat.cast_nonneg (α := ℝ) s)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s), abs_of_pos (by positivity : 0 < (b:ℝ)⁻¹),
    show 2*(2*n)+1 = 4*n+1 by omega, inv_pow, ← div_eq_mul_inv] at ht
  have he := abs_le.mp (ht.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hs)))
  have hr := abs_le.mp (rounded s hb n)
  rw [abs_le]
  constructor <;> linarith only [he.1, he.2, hr.1, hr.2]

private lemma machin (d g n m q : ℕ) (hd : 0 < d) (hg : 0 < g)
    (h₅ : d*g ≤ 5^(4*n+1)) (h₂ : d*g ≤ 239^(4*m+1))
    (hl : q*g + 16*(part (d*g) 5 3 n + (n+1)) + 4*(part (d*g) 239 1 m + (m+1)) ≤
      16*part (d*g) 5 1 n + 4*part (d*g) 239 3 m)
    (hu : 16*(part (d*g) 5 1 n + (n+1)) + 4*(part (d*g) 239 3 m + (m+1)) ≤
      (q+1)*g + 16*part (d*g) 5 3 n + 4*part (d*g) 239 1 m) :
    (q:ℝ)/d ≤ π ∧ π ≤ ((q:ℝ)+1)/d := by
  have a := abs_le.mp (scaled (by decide) h₅)
  have b := abs_le.mp (scaled (by decide) h₂)
  have e := congrArg (fun x : ℝ => (d:ℝ)*g*x) four_mul_arctan_inv_5_sub_arctan_inv_239
  have l := Nat.cast_le (α := ℝ) |>.mpr hl
  have u := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at a b l u
  have hd' : (0:ℝ) < d := by positivity
  have hg' : (0:ℝ) < g := by positivity
  rw [div_le_iff₀ hd', le_div_iff₀ hd']
  constructor
  · apply le_of_mul_le_mul_right _ hg'
    linarith only [a.1, b.2, e, l]
  · apply le_of_mul_le_mul_right _ hg'
    linarith only [a.2, b.1, e, u]

/-- The integer part of `π * 2^2304`. -/
def numerator : ℕ :=
  0x3243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c89452821e638d01377be5466cf34e90c6cc0ac29b7c97c50dd3f84d5b5b54709179216d5d98979fb1bd1310ba698dfb5ac2ffd72dbd01adfb7b8e1afed6a267e96ba7c9045f12c7f9924a19947b3916cf70801f2e2858efc16636920d871574e69a458fea3f4933d7e0d95748f728eb658718bcd5882154aee7b54a41dc25a59b59c30d5392af26013c5d1b023286085f0ca417918b8db38ef8e79dcb0603a180e6c9e0e8bb01e8a3ed71577c1bd314b2778af2fda55605c60e65525f3aa55ab945748986263e8144055ca396a2aab10b6b4cc5c341141e8cea15486af7c72e993b3ee1411636fbc2a2ba9c55d741831f6ce5c3e169b87931eafd6ba336c24cf5c

/-- Twenty guard bits absorb both the truncated tails and the integer roundings. -/
theorem bound : (numerator:ℝ) / (2:ℝ)^2304 ≤ Real.pi ∧
    Real.pi ≤ ((numerator:ℝ)+1) / (2:ℝ)^2304 := by
  have hd : ((2^2304:ℕ):ℝ) = (2:ℝ)^2304 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hd]
  exact machin (2^2304) (2^20) 252 75 numerator (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SphericalCovering.ChartPi
