module

public import Move
public import MoveSelector

@[expose] public section
noncomputable section
namespace CorrelatedMask
open Finset JumpCharge
open scoped BigOperators Classical

abbrev Block (d : ℕ) := Fin (2 ^ d)
abbrev Site (d : ℕ) := Block d × Fin d
abbrev Word (d : ℕ) := Cube (Fin d)

variable {d : ℕ}

def live (b : Block d) : Finset (Site d) := univ.image (fun i => (b, i))

@[simp] theorem mem_live (s : Site d) (b : Block d) : s ∈ live b ↔ s.1 = b := by
  rcases s with ⟨j,i⟩
  simp [live, eq_comm]

theorem card_live (b : Block d) : (live b).card = d := by
  rw [live, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_univ,
    Fintype.card_fin]

/-- Push forward the uniform block index. The law has no input argument. -/
def law (d : ℕ) (H : Finset (Site d)) : ℝ :=
  ∑ b : Block d, if H = live b then 1 / (2 : ℝ)^d else 0

theorem average (f : Finset (Site d) → ℝ) :
    (∑ H, law d H * f H) = 𝔼 b, f (live b) := by
  simp only [law, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, ← mul_sum, expect_eq_sum_div_card, card_univ,
    Block, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul, mul_one]

theorem marginal (s : Site d) :
    (∑ H, if s ∈ H then law d H else 0) = 1 / (2 : ℝ)^d := by
  simpa [mul_ite, expect_eq_sum_div_card, Block] using
    average (fun H : Finset (Site d) => if s ∈ H then 1 else 0)

theorem mask (d : ℕ) : Move.Mask (fun _ => law d) (1 / (2 : ℝ)^d) := by
  apply Move.independent
  · exact fun _ => sum_nonneg fun _ _ => by split <;> positivity
  · simpa [expect_const univ_nonempty] using average (fun _ : Finset (Site d) => 1)
  · exact fun s => (marginal s).le

theorem probability (f : Cube (Site d) → Finset (Site d) → ℝ) :
    maskProb (fun _ => 1) (fun _ => law d) f = 𝔼 b, 𝔼 x, f x (live b) := by
  simp only [maskProb, maskMass, expect_const univ_nonempty, div_one, one_mul, average]
  rw [expect_comm]

def row (x : Cube (Site d)) (b : Block d) : Word d := fun i => x (b, i)

/-- In the Walsh convention `false` is the positive sign. -/
def hit (w : Word d) : ℝ := if w = (fun _ => false) then 1 else 0

def count (x : Cube (Site d)) : ℝ := ∑ b, hit (row x b)

theorem degree (d : ℕ) : Poly univ d (count (d := d)) := by
  have h : RationalWalsh.Degree (X := fun _ : Site d => Bool) d count := by
    apply RationalWalsh.Degree.sum univ (f := fun b x => hit (row x b))
    intro b _
    apply RationalWalsh.Degree.localize (live b) (card_live b).le
    intro x y he
    exact congrArg hit (funext fun i => he (b,i) (by simp))
  have he (z : Cube (Site d)) : Move.choose (X := fun _ => Bool)
      (fun _ => false, fun _ => true) z = z := by
    funext i
    cases hi : z i <;> simp [Move.choose, hi]
  simpa only [he] using Move.selector_poly h (fun _ => false, fun _ => true)

/-- Regrouping the actual fair bits into rows yields the product of uniform word laws. -/
theorem uniform_product (f : Block d → Word d → ℝ) :
    (𝔼 x, ∏ b, f b (row x b)) = ∏ b, 𝔼 w, f b w := by
  let e : Cube (Site d) ≃ (Block d → Word d) :=
    ⟨row, fun y s => y s.1 s.2, fun _ => rfl, fun _ => rfl⟩
  refine (Fintype.expect_equiv e _ (fun y => ∏ b, f b (y b)) (fun _ => rfl)).trans ?_
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow,
    ← Fintype.prod_sum, prod_div_distrib, prod_const, card_univ]

private theorem hit_mean (d : ℕ) : (𝔼 w : Word d, hit w) = 1 / (2 : ℝ)^d := by
  simp [hit, expect_eq_sum_div_card, Word, Cube]

theorem row_mean (b : Block d) : (𝔼 x, hit (row x b)) = 1 / (2 : ℝ)^d := by
  have h := uniform_product (fun j w => if j = b then hit w else 1)
  have he (j : Block d) : (𝔼 w : Word d, if j = b then hit w else 1) =
      if j = b then 1 / (2 : ℝ)^d else 1 := by
    by_cases hj : j = b <;> simp [hj, hit_mean, expect_const univ_nonempty]
  simpa only [he, prod_ite_eq', mem_univ, ite_true] using h

def noOther (x : Cube (Site d)) (b : Block d) : Prop :=
  ∀ j, j ≠ b → row x j ≠ (fun _ => false)

theorem exterior (b : Block d) :
    (𝔼 x, if noOther x b then (1 : ℝ) else 0) = (1 - 1 / (2 : ℝ)^d)^(2^d - 1) := by
  let g (j : Block d) (w : Word d) := if j = b then 1 else 1 - hit w
  have ind (x : Cube (Site d)) : (if noOther x b then (1 : ℝ) else 0) =
      ∏ j, g j (row x j) := by
    split
    · rename_i hx
      symm
      apply prod_eq_one
      intro j _
      by_cases hj : j = b
      · simp [g, hj]
      · simp [g, hj, hit, hx j hj]
    · rename_i hx
      unfold noOther at hx
      push Not at hx
      obtain ⟨j,hj,he⟩ := hx
      symm
      exact prod_eq_zero (mem_univ j) (by simp [g, hj, hit, he])
  simp only [ind, uniform_product]
  rw [← mul_prod_erase _ _ (mem_univ b)]
  have hb : (𝔼 w, g b w) = 1 := by simp [g, expect_const univ_nonempty]
  rw [hb, one_mul, ← show (univ.erase b).card = 2^d - 1 by
    simp [card_erase_of_mem, Block], ← prod_const]
  apply prod_congr rfl
  intro j hj
  simp only [g, ite_eq_right (mem_erase.mp hj).1, expect_sub_distrib, expect_const univ_nonempty,
    hit_mean]

theorem joint_exterior (d : ℕ) :
    (𝔼 b : Block d, 𝔼 x, if noOther x b then (1 : ℝ) else 0) =
      (1 - 1 / (2 : ℝ)^d)^(2^d - 1) := by
  simp only [exterior, expect_const univ_nonempty]

private theorem exp_bound {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.exp 1 ≤ (1 - 1 / (n : ℝ))^(n - 1) := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) - 1 := by linarith
  have he : (1 / ((n : ℝ) - 1) + 1)^(n - 1) ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / ((n : ℝ) - 1)))
      (n - 1)).trans_eq ?_
    rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      mul_one_div, div_self hp.ne']
  have hi : 1 - 1 / (n : ℝ) = 1 / (1 / ((n : ℝ) - 1) + 1) := by
    have hn' : 0 < (n : ℝ) := by linarith
    field_simp
    ring
  rw [hi, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) he

theorem exterior_lower (hd : 1 ≤ d) :
    1 / Real.exp 1 ≤ 𝔼 b : Block d, 𝔼 x, if noOther x b then (1 : ℝ) else 0 := by
  rw [joint_exterior]
  have hn : 2 ≤ (2 : ℕ)^d := by simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using exp_bound hn

variable {x : Cube (Site d)} {b : Block d}

theorem live_count (hx : noOther x b) (z : Cube (Site d)) :
    count (overwrite x (live b) z) = hit (row z b) := by
  rw [count, sum_eq_single_of_mem b (mem_univ b)]
  · apply congrArg hit
    funext i
    simp [row, overwrite]
  · intro j _ hj
    have he : row (overwrite x (live b) z) j = row x j := by
      funext i; simp [row, overwrite, hj]
    rw [he, hit, ite_eq_right (hx j hj)]

theorem mean (hx : noOther x b) : liveMean count x (live b) = 1 / (2 : ℝ)^d := by
  simpa only [liveMean, live_count hx, smul_eq_mul, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul] using row_mean b

theorem second (hx : noOther x b) :
    (𝔼 z, ‖count (overwrite x (live b) z)‖^2) = 1 / (2 : ℝ)^d := by
  have h (w : Word d) : ‖hit w‖^2 = hit w := by unfold hit; split <;> simp
  simp only [live_count hx, h, row_mean]

theorem variance (hx : noOther x b) : liveSigma count x (live b)^2 =
    1 / (2 : ℝ)^d - (1 / (2 : ℝ)^d)^2 := by
  have he := live_second_moment count x (live b) 0
  simp only [sub_zero] at he
  rw [second hx, mean hx, Real.norm_eq_abs, sq_abs] at he
  linarith only [he]

theorem fraction (hx : noOther x b) :
    Move.fraction count (live b) x = 1 - 1 / (2 : ℝ)^d := by
  rw [Move.fraction, variance hx, second hx, div_eq_iff (by positivity)]
  ring

private theorem rate_half (hd : 1 ≤ d) : 1 / (2 : ℝ)^d ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd

private theorem event_lower (hd : 1 ≤ d) (f : Cube (Site d) → Finset (Site d) → ℝ)
    (hf : ∀ y H, 0 ≤ f y H) (he : ∀ y j, noOther y j → f y (live j) = 1) :
    1 / Real.exp 1 ≤ maskProb (fun _ => 1) (fun _ => law d) f := by
  rw [probability]
  refine (exterior_lower hd).trans (expect_le_expect fun j _ => expect_le_expect fun y _ => ?_)
  split
  · rename_i hy; exact (he y j hy).ge
  · exact hf y _

theorem fraction_half (hd : 1 ≤ d) :
    1 / Real.exp 1 ≤ maskProb (fun _ => 1) (fun _ => law d)
      (fun y H => if 1/2 ≤ Move.fraction count H y then 1 else 0) := by
  refine event_lower hd _ (by intros; split <;> norm_num) ?_
  intro y j hy
  rw [fraction hy, ite_eq_left (by linarith [rate_half hd])]

theorem modal_one (hd : 1 ≤ d) :
    1 / Real.exp 1 ≤ maskProb (fun _ => 1) (fun _ => law d) (modal count 1) := by
  refine event_lower hd _ (by intros; unfold modal; split <;> norm_num) ?_
  intro y j hy
  have hp : 0 < 1 / (2 : ℝ)^d := by positivity
  have hs : 1 / (2 : ℝ)^d ≤ liveSigma count y (live j) := by
    apply le_of_sq_le_sq _ (show 0 ≤ liveSigma count y (live j) from Real.sqrt_nonneg _)
    rw [variance hy]
    nlinarith [rate_half hd]
  rw [modal, mean hy, Real.norm_eq_abs, abs_of_pos hp, one_mul, ite_eq_left ⟨hp.trans_le hs, hs⟩]

/-- For uniform starts (`u = 1`) even this single example forces the prefactor
in a `sqrt (p / τ)` bound at `τ = 1/2` to grow at least as `sqrt (2^d)`. -/
theorem necessary_factor (hd : 1 ≤ d) {A : ℝ}
    (h : maskProb (fun _ => 1) (fun _ => law d)
      (fun y H => if 1/2 ≤ Move.fraction count H y then 1 else 0) ≤
        A * Real.sqrt ((1 / (2 : ℝ)^d) / (1/2))) :
    Real.sqrt ((2 : ℝ)^d) / (Real.exp 1 * Real.sqrt 2) ≤ A := by
  have he := (fraction_half hd).trans h
  rw [show (1 / (2 : ℝ)^d) / (1/2) = 2 / (2 : ℝ)^d by ring,
    Real.sqrt_div (by norm_num), ← mul_div_assoc, le_div_iff₀ (by positivity)] at he
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at he
  rw [div_le_iff₀ (by positivity)]
  linarith only [he]

end CorrelatedMask
