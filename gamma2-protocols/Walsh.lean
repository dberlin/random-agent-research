import Mathlib

/-!
# Walsh coefficients and the Walsh norm on `𝔽₂^d`

The cube is `Cube d = Fin d → ZMod 2`, the character of `u` is `chi u x = (-1)^(u·x)`, the
normalized Walsh coefficient is `wc g u = 2^(-d) ∑ x, g x * chi u x`, and the Walsh norm is
`wnorm g = ∑ u, |wc g u|` (the quantity `A(g)` of the paper).

* `sum_chi`, `inversion`, `parseval`: orthogonality, Fourier inversion and Parseval.
* `wc_const`, `wc_add`, `wc_smul`, `wc_sum`, `wc_chi`: linearity and the coefficients of
  constants and characters.
* `wnorm_eq_sign` (Section 5 of the paper): the sign table `1 - 2·1[z = 0]` of equality has Walsh
  norm `3 - 4/2^d` for `d ≥ 1`.
-/

namespace Gamma2Protocols

open Finset

/-- The sign `(-1)^a` of `a : ZMod 2`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sgn, h1, h2]

lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn, h1]

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sgn]

/-- The binary cube of dimension `d`. -/
abbrev Cube (d : ℕ) := Fin d → ZMod 2

variable {d : ℕ}

/-- The binary inner product `u · x`. -/
def dot (u x : Cube d) : ZMod 2 := ∑ i, u i * x i

/-- The character `x ↦ (-1)^(u · x)`. -/
def chi (u x : Cube d) : ℝ := sgn (dot u x)

lemma dot_comm (u x : Cube d) : dot u x = dot x u := by
  simp [dot, mul_comm]

lemma dot_add_right (u x y : Cube d) : dot u (x + y) = dot u x + dot u y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left (u v x : Cube d) : dot (u + v) x = dot u x + dot v x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma chi_comm (u x : Cube d) : chi u x = chi x u := by
  simp [chi, dot_comm]

lemma chi_add_right (u x y : Cube d) : chi u (x + y) = chi u x * chi u y := by
  simp [chi, dot_add_right, sgn_add]

lemma chi_add_left (u v x : Cube d) : chi (u + v) x = chi u x * chi v x := by
  simp [chi, dot_add_left, sgn_add]

lemma chi_mul_self (u x : Cube d) : chi u x * chi u x = 1 := sgn_mul_self _

lemma abs_chi (u x : Cube d) : |chi u x| = 1 := abs_sgn _

lemma chi_zero_left (x : Cube d) : chi 0 x = 1 := by
  simp [chi, dot, sgn]

lemma chi_zero_right (u : Cube d) : chi u 0 = 1 := by
  simp [chi, dot, sgn]

lemma card_cube : (Fintype.card (Cube d) : ℝ) = 2 ^ d := by
  simp [ZMod.card]

/-- Character sums: a nontrivial character sums to zero. -/
theorem sum_chi (u : Cube d) : ∑ x, chi u x = if u = 0 then (2 : ℝ) ^ d else 0 := by
  split_ifs with hu
  · subst hu
    simp [chi_zero_left]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hui : u i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    set e : Cube d := Pi.single i 1
    have he : chi u e = -1 := by
      have : dot u e = u i := by
        simp [dot, e, Pi.single_apply]
      simp [chi, this, hui, sgn]
    have hshift : ∑ x, chi u (x + e) = ∑ x, chi u x :=
      Fintype.sum_equiv (Equiv.addRight e) (fun x => chi u (x + e)) (fun x => chi u x)
        (fun x => rfl)
    have : ∑ x, chi u (x + e) = - ∑ x, chi u x := by
      simp [chi_add_right, he, Finset.sum_neg_distrib]
    linarith

lemma add_self_cube (v : Cube d) : v + v = 0 := by
  funext i
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  exact key _

lemma add_eq_zero_iff_eq' (u v : Cube d) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact key _ _ this
  · intro h
    subst h
    exact add_self_cube _

lemma two_pow_pos' : (0 : ℝ) < 2 ^ d := by positivity

/-- Normalized Walsh coefficient `ĝ(u) = 2^(-d) ∑ x, g x χ_u(x)`. -/
noncomputable def wc (g : Cube d → ℝ) (u : Cube d) : ℝ := ((2 : ℝ) ^ d)⁻¹ * ∑ x, g x * chi u x

/-- The Walsh norm `A(g) = ∑ u, |ĝ(u)|`. -/
noncomputable def wnorm (g : Cube d → ℝ) : ℝ := ∑ u, |wc g u|

lemma wnorm_nonneg (g : Cube d → ℝ) : 0 ≤ wnorm g :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Fourier inversion. -/
theorem inversion (g : Cube d → ℝ) (x : Cube d) : ∑ u, wc g u * chi u x = g x := by
  have key : ∀ y, ∑ u, chi u y * chi u x = if y = x then (2:ℝ) ^ d else 0 := by
    intro y
    have : ∀ u, chi u y * chi u x = chi (y + x) u := fun u => by
      rw [chi_comm (y + x), chi_add_right]
    simp_rw [this, sum_chi, add_eq_zero_iff_eq']
  calc ∑ u, wc g u * chi u x
      = ((2:ℝ) ^ d)⁻¹ * ∑ y, g y * ∑ u, chi u y * chi u x := by
        simp only [wc, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun u _ => ?_))
        ring
    _ = g x := by
        simp_rw [key, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        field_simp

/-- Coefficients of a product: `(fg)^(a) = ∑ b, f̂(b) ĝ(a + b)`. -/
theorem wc_mul (f g : Cube d → ℝ) (a : Cube d) :
    wc (fun x => f x * g x) a = ∑ b, wc f b * wc g (a + b) := by
  calc wc (fun x => f x * g x) a
      = ((2:ℝ) ^ d)⁻¹ * ∑ x, ∑ b, wc f b * (g x * chi (a + b) x) := by
        rw [wc]; congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp_rw [chi_add_left]
        conv_lhs => rw [← inversion f x]
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun b _ => by ring)
    _ = ∑ b, wc f b * wc g (a + b) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [show wc g (a + b) = ((2:ℝ) ^ d)⁻¹ * ∑ x, g x * chi (a + b) x from rfl,
          ← Finset.mul_sum]; ring

/-- **Submultiplicativity** `A(fg) ≤ A(f) A(g)`. -/
theorem wnorm_mul_le (f g : Cube d → ℝ) : wnorm (fun x => f x * g x) ≤ wnorm f * wnorm g := by
  unfold wnorm
  simp_rw [wc_mul]
  calc ∑ a, |∑ b, wc f b * wc g (a + b)| ≤ ∑ a, ∑ b, |wc f b| * |wc g (a + b)| := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ = ∑ b, |wc f b| * ∑ a, |wc g (a + b)| := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ = (∑ b, |wc f b|) * ∑ a, |wc g a| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        congr 1
        exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun a => rfl)

/-- `|g x| ≤ A(g)`. -/
theorem abs_le_wnorm (g : Cube d → ℝ) (x : Cube d) : |g x| ≤ wnorm g := by
  rw [← inversion g x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul, abs_chi, wnorm]

lemma wc_const (c : ℝ) (u : Cube d) : wc (fun _ => c) u = if u = 0 then c else 0 := by
  rw [wc, ← Finset.mul_sum, sum_chi]
  split_ifs
  · field_simp
  · simp

lemma wnorm_const (c : ℝ) : wnorm (fun _ : Cube d => c) = |c| := by
  simp [wnorm, wc_const, apply_ite]

lemma wc_add (f g : Cube d → ℝ) (u : Cube d) :
    wc (fun x => f x + g x) u = wc f u + wc g u := by
  simp only [wc, add_mul, Finset.sum_add_distrib, mul_add]

lemma wc_smul (c : ℝ) (f : Cube d → ℝ) (u : Cube d) :
    wc (fun x => c * f x) u = c * wc f u := by
  simp only [wc, mul_assoc, ← Finset.mul_sum]; ring

lemma wc_sub (f g : Cube d → ℝ) (u : Cube d) :
    wc (fun x => f x - g x) u = wc f u - wc g u := by
  simp only [wc, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma wc_sum {κ : Type*} (s : Finset κ) (F : κ → Cube d → ℝ) (u : Cube d) :
    wc (fun x => ∑ k ∈ s, F k x) u = ∑ k ∈ s, wc (F k) u := by
  simp only [wc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma wc_chi (w u : Cube d) : wc (chi w) u = if u = w then 1 else 0 := by
  have : ∀ x, chi w x * chi u x = chi (w + u) x := fun x => (chi_add_left _ _ _).symm
  rw [wc]; simp_rw [this, sum_chi, add_eq_zero_iff_eq']
  by_cases h : u = w
  · subst h; simp
  · simp [h, Ne.symm h]

lemma wnorm_smul (c : ℝ) (f : Cube d → ℝ) : wnorm (fun x => c * f x) = |c| * wnorm f := by
  simp [wnorm, wc_smul, abs_mul, Finset.mul_sum]

lemma wnorm_add_le (f g : Cube d → ℝ) : wnorm (fun x => f x + g x) ≤ wnorm f + wnorm g := by
  unfold wnorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun u _ => by rw [wc_add]; exact abs_add_le _ _)

/-- A combination of characters has Walsh norm at most the sum of the absolute weights. -/
theorem wnorm_chi_sum {κ : Type*} [Fintype κ] (c : κ → ℝ) (φ : κ → Cube d) :
    wnorm (fun x => ∑ k, c k * chi (φ k) x) ≤ ∑ k, |c k| := by
  unfold wnorm
  have h : ∀ u, wc (fun x => ∑ k, c k * chi (φ k) x) u = ∑ k, c k * (if u = φ k then 1 else 0) := by
    intro u
    rw [wc_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [wc_smul (c k) (chi (φ k)), wc_chi]
  simp_rw [h]
  calc ∑ u, |∑ k, c k * (if u = φ k then (1:ℝ) else 0)|
      ≤ ∑ u, ∑ k, |c k| * (if u = φ k then (1:ℝ) else 0) := by
        refine Finset.sum_le_sum (fun u _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl (fun k _ => ?_))))
        split_ifs <;> simp
    _ = ∑ k, |c k| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp [mul_ite]

/-- Composition with a linear map `E` whose transpose is `Et` does not increase the Walsh norm
(restriction to a subspace, in particular to a slice of fixed tag). -/
theorem wnorm_comp_le {e : ℕ} (E : Cube e → Cube d) (Et : Cube d → Cube e)
    (hadj : ∀ κ x, dot κ (E x) = dot (Et κ) x) (H : Cube d → ℝ) :
    wnorm (fun x => H (E x)) ≤ wnorm H := by
  have : (fun x => H (E x)) = fun x => ∑ κ, wc H κ * chi (Et κ) x := by
    funext x
    rw [← inversion H (E x)]
    refine Finset.sum_congr rfl (fun κ _ => ?_)
    simp [chi, hadj]
  rw [this]
  exact wnorm_chi_sum _ _

/-- Parseval's identity for the characters, in unnormalized form. -/
theorem parseval (c : Cube d → ℝ) :
    ∑ v, (∑ u, c u * chi u v) ^ 2 = 2 ^ d * ∑ u, c u ^ 2 := by
  have expand : ∀ v, (∑ u, c u * chi u v) ^ 2 =
      ∑ u, ∑ u', c u * c u' * chi (u + u') v := by
    intro v
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
    rw [chi_add_left]; ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (fun u _ => ?_)).trans (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_chi, add_eq_zero_iff_eq']
  simp [Finset.sum_ite_eq, sq, mul_comm]

/-- **Parseval bound** `A(g)^2 ≤ ∑ x, g(x)^2` (that is, `A(g) ≤ 2^(d/2) ‖g‖₂`). -/
theorem wnorm_sq_le (g : Cube d → ℝ) : wnorm g ^ 2 ≤ ∑ x, g x ^ 2 := by
  have hp := parseval (wc g)
  simp_rw [inversion] at hp
  have hcs : (∑ u, |wc g u|) ^ 2 ≤ (Finset.univ : Finset (Cube d)).card * ∑ u, |wc g u| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ] at hcs
  simp only [sq_abs] at hcs
  rw [wnorm, hp]
  calc (∑ u, |wc g u|) ^ 2 ≤ (Fintype.card (Cube d) : ℝ) * ∑ u, wc g u ^ 2 := by
        exact_mod_cast hcs
    _ = 2 ^ d * ∑ u, wc g u ^ 2 := by rw [card_cube]

/-- The coefficients of the point indicator at zero are all `2^(-d)`. -/
lemma wc_delta (u : Cube d) : wc (fun z => if z = 0 then (1:ℝ) else 0) u = ((2:ℝ) ^ d)⁻¹ := by
  simp [wc, ite_mul, chi_zero_right]

lemma sum_ite_zero (A B : ℝ) :
    ∑ u : Cube d, (if u = 0 then A else B) = 2 ^ d * B + (A - B) := by
  have : ∀ u : Cube d, (if u = 0 then A else B) = B + (if u = 0 then A - B else 0) := by
    intro u; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube,
    Finset.sum_ite_eq']
  simp

/-- **Walsh norm of the equality sign table** `F(z) = 1 - 2·1[z = 0]`: `A(F) = 3 - 4/2^d`. -/
theorem wnorm_eq_sign (hd : 1 ≤ d) :
    wnorm (fun z : Cube d => if z = 0 then (-1:ℝ) else 1) = 3 - 4 / 2 ^ d := by
  have hF : (fun z : Cube d => if z = 0 then (-1:ℝ) else 1) =
      fun z => (fun _ => (1:ℝ)) z + (-2) * (fun z => if z = 0 then (1:ℝ) else 0) z := by
    funext z; by_cases hz : z = 0 <;> simp [hz]; norm_num
  have hN : (2:ℝ) ≤ 2 ^ d := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hc : ∀ u : Cube d, |wc (fun z : Cube d => if z = 0 then (-1:ℝ) else 1) u| =
      if u = 0 then 1 - 2 / 2 ^ d else 2 / 2 ^ d := by
    intro u
    rw [hF, wc_add, wc_smul, wc_const, wc_delta]
    have hpos : (0:ℝ) < 2 ^ d := by positivity
    split_ifs
    · rw [abs_of_nonneg]
      · field_simp; ring
      · rw [show (1:ℝ) + -2 * ((2:ℝ) ^ d)⁻¹ = 1 - 2 / 2 ^ d by field_simp; ring, sub_nonneg,
          div_le_one hpos]; exact hN
    · rw [show (0:ℝ) + -2 * ((2:ℝ) ^ d)⁻¹ = -(2 / 2 ^ d) by field_simp; ring, abs_neg,
        abs_of_pos (by positivity)]
  rw [wnorm]
  simp_rw [hc]
  rw [sum_ite_zero]
  have hpos : (0:ℝ) < 2 ^ d := by positivity
  field_simp
  ring

end Gamma2Protocols
