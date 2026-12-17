import ProjectedCounting.Fiber

/-! Binary quadratic Walsh coefficients. A low rank support is described by affine
constraints on the radical, not by testing every linear functional. -/
namespace ProjectedCounting
open scoped Classical
noncomputable section

def sign (a : Bit) : ℚ := if a = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := rfl
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]
@[simp] theorem abs_sign (a : Bit) : |sign a| = 1 := by rcases bit_cases a with rfl|rfl <;> simp

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [CharTwo.add_self_eq_zero]

theorem sign_sq (a : Bit) : sign a * sign a = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero, sign_zero]

variable {V : Type*} [AddCommGroup V] [Module Bit V]

/-- A normalized quadratic with its polar linear map. Linear terms are allowed. -/
structure Quad (V : Type*) [AddCommGroup V] [Module Bit V] where
  val : V → Bit
  polar : V →ₗ[Bit] Dual₂ V
  add : ∀ x h, val (x+h) = val x + val h + polar h x

theorem Quad.degree (q : Quad V) (a : Dual₂ V) (c : Bit) :
    DegreeLE 2 (fun v => q.val v + a v + c) := by
  intro h t x y
  simp only [delta, q.add, map_add]
  ring

variable [Fintype V]

def mean (f : V → ℚ) : ℚ := (∑ v, f v) / Fintype.card V

theorem mean_character (a : Dual₂ V) :
    mean (fun v => sign (a v)) = if a = 0 then 1 else 0 := by
  have hc : (Fintype.card V : ℚ) ≠ 0 := by positivity
  by_cases h : a = 0
  · simp [h, mean, hc]
  obtain ⟨u, hu⟩ : ∃ u, a u ≠ 0 := by
    by_contra! hn
    exact h (LinearMap.ext hn)
  have hs := Equiv.sum_comp (Equiv.addRight u) (fun x => sign (a x))
  change (∑ x, sign (a (x+u))) = ∑ x, sign (a x) at hs
  simp only [map_add, sign_add, (bit_cases (a u)).resolve_left hu, sign_one, mul_neg,
    mul_one, Finset.sum_neg_distrib] at hs
  have hz : (∑ x, sign (a x)) = 0 := by linarith
  simp [mean, h, hz]

namespace Quad

def walsh (q : Quad V) (a : Dual₂ V) : ℚ := mean fun v => sign (q.val v + a v)

def supported (q : Quad V) (a : Dual₂ V) : Prop :=
  ∀ h ∈ q.polar.ker, q.val h + a h = 0

def rank (q : Quad V) : ℕ := Module.finrank Bit q.polar.range

omit [Fintype V] in
private theorem shift_char (q : Quad V) (a : Dual₂ V) (x h : V) :
    sign (q.val (x+h) + a (x+h)) =
      sign (q.val x + a x) * sign (q.val h + a h) * sign (q.polar h x) := by
  rw [q.add, map_add, ← sign_add, ← sign_add]
  congr 1
  abel

theorem supported_of_ne_zero (q : Quad V) (a : Dual₂ V) (hw : q.walsh a ≠ 0) :
    q.supported a := by
  intro h hh
  by_contra hn
  have ht := Equiv.sum_comp (Equiv.addRight h) (fun x => sign (q.val x + a x))
  change (∑ x, sign (q.val (x+h) + a (x+h))) = ∑ x, sign (q.val x + a x) at ht
  simp only [shift_char, LinearMap.mem_ker.mp hh, LinearMap.zero_apply,
    (bit_cases _).resolve_left hn, sign_one, sign_zero, mul_neg, mul_one,
    Finset.sum_neg_distrib] at ht
  have hz : (∑ x, sign (q.val x + a x)) = 0 := by linarith
  exact hw (by simp [walsh, mean, hz])

omit [Module Bit V] in
private theorem mean_shift_square (f : V → ℚ) :
    mean f ^ 2 = mean (fun h => mean (fun x => f x * f (x+h))) := by
  have eq (x : V) : (∑ h, f (x+h)) = ∑ h, f h := Equiv.sum_comp (Equiv.addLeft x) f
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, eq, ← Finset.sum_mul]
  ring

variable [FiniteDimensional Bit V]

theorem walsh_sq (q : Quad V) (a : Dual₂ V) (ha : q.supported a) :
    q.walsh a ^ 2 = 1 / (2:ℚ)^q.rank := by
  have corr (h : V) : mean (fun x => sign (q.val x + a x) * sign (q.val (x+h) + a (x+h))) =
      if h ∈ q.polar.ker then 1 else 0 := by
    have aux (x : V) : sign (q.val x + a x) * sign (q.val (x+h) + a (x+h)) =
        sign (q.val h + a h) * sign (q.polar h x) := by
      rw [shift_char, ← mul_assoc, ← mul_assoc, sign_sq, one_mul]
    simp only [aux]
    have pull : ∀ (c : ℚ) (f : V → ℚ), mean (fun v => c * f v) = c * mean f := by
      intro c f
      simp only [mean, ← Finset.mul_sum, mul_div_assoc]
    rw [pull, mean_character]
    by_cases hh : h ∈ q.polar.ker
    · simp [LinearMap.mem_ker.mp hh, ha h hh]
    · simp [LinearMap.mem_ker] at hh ⊢
      simp [hh]
  let _ : Fintype q.polar.ker := Fintype.ofFinite _
  have ck : (Finset.univ.filter (fun h => h ∈ q.polar.ker)).card =
      2 ^ Module.finrank Bit q.polar.ker := by
    rw [← Fintype.card_coe]
    let E : ↥(Finset.univ.filter (fun h => h ∈ q.polar.ker)) ≃ q.polar.ker :=
      Equiv.subtypeEquivRight fun x => by simp
    rw [Fintype.card_congr E, Module.card_eq_pow_finrank (K := Bit), ZMod.card]
  unfold walsh
  rw [mean_shift_square]
  simp only [corr]
  simp only [mean, Finset.sum_boole, ck]
  rw [Module.card_eq_pow_finrank (K := Bit) (V := V), ZMod.card,
      ← q.polar.finrank_range_add_finrank_ker, pow_add]
  push_cast
  unfold rank
  field_simp

theorem walsh_ne_zero_iff (q : Quad V) (a : Dual₂ V) : q.walsh a ≠ 0 ↔ q.supported a := by
  refine ⟨q.supported_of_ne_zero a, fun h hz => ?_⟩
  have := q.walsh_sq a h
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at this
  exact (by positivity : (1:ℚ)/2^q.rank ≠ 0) this.symm

/-- Avoid a separate alternating-rank lemma: a rational Walsh coefficient
cannot have square 2^(-4k-1), since that would give a rational square root of 2. -/
theorem high_rank (q : Quad V) (a : Dual₂ V) (k : ℕ) (h : 4*k < q.rank) :
    |q.walsh a| ≤ 1 / (2:ℚ)^(2*k+1) := by
  by_cases hw : q.walsh a = 0
  · rw [hw, abs_zero]; positivity
  have hs := q.walsh_sq a (q.supported_of_ne_zero a hw)
  have hn : q.rank ≠ 4*k+1 := by
    intro hr
    rw [hr, show 4*k+1 = (2*k+1)*2-1 by omega] at hs
    have hu : (q.walsh a * (2:ℚ)^(2*k+1))^2 = 2 := by
      rw [mul_pow, hs, ← pow_mul, show (2*k+1)*2 = 4*k+1+1 by omega]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ (2:ℚ) (4*k+1)]
      field_simp
    have hr' : ((q.walsh a * (2:ℚ)^(2*k+1) : ℚ) : ℝ)^2 = 2 := by exact_mod_cast hu
    apply irrational_sqrt_two.ne_rat |q.walsh a * (2:ℚ)^(2*k+1)|
    rw [← hr', Real.sqrt_sq_eq_abs, Rat.cast_abs]
  have hu : |q.walsh a| ^ 2 ≤ (1 / (2:ℚ)^(2*k+1))^2 := by
    rw [sq_abs, hs, div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact le_of_sq_le_sq hu (by positivity)

/-- Radical equations cut out at most 2^rank linear frequencies. -/
theorem support_bound (q : Quad V) [Fintype (Dual₂ V)] :
    (Finset.univ.filter q.supported).card ≤ 2^q.rank := by
  let s := Finset.univ.filter q.supported
  by_cases h : s.Nonempty
  · obtain ⟨a,ha⟩ := h
    have h0 : q.supported a := (Finset.mem_filter.mp ha).2
    have vanish (b : ↥s) : q.polar.ker ≤ LinearMap.ker (b.val - a) := by
      intro x hx
      have h1 := (show q.supported b.val from (Finset.mem_filter.mp b.property).2) x hx
      have h2 := h0 x hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact add_left_cancel (h1.trans h2.symm)
    let _ : Finite (Dual₂ (V ⧸ q.polar.ker)) :=
      Finite.of_injective (fun g : Dual₂ (V ⧸ q.polar.ker) => g.toFun)
        (fun _ _ h => LinearMap.ext (congrFun h))
    let _ : Fintype (Dual₂ (V ⧸ q.polar.ker)) := Fintype.ofFinite _
    let f : ↥s → Dual₂ (V ⧸ q.polar.ker) := fun b => q.polar.ker.liftQ (b.val-a) (vanish b)
    have hi : Function.Injective f := by
      intro u v he
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      have hx : u.val x - a x = v.val x - a x :=
        congrArg (fun (l : Dual₂ (V ⧸ q.polar.ker)) => l (Submodule.Quotient.mk x)) he
      exact sub_left_inj.mp hx
    have hc := Fintype.card_le_of_injective f hi
    have hr : Module.finrank Bit (V ⧸ q.polar.ker) = q.rank := by
      unfold rank
      exact Nat.add_right_cancel (q.polar.ker.finrank_quotient_add_finrank.trans
        q.polar.finrank_range_add_finrank_ker.symm)
    rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := Bit), ZMod.card,
      Module.finrank_linearMap, Module.finrank_self, mul_one, hr] at hc
    exact hc
  · change s.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

end Quad
end
end ProjectedCounting
