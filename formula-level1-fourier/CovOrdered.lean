module

public import CovBound

/-! Coordinate changes and ordered Boolean targets. -/

@[expose] public section
namespace LevelOne.Cov
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : ℝ}

/-- New coordinate `i` supplies old coordinate `σ i`, with the specified polarity. -/
def axes (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) (x : Cube n) : Cube n :=
  fun i => if p i then x (σ.symm i) else !(x (σ.symm i))

theorem axes_bijective (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) : Bijective (axes σ p) := by
  let inv := axes σ.symm (p ∘ σ)
  have l : LeftInverse inv (axes σ p) := by
    intro x; funext i; cases h : p (σ i) <;> simp [inv, axes, h]
  have r : RightInverse inv (axes σ p) := by
    intro x; funext i; cases h : p i <;> simp [inv, axes, h]
  exact ⟨l.injective, r.surjective⟩

def transform (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) : Formula n → Formula n
  | .lit i b => .lit (σ.symm i) (if p i then b else !b)
  | .conj a b => .conj (transform σ p a) (transform σ p b)
  | .disj a b => .disj (transform σ p a) (transform σ p b)

theorem transform_eval (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) (f : Formula n) :
    (transform σ p f).eval = f.eval ∘ axes σ p := by
  funext x
  induction f with
  | lit i b => cases b <;> cases hp : p i <;> cases hx : x (σ.symm i) <;>
      simp [transform, axes, Formula.eval, hp, hx]
  | conj a b ha hb | disj a b ha hb => simp only [transform, Formula.eval, comp_apply] at *; rw [ha,hb]

theorem transform_leaves (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) (f : Formula n) :
    (transform σ p f).leaves = f.leaves := by
  induction f <;> simp_all [transform, Formula.leaves]

theorem covariance_axes (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) (F G : Cube n → ℝ) :
    covariance (F ∘ axes σ p) (G ∘ axes σ p) = covariance F G := by
  have e (H : Cube n → ℝ) : (𝔼 x, H (axes σ p x)) = 𝔼 x, H x :=
    Fintype.expect_bijective _ (axes_bijective σ p) _ _ fun _ => rfl
  simp only [covariance, comp_apply, e F, e G, e (fun x => F x * G x)]

theorem coeff_axes (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) (T : Cube n → Bool) (i : Fin n) :
    coeff (T ∘ axes σ p) i = sign (p (σ i)) * coeff T (σ i) := by
  unfold coeff
  rw [mul_expect]
  apply Fintype.expect_bijective _ (axes_bijective σ p)
  intro x
  have h : sign (axes σ p x (σ i)) = sign (p (σ i)) * sign (x i) := by
    cases he : p (σ i) <;> cases hx : x i <;> simp [axes, he, hx, sign]
  rw [h, comp_apply]
  linear_combination -sign (T (axes σ p x)) * sign (x i) * sign_sq (p (σ i))

def peak (T : Cube n → Bool) : ℝ :=
  (insert 0 (univ.image fun i => |coeff T i|)).max' (insert_nonempty _ _)

theorem peak_nn (T : Cube n → Bool) : 0 ≤ peak T := le_max' _ _ (mem_insert_self _ _)

theorem coeff_le_peak (T : Cube n → Bool) (i : Fin n) : |coeff T i| ≤ peak T :=
  le_max' (insert 0 (univ.image fun j => |coeff T j|)) _
    (mem_insert_of_mem (mem_image_of_mem (fun j => |coeff T j|) (mem_univ i)))

theorem peak_le {T : Cube n → Bool} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |coeff T i| ≤ b) : peak T ≤ b := by
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact h i

theorem peak_axes (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool) (T : Cube n → Bool) :
    peak (T ∘ axes σ p) = peak T := by
  apply le_antisymm <;> apply peak_le (peak_nn _) <;> intro i
  · rw [coeff_axes, abs_mul, sign_abs, one_mul]
    exact coeff_le_peak _ _
  · simpa only [coeff_axes, abs_mul, sign_abs, one_mul, Equiv.apply_symm_apply] using
      coeff_le_peak (T ∘ axes σ p) (σ.symm i)

def swap (i j : Fin n) (x : Cube n) : Cube n := x ∘ Equiv.swap i j

theorem swap_inv (i j : Fin n) : Involutive (swap i j) := by
  intro x; funext k; simp [swap]

theorem swap_pin (S : Finset (Fin n)) (x y : Cube n) {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    mix S x (swap i j y) = swap i j (mix S x y) := by
  funext k
  by_cases a : k = i
  · simp [swap, mix, a, hi, hj]
  by_cases b : k = j
  · simp [swap, mix, b, hi, hj]
  simp [swap, mix, Equiv.swap_apply_of_ne_of_ne a b]

theorem first_swap (G : Cube n → ℝ) (i j : Fin n) :
    first G i - first G j = 𝔼 x, G x * (sign (x i) - sign (x j)) := by
  simp only [mul_sub, expect_sub_distrib, first]

/-- Usual coordinate order and swap order, after orientation. -/
def Ordered (T : Cube n → Bool) : Prop :=
  Monotone T ∧ ∀ i j : Fin n, i < j → ∀ x : Cube n,
    x i = true → x j = false → T (swap i j x) ≤ T x

def UnateOrdered (T : Cube n → Bool) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → Bool), Ordered (T ∘ axes σ p)

theorem sign_mono : Monotone sign := by
  intro a b h; cases a <;> cases b <;> norm_num [sign]
  exact (by decide : ¬ true ≤ false) h

theorem ordered_pin {T : Cube n → Bool} (ht : Ordered T) (S : Finset (Fin n)) (x : Cube n)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≤ j) :
    |first (pin S x (val T)) j| ≤ first (pin S x (val T)) i := by
  let G := pin S x (val T)
  have pos : 0 ≤ first G j := by
    rw [first_diff]
    apply expect_nonneg
    intro y _
    apply div_nonneg _ (by norm_num)
    apply sub_nonneg.mpr
    apply sign_mono
    apply ht.1
    intro k
    by_cases hk : k = j <;> simp [mix, hk, hj]
  change |first G j| ≤ first G i
  rw [abs_of_nonneg pos]
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  have dom (y : Cube n) (a : y i = true) (b : y j = false) : G (swap i j y) ≤ G y := by
    unfold G pin val
    rw [swap_pin S x y hi hj]
    exact sign_mono (ht.2 i j hij _ (by simp [mix, hi, a]) (by simp [mix, hj, b]))
  let H := fun y : Cube n => G y * (sign (y i) - sign (y j))
  have e : (𝔼 y, H (swap i j y)) = 𝔼 y, H y :=
    Fintype.expect_bijective _ (swap_inv i j).bijective _ _ fun _ => rfl
  have pos' : 0 ≤ 𝔼 y, (H y + H (swap i j y)) := by
    apply expect_nonneg
    intro y _
    have a : swap i j y i = y j := by simp [swap]
    have b : swap i j y j = y i := by simp [swap]
    simp only [H, a, b]
    cases u : y i <;> cases v : y j <;> norm_num [sign]
    · have d := dom (swap i j y) (a.trans v) (b.trans u)
      rw [swap_inv i j y] at d
      linarith
    · linarith [dom y u v]
  rw [expect_add_distrib, e] at pos'
  apply sub_nonneg.mp
  rw [first_swap]
  change 0 ≤ 𝔼 y, H y
  linarith

theorem ordered_envelope {T : Cube n → Bool} (ht : Ordered T) : Envelope (val T) (peak T) := by
  intro S hs
  refine ⟨fun x => first (pin S x (val T)) (S.min' hs), fun x j hj =>
    ordered_pin ht S x (min'_mem S hs) hj (min'_le _ _ hj), ?_⟩
  rw [first_pin_mean S _ (min'_mem S hs)]
  exact (le_abs_self _).trans (coeff_le_peak _ _)

/-- Theorem 3, with explicit constant. -/
theorem unate_covariance (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    {T : Cube n → Bool} (ht : UnateOrdered T) :
    |covariance (val f.eval) (val T)| ≤ 3 * C * phi f.leaves * peak T := by
  obtain ⟨σ,p,ht⟩ := ht
  have b := covariance_bound h hc (transform σ p f) (peak_nn _) (ordered_envelope ht)
  rw [transform_eval, transform_leaves, peak_axes] at b
  rw [← covariance_axes σ p]
  exact b

end
end LevelOne.Cov
