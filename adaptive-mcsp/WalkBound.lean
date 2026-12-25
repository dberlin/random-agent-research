module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace AdaptiveMCSP
open Finset
open scoped Classical
noncomputable section

/-!
# Wide Replacement Walk Operator Norm Bound

Formalization of the walk operator norm bound from Section 3.1 ("Saving address bits at growing
gaps: Walk"):
- Uniform-weight `L^2` inner product, norm, and operator norm bounds on finite spaces.
- Outer-space averaging operator `A`, uniform projection `J`, and error `K = A - J`.
- Auxiliary shift-averaging operator `B`, uniform projection `P`, and zero-mass error `F = B - P`.
- Shift-invariance and cancellation lemma: between any two `P`'s in a single block of length `r`,
  any term with an intervening `F` vanishes.
- Single-block operator norm bound `8^r * δ^(r - 3 - v')`.
- Full walk operator norm and expectation bound `8^w * δ^(w - 3 * (w / r) - v)` across `w / r`
  blocks.
-/

/-! ### Section 1: Uniform `L^2` inner product, norm, and operator norm bounds -/

/-- Uniform-weight inner product on `Ω → ℝ`. -/
def uInner {Ω : Type*} [Fintype Ω] (u v : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, u ω * v ω

/-- Uniform-weight `L^2` norm on `Ω → ℝ`. -/
def uNorm {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) : ℝ :=
  Real.sqrt (uInner u u)

lemma uInner_comm {Ω : Type*} [Fintype Ω] (u v : Ω → ℝ) :
    uInner u v = uInner v u := by
  unfold uInner
  congr 1
  exact sum_congr rfl fun ω _ => mul_comm _ _

lemma uInner_self_nonneg {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) :
    0 ≤ uInner u u := by
  unfold uInner
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact sum_nonneg fun ω _ => mul_self_nonneg (u ω)

lemma uNorm_nonneg {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) :
    0 ≤ uNorm u :=
  Real.sqrt_nonneg _

lemma uNorm_sq {Ω : Type*} [Fintype Ω] (u : Ω → ℝ) :
    uNorm u ^ 2 = uInner u u :=
  Real.sq_sqrt (uInner_self_nonneg u)

lemma uNorm_zero {Ω : Type*} [Fintype Ω] :
    uNorm (0 : Ω → ℝ) = 0 := by
  simp [uNorm, uInner]

lemma uNorm_smul {Ω : Type*} [Fintype Ω] (a : ℝ) (u : Ω → ℝ) :
    uNorm (a • u) = |a| * uNorm u := by
  unfold uNorm uInner
  have hsum : ∑ ω : Ω, (a * u ω) * (a * u ω) = a ^ 2 * ∑ ω : Ω, u ω * u ω := by
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsum, ← mul_assoc, mul_comm ((Fintype.card Ω : ℝ)⁻¹) (a ^ 2), mul_assoc,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma uInner_abs_le {Ω : Type*} [Fintype Ω] (u v : Ω → ℝ) :
    |uInner u v| ≤ uNorm u * uNorm v := by
  have hcard : (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hcs : (∑ ω : Ω, u ω * v ω) ^ 2 ≤ (∑ ω : Ω, u ω ^ 2) * (∑ ω : Ω, v ω ^ 2) :=
    sum_mul_sq_le_sq_mul_sq univ u v
  have hsq : uInner u v ^ 2 ≤ (uNorm u * uNorm v) ^ 2 := by
    rw [mul_pow, uNorm_sq, uNorm_sq]
    unfold uInner
    have hu : ∑ ω : Ω, u ω * u ω = ∑ ω : Ω, u ω ^ 2 :=
      sum_congr rfl fun ω _ => (sq (u ω)).symm
    have hv : ∑ ω : Ω, v ω * v ω = ∑ ω : Ω, v ω ^ 2 :=
      sum_congr rfl fun ω _ => (sq (v ω)).symm
    rw [hu, hv]
    calc
      ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, u ω * v ω) ^ 2
          = ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * (∑ ω : Ω, u ω * v ω) ^ 2 := by ring
      _ ≤ ((Fintype.card Ω : ℝ)⁻¹) ^ 2 * ((∑ ω : Ω, u ω ^ 2) * (∑ ω : Ω, v ω ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, u ω ^ 2) *
            ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, v ω ^ 2) := by ring
  have hnn : 0 ≤ uNorm u * uNorm v := mul_nonneg (uNorm_nonneg u) (uNorm_nonneg v)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

lemma uNorm_add_le {Ω : Type*} [Fintype Ω] (u v : Ω → ℝ) :
    uNorm (u + v) ≤ uNorm u + uNorm v := by
  have hnn : 0 ≤ uNorm u + uNorm v := add_nonneg (uNorm_nonneg u) (uNorm_nonneg v)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hexp : uInner (u + v) (u + v) = uInner u u + 2 * uInner u v + uInner v v := by
    unfold uInner
    have : ∑ ω : Ω, (u ω + v ω) * (u ω + v ω) =
        (∑ ω : Ω, u ω * u ω) + 2 * (∑ ω : Ω, u ω * v ω) + ∑ ω : Ω, v ω * v ω := by
      simp_rw [add_mul, mul_add, sum_add_distrib, mul_comm (v _) (u _)]
      ring
    simp only [Pi.add_apply]
    rw [this]
    ring
  rw [hexp, add_sq, uNorm_sq, uNorm_sq]
  have hcs := le_trans (le_abs_self (uInner u v)) (uInner_abs_le u v)
  linarith

lemma uNorm_sum_le {ι Ω : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    uNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, uNorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [uNorm_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (uNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma uNorm_const_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    uNorm (fun _ : Ω => (1 : ℝ)) = 1 := by
  unfold uNorm uInner
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hpos]

/-- Operator norm bound `‖L‖ ≤ c` with respect to the uniform-weight `L^2` norm. -/
def OpNormLe {Ω : Type*} [Fintype Ω] (L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u : Ω → ℝ, uNorm (L u) ≤ c * uNorm u

lemma OpNormLe.mono {Ω : Type*} [Fintype Ω] {L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)} {c₁ c₂ : ℝ}
    (h : OpNormLe L c₁) (hle : c₁ ≤ c₂) : OpNormLe L c₂ :=
  ⟨h.1.trans hle, fun u => (h.2 u).trans (mul_le_mul_of_nonneg_right hle (uNorm_nonneg u))⟩

lemma OpNormLe.zero {Ω : Type*} [Fintype Ω] :
    OpNormLe (0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) 0 :=
  ⟨le_rfl, fun _ => by simp [uNorm_zero]⟩

lemma OpNormLe.id {Ω : Type*} [Fintype Ω] :
    OpNormLe (LinearMap.id : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) 1 :=
  ⟨zero_le_one, fun u => by simp⟩

lemma OpNormLe.add {Ω : Type*} [Fintype Ω] {L₁ L₂ : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)} {c₁ c₂ : ℝ}
    (h₁ : OpNormLe L₁ c₁) (h₂ : OpNormLe L₂ c₂) :
    OpNormLe (L₁ + L₂) (c₁ + c₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun u => ?_⟩
  calc
    uNorm ((L₁ + L₂) u) = uNorm (L₁ u + L₂ u) := rfl
    _ ≤ uNorm (L₁ u) + uNorm (L₂ u) := uNorm_add_le _ _
    _ ≤ c₁ * uNorm u + c₂ * uNorm u := add_le_add (h₁.2 u) (h₂.2 u)
    _ = (c₁ + c₂) * uNorm u := by ring

lemma OpNormLe.comp {Ω : Type*} [Fintype Ω] {L₁ L₂ : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)} {c₁ c₂ : ℝ}
    (h₁ : OpNormLe L₁ c₁) (h₂ : OpNormLe L₂ c₂) :
    OpNormLe (L₁.comp L₂) (c₁ * c₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun u => ?_⟩
  calc
    uNorm (L₁ (L₂ u)) ≤ c₁ * uNorm (L₂ u) := h₁.2 (L₂ u)
    _ ≤ c₁ * (c₂ * uNorm u) := mul_le_mul_of_nonneg_left (h₂.2 u) h₁.1
    _ = (c₁ * c₂) * uNorm u := by ring

lemma OpNormLe.smul {Ω : Type*} [Fintype Ω] {L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)} {a c : ℝ}
    (h : OpNormLe L c) :
    OpNormLe (a • L) (|a| * c) := by
  refine ⟨mul_nonneg (abs_nonneg a) h.1, fun u => ?_⟩
  calc
    uNorm ((a • L) u) = |a| * uNorm (L u) := uNorm_smul a (L u)
    _ ≤ |a| * (c * uNorm u) := mul_le_mul_of_nonneg_left (h.2 u) (abs_nonneg a)
    _ = (|a| * c) * uNorm u := by ring

private lemma linearMap_sum_apply {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [Module ℝ α] [Module ℝ β] (s : Finset ι) (L : ι → α →ₗ[ℝ] β) (x : α) :
    (∑ i ∈ s, L i) x = ∑ i ∈ s, L i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, ih]

private lemma linearMap_comp_sum {ι α β γ : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [AddCommMonoid γ] [Module ℝ α] [Module ℝ β] [Module ℝ γ]
    (s : Finset ι) (M : β →ₗ[ℝ] γ) (L : ι → α →ₗ[ℝ] β) :
    M.comp (∑ i ∈ s, L i) = ∑ i ∈ s, M.comp (L i) := by
  ext x; simp [linearMap_sum_apply, map_sum]

private lemma linearMap_sum_comp {ι α β γ : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [AddCommMonoid γ] [Module ℝ α] [Module ℝ β] [Module ℝ γ]
    (s : Finset ι) (L : ι → β →ₗ[ℝ] γ) (M : α →ₗ[ℝ] β) :
    (∑ i ∈ s, L i).comp M = ∑ i ∈ s, (L i).comp M := by
  ext x; simp [linearMap_sum_apply]

private lemma linearMap_sum_smul {ι α : Type*} [AddCommMonoid α] [Module ℝ α]
    (s : Finset ι) (c : ι → ℝ) (x : α) :
    (∑ i ∈ s, c i • x) = (∑ i ∈ s, c i) • x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, add_smul, ih]

lemma OpNormLe.sum {ι Ω : Type*} [Fintype Ω] (s : Finset ι)
    (L : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c : ι → ℝ)
    (h : ∀ i ∈ s, OpNormLe (L i) (c i)) :
    OpNormLe (∑ i ∈ s, L i) (∑ i ∈ s, c i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).1, fun u => ?_⟩
  rw [linearMap_sum_apply, sum_mul]
  exact (uNorm_sum_le s fun i => L i u).trans (sum_le_sum fun i hi => (h i hi).2 u)

lemma OpNormLe.expectation_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)} {c : ℝ} (h : OpNormLe L c) :
    |uInner (fun _ => 1) (L (fun _ => 1))| ≤ c := by
  calc
    |uInner (fun _ => 1) (L (fun _ => 1))|
        ≤ uNorm (fun _ : Ω => (1 : ℝ)) * uNorm (L (fun _ => 1)) := uInner_abs_le _ _
    _ = uNorm (L (fun _ => 1)) := by rw [uNorm_const_one, one_mul]
    _ ≤ c * uNorm (fun _ : Ω => (1 : ℝ)) := h.2 _
    _ = c := by rw [uNorm_const_one, mul_one]

/-- Lift a linear operator on `X → ℝ` to `X × H → ℝ`, acting on the first coordinate. -/
def liftLeft {X H : Type*} (M : (X → ℝ) →ₗ[ℝ] (X → ℝ)) :
    (X × H → ℝ) →ₗ[ℝ] (X × H → ℝ) where
  toFun g p := M (fun x => g (x, p.2)) p.1
  map_add' g₁ g₂ := by
    ext ⟨x, h⟩
    change M ((fun x' => g₁ (x', h)) + (fun x' => g₂ (x', h))) x = _
    rw [map_add]
    rfl
  map_smul' a g := by
    ext ⟨x, h⟩
    change M (a • fun x' => g (x', h)) x = _
    rw [map_smul]
    rfl

lemma liftLeft_comp {X H : Type*} (M₁ M₂ : (X → ℝ) →ₗ[ℝ] (X → ℝ)) :
    liftLeft (H := H) (M₁.comp M₂) = (liftLeft (H := H) M₁).comp (liftLeft (H := H) M₂) := by
  ext g ⟨x, h⟩
  rfl

lemma liftLeft_id {X H : Type*} :
    liftLeft (LinearMap.id : (X → ℝ) →ₗ[ℝ] (X → ℝ)) =
      (LinearMap.id : (X × H → ℝ) →ₗ[ℝ] (X × H → ℝ)) := by
  ext g ⟨x, h⟩
  rfl

lemma OpNormLe.liftLeft {X H : Type*} [Fintype X] [Fintype H]
    {M : (X → ℝ) →ₗ[ℝ] (X → ℝ)} {c : ℝ} (hM : OpNormLe M c) :
    OpNormLe (liftLeft (H := H) M) c := by
  refine ⟨hM.1, fun g => ?_⟩
  have hnn : 0 ≤ c * uNorm g := mul_nonneg hM.1 (uNorm_nonneg g)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, uNorm_sq]
  unfold uInner
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  have hstep : ∀ h : H,
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          (AdaptiveMCSP.liftLeft M g (x, h)) * (AdaptiveMCSP.liftLeft M g (x, h)) ≤
        c ^ 2 * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, g (x, h) * g (x, h)) := by
    intro h
    have h1 := hM.2 (fun x => g (x, h))
    have hsq : uNorm (M (fun x => g (x, h))) ^ 2 ≤ (c * uNorm (fun x => g (x, h))) ^ 2 :=
      pow_le_pow_left₀ (uNorm_nonneg _) h1 2
    rw [mul_pow, uNorm_sq, uNorm_sq] at hsq
    exact hsq
  calc
    (Fintype.card X : ℝ)⁻¹ * (Fintype.card H : ℝ)⁻¹ *
        ∑ h : H, ∑ x : X, AdaptiveMCSP.liftLeft M g (x, h) * AdaptiveMCSP.liftLeft M g (x, h)
        = (Fintype.card H : ℝ)⁻¹ * ∑ h : H,
            ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
              AdaptiveMCSP.liftLeft M g (x, h) * AdaptiveMCSP.liftLeft M g (x, h)) := by
          rw [← mul_sum, ← mul_assoc, mul_comm ((Fintype.card H : ℝ)⁻¹)]
    _ ≤ (Fintype.card H : ℝ)⁻¹ * ∑ h : H,
            (c ^ 2 * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, g (x, h) * g (x, h))) := by
          apply mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => hstep h)
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
    _ = c ^ 2 * ((Fintype.card X : ℝ)⁻¹ * (Fintype.card H : ℝ)⁻¹ *
            ∑ h : H, ∑ x : X, g (x, h) * g (x, h)) := by
          rw [← mul_sum, ← mul_sum]
          ring

/-! ### Section 2: Outer-space operators (`mulOp`, `avgPermOp`, `unifOp`) -/

/-- Pointwise multiplication operator `(mulOp f v) x = f x * v x`. -/
def mulOp {X : Type*} (f : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := f x * v x
  map_add' u v := by ext x; simp [mul_add]
  map_smul' a v := by ext x; simp [mul_left_comm]

/-- Uniform mean of a function on `X`. -/
def mean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x : X, f x

/-- Uniform averaging projection `(unifOp v) x = mean v`. -/
def unifOp {X : Type*} [Fintype X] : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v _ := mean v
  map_add' u v := by ext _; simp [mean, sum_add_distrib, mul_add]
  map_smul' a v := by ext _; simp [mean, ← mul_sum, mul_left_comm]

/-- Permutation operator `(permOp σ v) x = v (σ x)`. -/
def permOp {X : Type*} (σ : Equiv.Perm X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := v (σ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Averaging operator `(avgPermOp π v) x = |G|⁻¹ * ∑ g : G, v (π g x)`. -/
def avgPermOp {X G : Type*} [Fintype G] (π : G → Equiv.Perm X) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  ((Fintype.card G : ℝ)⁻¹) • ∑ g : G, permOp (π g)

lemma avgPermOp_apply {X G : Type*} [Fintype G] (π : G → Equiv.Perm X) (v : X → ℝ) (x : X) :
    avgPermOp π v x = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, v (π g x) := by
  simp [avgPermOp, linearMap_sum_apply, permOp]

lemma opNormLe_mulOp {X : Type*} [Fintype X] {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    OpNormLe (mulOp f) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  rw [one_mul]
  apply Real.sqrt_le_sqrt
  unfold uInner
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine sum_le_sum fun x _ => ?_
  have hfx : f x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hf x) 2).trans_eq (one_pow 2)
  calc
    (f x * v x) * (f x * v x) = f x ^ 2 * (v x * v x) := by ring
    _ ≤ 1 * (v x * v x) := mul_le_mul_of_nonneg_right hfx (mul_self_nonneg (v x))
    _ = v x * v x := one_mul _

lemma opNormLe_permOp {X : Type*} [Fintype X] (σ : Equiv.Perm X) :
    OpNormLe (permOp σ) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  rw [one_mul]
  apply le_of_eq
  unfold uNorm
  congr 1
  unfold uInner
  congr 1
  exact Equiv.sum_comp σ fun x => v x * v x

lemma opNormLe_avgPermOp {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (π : G → Equiv.Perm X) :
    OpNormLe (avgPermOp π) 1 := by
  have hsum : OpNormLe (∑ g : G, permOp (π g)) (∑ _g : G, (1 : ℝ)) :=
    OpNormLe.sum univ _ _ fun g _ => opNormLe_permOp (π g)
  have hsmul := hsum.smul (a := (Fintype.card G : ℝ)⁻¹)
  have hpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : |(Fintype.card G : ℝ)⁻¹| * ∑ _g : G, (1 : ℝ) = 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    simp [hpos]
  rw [hconst] at hsmul
  exact hsmul

lemma opNormLe_unifOp {X : Type*} [Fintype X] [Nonempty X] :
    OpNormLe (unifOp (X := X)) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  rw [one_mul]
  have hmean : |mean v| ≤ uNorm v := by
    have h1 : mean v = uInner (fun _ => 1) v := by
      simp [mean, uInner]
    rw [h1]
    calc
      |uInner (fun _ => 1) v| ≤ uNorm (fun _ : X => (1 : ℝ)) * uNorm v := uInner_abs_le _ _
      _ = uNorm v := by rw [uNorm_const_one, one_mul]
  have hnorm : uNorm (unifOp v) = |mean v| := by
    have : unifOp v = (mean v) • (fun _ : X => (1 : ℝ)) := by
      ext x; simp [unifOp]
    rw [this, uNorm_smul, uNorm_const_one, mul_one]
  rw [hnorm]
  exact hmean

lemma unifOp_comp_unifOp {X : Type*} [Fintype X] [Nonempty X] :
    (unifOp (X := X)).comp unifOp = unifOp := by
  ext v x
  have hpos : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [unifOp, mean, hpos]

lemma unifOp_mulOp_unifOp {X : Type*} [Fintype X] (f : X → ℝ) :
    (unifOp (X := X)).comp ((mulOp f).comp unifOp) = (mean f) • unifOp := by
  ext v x
  simp [unifOp, mulOp, mean, ← sum_mul, mul_assoc]

/-! ### Section 3: Interior chain bound for `M_{f_0} A ... M_{f_{m-1}} A` -/

/-- Alternating outer chain `M_{f_0} ∘ A ∘ M_{f_1} ∘ A ∘ ... ∘ M_{f_{m-1}} ∘ A`. -/
def outerChain {X : Type*} :
    (m : ℕ) → (Fin m → X → ℝ) → ((X → ℝ) →ₗ[ℝ] (X → ℝ)) → ((X → ℝ) →ₗ[ℝ] (X → ℝ))
  | 0, _, _ => LinearMap.id
  | m + 1, f, A =>
      (mulOp (f 0)).comp (A.comp (outerChain m (fun i => f i.succ) A))

/-- Single term in the `A = J + K` expansion of `outerChain`, indexed by `c : Fin m → Bool`
(`true` = `J`, `false` = `K`). -/
def outerChainTerm {X : Type*} [Fintype X] :
    (m : ℕ) → (Fin m → X → ℝ) → ((X → ℝ) →ₗ[ℝ] (X → ℝ)) → (Fin m → Bool) →
      ((X → ℝ) →ₗ[ℝ] (X → ℝ))
  | 0, _, _, _ => LinearMap.id
  | m + 1, f, K, c =>
      (mulOp (f 0)).comp
        ((if c 0 then unifOp else K).comp
          (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ)))

lemma outerChain_eq_sum {X : Type*} [Fintype X] :
    ∀ (m : ℕ) (f : Fin m → X → ℝ) (A : (X → ℝ) →ₗ[ℝ] (X → ℝ)),
      outerChain m f A = ∑ c : Fin m → Bool, outerChainTerm m f (A - unifOp) c
  | 0, f, A => by
    rw [Fintype.sum_unique]
    rfl
  | m + 1, f, A => by
    rw [outerChain, outerChain_eq_sum m (fun i => f i.succ) A]
    have hsplit :
        ∑ c : Fin (m + 1) → Bool, outerChainTerm (m + 1) f (A - unifOp) c =
          ∑ b : Bool, ∑ c' : Fin m → Bool,
            outerChainTerm (m + 1) f (A - unifOp) (Fin.cons b c') := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm _ _ ?_
      intro c
      simp
    rw [hsplit, Fintype.sum_bool]
    have hA : (mulOp (f 0)).comp (A.comp (∑ c, outerChainTerm m (fun i => f i.succ) (A - unifOp) c)) =
        (mulOp (f 0)).comp ((unifOp + (A - unifOp)).comp
          (∑ c, outerChainTerm m (fun i => f i.succ) (A - unifOp) c)) := by
      congr 2; abel
    rw [hA]
    simp only [outerChainTerm, Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
    simp only [linearMap_comp_sum, LinearMap.add_comp, LinearMap.comp_add]

private def leftUnif {X : Type*} [Fintype X] (b : Bool) : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  if b then unifOp else LinearMap.id

private def goodCount : (m : ℕ) → (Fin m → Prop) → (Fin m → Bool) → Bool → ℕ
  | 0, _, _, _ => 0
  | m + 1, exc, c, bLeft =>
      if c 0 then
        (if bLeft ∧ ¬ exc 0 then 1 else 0) +
          goodCount m (fun i => exc i.succ) (fun i => c i.succ) true
      else
        goodCount m (fun i => exc i.succ) (fun i => c i.succ) false

private def kCount : (m : ℕ) → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, c => (if c 0 then 0 else 1) + kCount m (fun i => c i.succ)

private def excCount : (m : ℕ) → (Fin m → Prop) → ℕ
  | 0, _ => 0
  | m + 1, exc => (if exc 0 then 1 else 0) + excCount m (fun i => exc i.succ)

private lemma excCount_eq_card :
    ∀ (m : ℕ) (exc : Fin m → Prop),
      excCount m exc = (univ.filter exc).card
  | 0, exc => by simp [excCount]
  | m + 1, exc => by
    rw [excCount, excCount_eq_card m (fun i => exc i.succ)]
    rw [Fin.univ_succ, filter_cons]
    split_ifs with h0
    · rw [card_cons, filter_map, card_map]
      change 1 + (univ.filter fun i : Fin m => exc i.succ).card =
        (univ.filter fun i : Fin m => exc i.succ).card + 1
      omega
    · rw [filter_map, card_map]
      change 0 + (univ.filter fun i : Fin m => exc i.succ).card =
        (univ.filter fun i : Fin m => exc i.succ).card
      omega

private lemma goodCount_le :
    ∀ (m : ℕ) (exc : Fin m → Prop) (c : Fin m → Bool) (bLeft : Bool),
      goodCount m exc c bLeft ≤ m
  | 0, _, _, _ => le_rfl
  | m + 1, exc, c, bLeft => by
    unfold goodCount
    split_ifs <;> have := goodCount_le m (fun i => exc i.succ) (fun i => c i.succ)
    · have := this true; omega
    · have := this true; omega
    · have := this false; omega

private lemma goodCount_add_kCount_ge :
    ∀ (m : ℕ) (exc : Fin m → Prop) (c : Fin m → Bool) (bLeft : Bool),
      m ≤ goodCount m exc c bLeft + 2 * kCount m c + excCount m exc +
        (if bLeft then 0 else 1)
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, exc, c, bLeft => by
    unfold goodCount kCount excCount
    cases hc : c 0 <;> cases hb : bLeft
    · have ih := goodCount_add_kCount_ge m (fun i => exc i.succ) (fun i => c i.succ) false
      simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      split_ifs <;> omega
    · have ih := goodCount_add_kCount_ge m (fun i => exc i.succ) (fun i => c i.succ) false
      simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte] at ih ⊢
      split_ifs <;> omega
    · have ih := goodCount_add_kCount_ge m (fun i => exc i.succ) (fun i => c i.succ) true
      simp only [↓reduceIte, Bool.false_eq_true, false_and] at ih ⊢
      split_ifs <;> omega
    · have ih := goodCount_add_kCount_ge m (fun i => exc i.succ) (fun i => c i.succ) true
      simp only [↓reduceIte, true_and] at ih ⊢
      split_ifs <;> omega

private lemma opNormLe_leftUnif_outerChainTerm {X : Type*} [Fintype X] [Nonempty X]
    {K : (X → ℝ) →ₗ[ℝ] (X → ℝ)} {δ : ℝ} (hδ0 : 0 ≤ δ) (hK : OpNormLe K (δ ^ 2)) :
    ∀ (m : ℕ) (f : Fin m → X → ℝ) (exc : Fin m → Prop) (c : Fin m → Bool) (bLeft : Bool),
      (∀ i x, |f i x| ≤ 1) →
      (∀ i, ¬ exc i → |mean (f i)| ≤ 2 * δ) →
      OpNormLe ((leftUnif bLeft).comp (outerChainTerm m f K c))
        ((2 * δ) ^ goodCount m exc c bLeft * (δ ^ 2) ^ kCount m c)
  | 0, f, exc, c, bLeft, _, _ => by
    simp only [outerChainTerm, LinearMap.comp_id, goodCount, kCount, pow_zero, mul_one]
    cases bLeft
    · exact OpNormLe.id
    · exact opNormLe_unifOp (X := X)
  | m + 1, f, exc, c, bLeft, hf, hmean => by
    have ih := fun b' =>
      opNormLe_leftUnif_outerChainTerm hδ0 hK m
        (fun i => f i.succ) (fun i => exc i.succ) (fun i => c i.succ) b'
        (fun i => hf i.succ) (fun i => hmean i.succ)
    unfold outerChainTerm goodCount kCount
    cases hc : c 0
    · -- c 0 = false: E_0 = K
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfactor :
          (leftUnif bLeft).comp
              ((mulOp (f 0)).comp (K.comp (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ)))) =
            ((leftUnif bLeft).comp ((mulOp (f 0)).comp K)).comp
              ((leftUnif false).comp (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ))) := by
        simp [leftUnif, LinearMap.comp_assoc]
      rw [hfactor]
      have hleft : OpNormLe (leftUnif (X := X) bLeft) 1 := by
        cases bLeft
        · exact OpNormLe.id (Ω := X)
        · exact opNormLe_unifOp (X := X)
      have hhead : OpNormLe ((leftUnif bLeft).comp ((mulOp (f 0)).comp K)) (δ ^ 2) := by
        have h := hleft.comp ((opNormLe_mulOp (hf 0)).comp hK)
        simpa [one_mul] using h
      have hcomp := hhead.comp (ih false)
      convert hcomp using 1
      rw [pow_add, pow_one]
      ring
    · -- c 0 = true: E_0 = J = J ∘ J
      simp only [↓reduceIte]
      have hfactor :
          (leftUnif bLeft).comp
              ((mulOp (f 0)).comp (unifOp.comp (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ)))) =
            ((leftUnif bLeft).comp ((mulOp (f 0)).comp unifOp)).comp
              ((leftUnif true).comp (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ))) := by
        simp only [leftUnif, ↓reduceIte, LinearMap.comp_assoc]
        congr 2
        symm
        calc
          (unifOp (X := X)).comp (unifOp.comp (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ)))
              = ((unifOp (X := X)).comp unifOp).comp (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ)) :=
                (LinearMap.comp_assoc _ _ _).symm
          _ = unifOp.comp (outerChainTerm m (fun i => f i.succ) K (fun i => c i.succ)) := by
                rw [unifOp_comp_unifOp]
      rw [hfactor]
      have hhead :
          OpNormLe ((leftUnif bLeft).comp ((mulOp (f 0)).comp unifOp))
            ((2 * δ) ^ (if bLeft ∧ ¬ exc 0 then 1 else 0)) := by
        split_ifs with hgood
        · rcases hgood with ⟨rfl, hne⟩
          simp only [leftUnif, ↓reduceIte, pow_one]
          rw [unifOp_mulOp_unifOp]
          have hsm := (opNormLe_unifOp (X := X)).smul (a := mean (f 0))
          rw [mul_one] at hsm
          exact hsm.mono (hmean 0 hne)
        · simp only [pow_zero]
          have hleft : OpNormLe (leftUnif (X := X) bLeft) 1 := by
            cases bLeft
            · exact OpNormLe.id (Ω := X)
            · exact opNormLe_unifOp (X := X)
          have h := hleft.comp ((opNormLe_mulOp (hf 0)).comp (opNormLe_unifOp (X := X)))
          simpa [one_mul] using h
      have hcomp := hhead.comp (ih true)
      convert hcomp using 1
      rw [pow_add, zero_add]
      ring

/-- Single-run interior operator bound: if at most `v'` of the `m` functions `f_i` fail
`|mean (f_i)| ≤ 2 * δ`, then `‖M_{f_0} A ... M_{f_{m-1}} A‖ ≤ 4^m * δ^(m - 1 - v')`. -/
theorem opNormLe_outerChain {X : Type*} [Fintype X] [Nonempty X]
    {A : (X → ℝ) →ₗ[ℝ] (X → ℝ)} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : OpNormLe (A - unifOp) (δ ^ 2))
    {m v' : ℕ} (f : Fin m → X → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    (hbad : (univ.filter fun i : Fin m => 2 * δ < |mean (f i)|).card ≤ v') :
    OpNormLe (outerChain m f A) ((4 : ℝ) ^ m * δ ^ (m - 1 - v')) := by
  rw [outerChain_eq_sum]
  let exc : Fin m → Prop := fun i => 2 * δ < |mean (f i)|
  have hmean : ∀ i, ¬ exc i → |mean (f i)| ≤ 2 * δ := fun i h => not_lt.mp h
  have hexc : excCount m exc ≤ v' := by
    rw [excCount_eq_card]
    exact hbad
  have hterm : ∀ c : Fin m → Bool,
      OpNormLe (outerChainTerm m f (A - unifOp) c) ((2 : ℝ) ^ m * δ ^ (m - 1 - v')) := by
    intro c
    have h0 := opNormLe_leftUnif_outerChainTerm hδ0 hA m f exc c false hf hmean
    simp only [leftUnif, Bool.false_eq_true, ↓reduceIte, LinearMap.id_comp] at h0
    refine h0.mono ?_
    rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    have hg : goodCount m exc c false ≤ m := goodCount_le m exc c false
    have hexp : m - 1 - v' ≤ goodCount m exc c false + 2 * kCount m c := by
      have hge := goodCount_add_kCount_ge m exc c false
      simp only [Bool.false_eq_true, ↓reduceIte] at hge
      omega
    have h2 : (2 : ℝ) ^ goodCount m exc c false ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) hg
    have hd : δ ^ (goodCount m exc c false + 2 * kCount m c) ≤ δ ^ (m - 1 - v') :=
      pow_le_pow_of_le_one hδ0 hδ1 hexp
    exact mul_le_mul h2 hd (pow_nonneg hδ0 _) (by positivity)
  have hsum := OpNormLe.sum univ (fun c : Fin m → Bool => outerChainTerm m f (A - unifOp) c)
    (fun _ => (2 : ℝ) ^ m * δ ^ (m - 1 - v')) (fun c _ => hterm c)
  refine hsum.mono ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have : ((2 : ℝ) ^ m) * ((2 : ℝ) ^ m * δ ^ (m - 1 - v')) = (4 : ℝ) ^ m * δ ^ (m - 1 - v') := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  exact le_of_eq this

/-! ### Section 4: Product-space operators (`stepOp`, `shiftBy`, `shiftOp`, `projH`) -/

section ProductSpace

variable {X G : Type*} [Fintype X] [Fintype G] [AddCommGroup G] {r : ℕ}

/-- Walk step operator `(stepOp π f i g) (x, h) = f x * g (π (h i) x, h)`. -/
def stepOp (π : G → Equiv.Perm X) (f : X → ℝ) (i : Fin r) :
    (X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ) where
  toFun g p := f p.1 * g (π (p.2 i) p.1, p.2)
  map_add' g₁ g₂ := by ext ⟨x, h⟩; simp [mul_add]
  map_smul' a g := by ext ⟨x, h⟩; simp [mul_left_comm]

/-- Auxiliary shift operator `(shiftBy s g) (x, h) = g (x, h + s)`. -/
def shiftBy (s : Fin r → G) :
    (X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ) where
  toFun g p := g (p.1, p.2 + s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Weighted shift-averaging operator `∑ s, ν s • shiftBy s`. -/
def shiftOp (ν : (Fin r → G) → ℝ) :
    (X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ) :=
  ∑ s : Fin r → G, ν s • shiftBy s

/-- Uniform averaging projection on the auxiliary space `H = Fin r → G`. -/
def projH : (X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ) :=
  shiftOp (fun _ => (Fintype.card (Fin r → G) : ℝ)⁻¹)

omit [Fintype X] in
lemma shiftOp_apply (ν : (Fin r → G) → ℝ) (g : X × (Fin r → G) → ℝ)
    (x : X) (h : Fin r → G) :
    shiftOp ν g (x, h) = ∑ s : Fin r → G, ν s * g (x, h + s) := by
  simp [shiftOp, linearMap_sum_apply, shiftBy]

omit [Fintype X] in
lemma projH_apply (g : X × (Fin r → G) → ℝ) (x : X) (h : Fin r → G) :
    projH g (x, h) = (Fintype.card (Fin r → G) : ℝ)⁻¹ * ∑ h' : Fin r → G, g (x, h') := by
  rw [projH, shiftOp_apply, ← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft h) fun h' => g (x, h')

omit [AddCommGroup G] in
lemma opNormLe_stepOp (π : G → Equiv.Perm X) {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) (i : Fin r) :
    OpNormLe (stepOp π f i) 1 := by
  refine ⟨zero_le_one, fun g => ?_⟩
  rw [one_mul]
  apply Real.sqrt_le_sqrt
  unfold uInner
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_le_sum fun h _ => ?_
  calc
    ∑ x : X, stepOp π f i g (x, h) * stepOp π f i g (x, h)
        ≤ ∑ x : X, g (π (h i) x, h) * g (π (h i) x, h) := by
          refine sum_le_sum fun x _ => ?_
          have hfx : f x ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hf x) 2).trans_eq (one_pow 2)
          calc
            (f x * g (π (h i) x, h)) * (f x * g (π (h i) x, h))
                = f x ^ 2 * (g (π (h i) x, h) * g (π (h i) x, h)) := by ring
            _ ≤ 1 * (g (π (h i) x, h) * g (π (h i) x, h)) :=
                  mul_le_mul_of_nonneg_right hfx (mul_self_nonneg _)
            _ = g (π (h i) x, h) * g (π (h i) x, h) := one_mul _
    _ = ∑ x : X, g (x, h) * g (x, h) :=
          Equiv.sum_comp (π (h i)) fun x => g (x, h) * g (x, h)

lemma opNormLe_shiftBy (s : Fin r → G) :
    OpNormLe (shiftBy (X := X) s) 1 := by
  refine ⟨zero_le_one, fun g => ?_⟩
  rw [one_mul]
  apply le_of_eq
  unfold uNorm
  congr 1
  unfold uInner
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  exact Equiv.sum_comp (Equiv.addRight s) fun h => g (x, h) * g (x, h)

lemma opNormLe_shiftOp {μ : (Fin r → G) → ℝ}
    (hnn : ∀ s, 0 ≤ μ s) (hsum : ∑ s : Fin r → G, μ s = 1) :
    OpNormLe (shiftOp (X := X) μ) 1 := by
  have h := OpNormLe.sum univ (fun s => μ s • shiftBy (X := X) s) (fun s => |μ s| * 1)
    fun s _ => (opNormLe_shiftBy s).smul
  refine h.mono ?_
  have : ∑ s : Fin r → G, |μ s| * 1 = 1 := by
    simp_rw [mul_one]
    rw [sum_congr rfl fun s _ => abs_of_nonneg (hnn s), hsum]
  exact le_of_eq this

lemma opNormLe_projH :
    OpNormLe (projH (X := X) (G := G) (r := r)) 1 := by
  apply opNormLe_shiftOp
  · intro _; exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · simp

omit [Fintype X] in
lemma projH_comp_projH :
    (projH (X := X) (G := G) (r := r)).comp projH = projH := by
  ext g ⟨x, h⟩
  simp [projH_apply]

omit [Fintype X] in
lemma projH_comm_liftLeft (M : (X → ℝ) →ₗ[ℝ] (X → ℝ)) :
    (projH (X := X) (G := G) (r := r)).comp (liftLeft M) = (liftLeft M).comp projH := by
  ext g ⟨x, h⟩
  simp only [LinearMap.comp_apply, projH_apply, liftLeft, LinearMap.coe_mk, AddHom.coe_mk]
  have hfun : (fun x' => (Fintype.card (Fin r → G) : ℝ)⁻¹ * ∑ h' : Fin r → G, g (x', h')) =
      (Fintype.card (Fin r → G) : ℝ)⁻¹ • ∑ h' : Fin r → G, fun x' => g (x', h') := by
    ext x'
    simp [Finset.sum_apply]
  rw [hfun, map_smul, map_sum]
  simp [Finset.sum_apply]

/-- Averaging `h' ↦ φ (h' i)` uniformly over `H = Fin r → G` equals averaging `φ` over `G`. -/
lemma avg_eval_coord (i : Fin r) (φ : G → ℝ) :
    (Fintype.card (Fin r → G) : ℝ)⁻¹ * ∑ h : Fin r → G, φ (h i) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, φ g := by
  let e := Equiv.piSplitAt i (fun _ : Fin r => G)
  have hsum : ∑ h : Fin r → G, φ (h i) =
      ∑ p : G × ({j : Fin r // j ≠ i} → G), φ p.1 :=
    Fintype.sum_equiv e _ _ (fun h => rfl)
  rw [hsum, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hcard : Fintype.card (Fin r → G) =
      Fintype.card G * Fintype.card ({j : Fin r // j ≠ i} → G) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have hne : (Fintype.card ({j : Fin r // j ≠ i} → G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard, Nat.cast_mul, mul_inv]
  field_simp [hne]

omit [Fintype X] in
lemma projH_stepOp_projH (π : G → Equiv.Perm X) (f : X → ℝ) (i : Fin r) :
    (projH (X := X) (G := G) (r := r)).comp ((stepOp π f i).comp projH) =
      (liftLeft ((mulOp f).comp (avgPermOp π))).comp projH := by
  ext g ⟨x, h⟩
  simp only [LinearMap.comp_apply, projH_apply, stepOp, liftLeft, mulOp, avgPermOp_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_sum, mul_left_comm]
  congr 1
  exact avg_eval_coord i (fun a =>
    (Fintype.card (Fin r → G) : ℝ)⁻¹ * ∑ h' : Fin r → G, g (π a x, h'))

/-! ### Section 5: Shift-invariance and the Cancellation Lemma -/

/-- A slice of steps `T_a ∘ S_{s a} ∘ T_{a+1} ∘ ... ∘ S_{s (a + d - 1)} ∘ T_{a + d}`
using coordinates `a, a+1, ..., a+d` (all distinct since `a + d < r`). -/
def shiftSlice (π : G → Equiv.Perm X) (f : Fin r → X → ℝ) (s : ℕ → (Fin r → G)) :
    (a d : ℕ) → (a + d < r) →
      ((X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ))
  | a, 0, h => stepOp π (f ⟨a, h⟩) ⟨a, h⟩
  | a, d + 1, h =>
      (stepOp π (f ⟨a, by omega⟩) ⟨a, by omega⟩).comp
        ((shiftBy (s a)).comp (shiftSlice π f s (a + 1) d (by omega)))

/-- Weighted slice `T_a ∘ shiftOp (ν a) ∘ T_{a+1} ∘ ... ∘ shiftOp (ν (a + d - 1)) ∘ T_{a + d}`. -/
def weightedSlice (π : G → Equiv.Perm X) (f : Fin r → X → ℝ) (ν : ℕ → (Fin r → G) → ℝ) :
    (a d : ℕ) → (a + d < r) →
      ((X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ))
  | a, 0, h => stepOp π (f ⟨a, h⟩) ⟨a, h⟩
  | a, d + 1, h =>
      (stepOp π (f ⟨a, by omega⟩) ⟨a, by omega⟩).comp
        ((shiftOp (ν a)).comp (weightedSlice π f ν (a + 1) d (by omega)))

omit [Fintype X] in
/-- With zero shifts and a `projH`-projected input, `shiftSlice a d 0 (projH g) (x, h)` depends on
`h` only through coordinates `j ∈ [a, a + d]`. -/
private lemma shiftSlice_zero_congr (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (g : X × (Fin r → G) → ℝ) :
    ∀ (d a : ℕ) (had : a + d < r) (x : X) (h₁ h₂ : Fin r → G),
      (∀ j : Fin r, a ≤ j.val → j.val ≤ a + d → h₁ j = h₂ j) →
      shiftSlice π f (fun _ => 0) a d had (projH g) (x, h₁) =
        shiftSlice π f (fun _ => 0) a d had (projH g) (x, h₂)
  | 0, a, had, x, h₁, h₂, heq => by
    simp only [shiftSlice, stepOp, LinearMap.coe_mk, AddHom.coe_mk, projH_apply]
    rw [heq ⟨a, had⟩ le_rfl (by dsimp; omega)]
  | d + 1, a, had, x, h₁, h₂, heq => by
    simp only [shiftSlice, LinearMap.comp_apply, stepOp, shiftBy,
      LinearMap.coe_mk, AddHom.coe_mk, add_zero]
    rw [heq ⟨a, by omega⟩ le_rfl (by dsimp; omega)]
    congr 1
    exact shiftSlice_zero_congr π f g d (a + 1) (by omega) (π (h₂ ⟨a, by omega⟩) x) h₁ h₂
      (fun j hj1 hj2 => heq j (by omega) (by omega))

omit [Fintype X] in
/-- For any fixed shifts `s`, `shiftSlice a d s (projH g) (x, h)` equals
`shiftSlice a d 0 (projH g) (x, h + t)` for a single translation `t` independent of `h` and `x`. -/
private lemma shiftSlice_eq_translate (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (s : ℕ → (Fin r → G)) (g : X × (Fin r → G) → ℝ) :
    ∀ (d a : ℕ) (had : a + d < r),
      ∃ t : Fin r → G, ∀ (x : X) (h : Fin r → G),
        shiftSlice π f s a d had (projH g) (x, h) =
          shiftSlice π f (fun _ => 0) a d had (projH g) (x, h + t)
  | 0, a, had => by
    refine ⟨0, fun x h => ?_⟩
    simp [shiftSlice]
  | d + 1, a, had => by
    obtain ⟨t', ht'⟩ := shiftSlice_eq_translate π f s g d (a + 1) (by omega)
    let t : Fin r → G := fun j => if j.val = a then 0 else s a j + t' j
    refine ⟨t, fun x h => ?_⟩
    simp only [shiftSlice, LinearMap.comp_apply, stepOp, shiftBy,
      LinearMap.coe_mk, AddHom.coe_mk, add_zero]
    rw [ht']
    have hcoord : h ⟨a, by omega⟩ = (h + t) ⟨a, by omega⟩ := by
      simp [t]
    rw [hcoord]
    congr 1
    apply shiftSlice_zero_congr π f g d (a + 1) (by omega)
    intro j hj1 hj2
    have hne : j.val ≠ a := by omega
    simp [t, hne, add_assoc]

omit [Fintype X] in
/-- **Shift-invariance lemma**: between two `projH` projections in a single block,
fixing arbitrary intervening shifts `s` gives the same operator as zero shifts. -/
theorem projH_shiftSlice_projH (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (s : ℕ → (Fin r → G)) (a d : ℕ) (had : a + d < r) :
    projH.comp ((shiftSlice π f s a d had).comp projH) =
      projH.comp ((shiftSlice π f (fun _ => 0) a d had).comp projH) := by
  ext g ⟨x, h⟩
  obtain ⟨t, ht⟩ := shiftSlice_eq_translate π f s g d a had
  simp only [LinearMap.comp_apply, projH_apply]
  congr 1
  calc
    ∑ h' : Fin r → G, shiftSlice π f s a d had (projH g) (x, h')
        = ∑ h' : Fin r → G, shiftSlice π f (fun _ => 0) a d had (projH g) (x, h' + t) :=
          sum_congr rfl fun h' _ => ht x h'
    _ = ∑ h' : Fin r → G, shiftSlice π f (fun _ => 0) a d had (projH g) (x, h') :=
          Equiv.sum_comp (Equiv.addRight t) fun h' =>
            shiftSlice π f (fun _ => 0) a d had (projH g) (x, h')

omit [Fintype X] in
/-- **Key Cancellation Lemma**: between two `projH` projections in a single block,
a weighted slice factors out the product of total masses `∏_{j=a}^{a+d-1} ∑ s, ν j s`. -/
theorem projH_weightedSlice_projH (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (ν : ℕ → (Fin r → G) → ℝ) :
    ∀ (d a : ℕ) (had : a + d < r),
      projH.comp ((weightedSlice π f ν a d had).comp projH) =
        (∏ j ∈ Ico a (a + d), ∑ s : Fin r → G, ν j s) •
          (projH.comp ((shiftSlice π f (fun _ => 0) a d had).comp projH))
  | 0, a, had => by
    simp [weightedSlice, shiftSlice]
  | d + 1, a, had => by
    have hexp :
        ∀ (k b : ℕ) (hbk : b + k < r),
          weightedSlice π f ν b k hbk =
            ∑ seq : Fin k → (Fin r → G),
              (∏ i : Fin k, ν (b + i.val) (seq i)) •
                shiftSlice π f (fun j => if h : b ≤ j ∧ j < b + k then seq ⟨j - b, by omega⟩ else 0)
                  b k hbk := by
      intro k
      induction k with
      | zero =>
        intro b hbk
        have huniv : (univ : Finset (Fin 0 → (Fin r → G))) = {default} := by
          ext seq; simp [Subsingleton.elim seq default]
        have hsum :
            (∑ seq : Fin 0 → (Fin r → G),
              (∏ i : Fin 0, ν (b + i.val) (seq i)) •
                shiftSlice π f (fun j => if h : b ≤ j ∧ j < b + 0 then seq ⟨j - b, by omega⟩ else 0)
                  b 0 hbk) =
            (∏ i : Fin 0, ν (b + i.val) ((default : Fin 0 → Fin r → G) i)) •
              shiftSlice π f (fun j => if h : b ≤ j ∧ j < b + 0 then (default : Fin 0 → Fin r → G) ⟨j - b, by omega⟩ else 0)
                b 0 hbk := by
          rw [huniv]
          exact Finset.sum_singleton _ default
        rw [hsum]
        simp [weightedSlice, shiftSlice]
      | succ k ih =>
        intro b hbk
        simp only [weightedSlice, shiftOp]
        rw [linearMap_sum_comp, linearMap_comp_sum]
        simp only [LinearMap.smul_comp, LinearMap.comp_smul]
        rw [ih (b + 1) (by omega)]
        simp only [linearMap_comp_sum, LinearMap.comp_smul, smul_sum, smul_smul]
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin r → G)) _ _ ?_
        rintro ⟨s₀, seq⟩
        simp only [Fin.consEquiv_apply]
        have hprod : ∏ i : Fin (k + 1), ν (b + i.val) ((Fin.cons s₀ seq : Fin (k + 1) → Fin r → G) i) =
            ν b s₀ * ∏ i : Fin k, ν (b + 1 + i.val) (seq i) := by
          rw [Fin.univ_succ, prod_cons, prod_map]
          simp only [Fin.val_zero, add_zero, Fin.cons_zero]
          congr 1
          refine prod_congr rfl fun i _ => ?_
          change ν (b + i.succ.val) ((Fin.cons s₀ seq : Fin (k + 1) → Fin r → G) i.succ) =
            ν (b + 1 + i.val) (seq i)
          rw [Fin.cons_succ]
          congr 1
          simp only [Fin.val_succ]
          omega
        rw [hprod]
        congr 1
        simp only [shiftSlice]
        have hs0 : (if h : b ≤ b ∧ b < b + (k + 1) then
            (Fin.cons s₀ seq : Fin (k + 1) → Fin r → G) ⟨b - b, by omega⟩ else 0) = s₀ := by
          have : b ≤ b ∧ b < b + (k + 1) := ⟨le_rfl, by omega⟩
          simp [this]
        rw [hs0]
        congr 2
        have hslice_eq :
            ∀ (m c : ℕ) (hcm : c + m < r) (s₁ s₂ : ℕ → Fin r → G),
              (∀ j, c ≤ j → j < c + m → s₁ j = s₂ j) →
              shiftSlice π f s₁ c m hcm = shiftSlice π f s₂ c m hcm := by
          intro m
          induction m with
          | zero => intro c hcm s₁ s₂ _; rfl
          | succ m ihm =>
            intro c hcm s₁ s₂ hs
            simp only [shiftSlice]
            rw [hs c le_rfl (by omega), ihm (c + 1) (by omega) s₁ s₂ (fun j h1 h2 => hs j (by omega) (by omega))]
        refine hslice_eq k (b + 1) (by omega) _ _ fun j hj1 hj2 => ?_
        have h1 : b + 1 ≤ j ∧ j < b + 1 + k := ⟨hj1, by omega⟩
        have h2 : b ≤ j ∧ j < b + (k + 1) := ⟨by omega, by omega⟩
        have hidx : (⟨j - b, by omega⟩ : Fin (k + 1)) = (⟨j - (b + 1), by omega⟩ : Fin k).succ := by
          ext; simp only [Fin.val_succ]; omega
        rw [dite_eq_left h1, dite_eq_left h2, hidx, Fin.cons_succ]
    rw [hexp (d + 1) a had]
    simp only [linearMap_sum_comp, linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul]
    have hinv : ∀ seq : Fin (d + 1) → (Fin r → G),
        projH.comp ((shiftSlice π f
          (fun j => if h : a ≤ j ∧ j < a + (d + 1) then seq ⟨j - a, by omega⟩ else 0)
          a (d + 1) had).comp projH) =
        projH.comp ((shiftSlice π f (fun _ => 0) a (d + 1) had).comp projH) :=
      fun seq => projH_shiftSlice_projH π f _ a (d + 1) had
    simp_rw [hinv]
    rw [linearMap_sum_smul]
    congr 1
    rw [← Fintype.prod_sum]
    have hprod_eq : ∏ i : Fin (d + 1), ∑ s : Fin r → G, ν (a + i.val) s =
        ∏ j ∈ Ico a (a + (d + 1)), ∑ s : Fin r → G, ν j s := by
      rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left,
        Fin.prod_univ_eq_prod_range (fun i => ∑ s : Fin r → G, ν (a + i) s) (d + 1)]
    exact hprod_eq

omit [Fintype X] in
/-- Corollary: if ANY intervening shift measure `ν j` (`a ≤ j < a + d`) has zero total mass,
then `P ∘ weightedSlice a d ν ∘ P = 0`. -/
theorem projH_weightedSlice_projH_eq_zero (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (ν : ℕ → (Fin r → G) → ℝ) (a d : ℕ) (had : a + d < r)
    {j₀ : ℕ} (hj₀ : a ≤ j₀ ∧ j₀ < a + d) (hzero : ∑ s : Fin r → G, ν j₀ s = 0) :
    projH.comp ((weightedSlice π f ν a d had).comp projH) = 0 := by
  rw [projH_weightedSlice_projH]
  have hprod : ∏ j ∈ Ico a (a + d), ∑ s : Fin r → G, ν j s = 0 :=
    prod_eq_zero (mem_Ico.mpr hj₀) hzero
  rw [hprod, zero_smul]

/-! ### Section 6: Single-block operator norm bound -/

/-- Single-block walk operator `T_0 ∘ B ∘ T_1 ∘ ... ∘ B ∘ T_{r-1}` (and `id` for `r = 0`). -/
def blockOp (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (f : Fin r → X → ℝ) :
    (X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ) :=
  match r with
  | 0 => LinearMap.id
  | r' + 1 => weightedSlice π f (fun _ => μ) 0 r' (by omega)

/-- The zero-mass shift measure `ν_F s = μ s - |H|⁻¹` corresponding to `F = B - P`. -/
def diffMeasure (μ : (Fin r → G) → ℝ) : (Fin r → G) → ℝ :=
  fun s => μ s - (Fintype.card (Fin r → G) : ℝ)⁻¹

omit [Fintype X] in
lemma shiftOp_diffMeasure (μ : (Fin r → G) → ℝ) :
    shiftOp (X := X) (diffMeasure μ) = shiftOp μ - projH := by
  ext g ⟨x, h⟩
  simp [shiftOp_apply, projH, diffMeasure, sub_mul, sum_sub_distrib]

lemma sum_diffMeasure {μ : (Fin r → G) → ℝ} (hsum : ∑ s : Fin r → G, μ s = 1) :
    ∑ s : Fin r → G, diffMeasure μ s = 0 := by
  simp [diffMeasure, sum_sub_distrib, hsum]

/-- Helper: a slice with `P` (if `c j = true`) or `F` (if `c j = false`) at each slot `j`. -/
private def pfMeasure (μ : (Fin r → G) → ℝ) (c : ℕ → Bool) (j : ℕ) : (Fin r → G) → ℝ :=
  if c j then fun _ => (Fintype.card (Fin r → G) : ℝ)⁻¹ else diffMeasure μ

omit [Fintype X] in
private lemma shiftOp_pfMeasure (μ : (Fin r → G) → ℝ) (c : ℕ → Bool) (j : ℕ) :
    shiftOp (X := X) (pfMeasure μ c j) = if c j then projH else shiftOp μ - projH := by
  unfold pfMeasure
  split_ifs
  · rfl
  · exact shiftOp_diffMeasure μ

omit [Fintype X] in
private lemma weightedSlice_congr_d (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (ν : ℕ → (Fin r → G) → ℝ) (a : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : a + d₁ < r) :
    weightedSlice π f ν a d₁ h₁ = weightedSlice π f ν a d₂ (hd ▸ h₁) := by
  subst hd; rfl

omit [Fintype X] in
private lemma weightedSlice_congr_a (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (ν : ℕ → (Fin r → G) → ℝ) {a₁ a₂ : ℕ} (ha : a₁ = a₂) (d : ℕ) (h₁ : a₁ + d < r) :
    weightedSlice π f ν a₁ d h₁ = weightedSlice π f ν a₂ d (ha ▸ h₁) := by
  subst ha; rfl

omit [Fintype X] in
/-- Splitting a `weightedSlice` at an intermediate position `k` (`0 ≤ k < d`). -/
private lemma weightedSlice_split (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (ν : ℕ → (Fin r → G) → ℝ) :
    ∀ (k d₂ a : ℕ) (h : a + (k + 1 + d₂) < r),
      weightedSlice π f ν a (k + 1 + d₂) h =
        (weightedSlice π f ν a k (by omega)).comp
          ((shiftOp (ν (a + k))).comp (weightedSlice π f ν (a + k + 1) d₂ (by omega)))
  | 0, d₂, a, h => by
    have h1 := weightedSlice_congr_d π f ν a (d₁ := 0 + 1 + d₂) (d₂ := d₂ + 1) (by omega) h
    rw [h1]
    simp only [weightedSlice, add_zero]
  | k + 1, d₂, a, h => by
    have h1 := weightedSlice_congr_d π f ν a (d₁ := k + 1 + 1 + d₂) (d₂ := (k + 1 + d₂) + 1) (by omega) h
    rw [h1]
    simp only [weightedSlice]
    rw [weightedSlice_split π f ν k d₂ (a + 1) (by omega)]
    simp only [LinearMap.comp_assoc]
    congr 2
    have ha : a + 1 + k = a + (k + 1) := by omega
    rw [weightedSlice_congr_a π f ν (a₁ := a + 1 + k + 1) (a₂ := a + (k + 1) + 1) (by omega) d₂]
    congr 1
    exact congrArg (fun j => (shiftOp (X := X) (ν j)).comp _) ha

omit [Fintype X] in
/-- When all slots in a slice are `projH`, `projH ∘ weightedSlice ∘ projH` equals
`(liftLeft (outerChain (d + 1) f_slice (avgPermOp π))) ∘ projH`. -/
private lemma projH_allProj_slice_projH (π : G → Equiv.Perm X) (f : Fin r → X → ℝ) :
    ∀ (d a : ℕ) (had : a + d < r),
      projH.comp ((weightedSlice π f (fun _ _ => (Fintype.card (Fin r → G) : ℝ)⁻¹) a d had).comp projH) =
        (liftLeft (outerChain (d + 1) (fun i => f ⟨a + i.val, by omega⟩) (avgPermOp π))).comp projH
  | 0, a, had => by
    simp only [weightedSlice, outerChain, LinearMap.comp_id]
    exact projH_stepOp_projH π (f ⟨a, had⟩) ⟨a, had⟩
  | d + 1, a, had => by
    simp only [weightedSlice]
    have hproj : shiftOp (X := X) (fun _ : Fin r → G => (Fintype.card (Fin r → G) : ℝ)⁻¹) = projH := rfl
    rw [hproj]
    have hsplit :
        projH.comp (((stepOp π (f ⟨a, by omega⟩) ⟨a, by omega⟩).comp
          (projH.comp (weightedSlice π f (fun _ _ => (Fintype.card (Fin r → G) : ℝ)⁻¹) (a + 1) d (by omega)))).comp projH) =
        (projH.comp ((stepOp π (f ⟨a, by omega⟩) ⟨a, by omega⟩).comp projH)).comp
          (projH.comp ((weightedSlice π f (fun _ _ => (Fintype.card (Fin r → G) : ℝ)⁻¹) (a + 1) d (by omega)).comp projH)) := by
      simp only [LinearMap.comp_assoc]
      congr 2
      symm
      calc
        projH.comp (projH.comp ((weightedSlice π f (fun _ _ => (Fintype.card (Fin r → G) : ℝ)⁻¹) (a + 1) d (by omega)).comp projH))
            = (projH.comp projH).comp ((weightedSlice π f (fun _ _ => (Fintype.card (Fin r → G) : ℝ)⁻¹) (a + 1) d (by omega)).comp projH) :=
              (LinearMap.comp_assoc _ _ _).symm
        _ = projH.comp ((weightedSlice π f (fun _ _ => (Fintype.card (Fin r → G) : ℝ)⁻¹) (a + 1) d (by omega)).comp projH) := by
              rw [projH_comp_projH]
    rw [hsplit, projH_stepOp_projH, projH_allProj_slice_projH π f d (a + 1) (by omega)]
    let M₁ := (mulOp (f ⟨a, by omega⟩)).comp (avgPermOp π)
    let M₂ := outerChain (d + 1) (fun i => f ⟨a + 1 + i.val, by omega⟩) (avgPermOp π)
    have hcomp :
        ((liftLeft (H := Fin r → G) M₁).comp projH).comp ((liftLeft M₂).comp projH) =
          (liftLeft (M₁.comp M₂)).comp projH := by
      calc
        ((liftLeft (H := Fin r → G) M₁).comp projH).comp ((liftLeft M₂).comp projH)
            = (liftLeft M₁).comp ((projH.comp (liftLeft M₂)).comp projH) := by
              simp only [LinearMap.comp_assoc]
        _ = (liftLeft M₁).comp (((liftLeft M₂).comp projH).comp projH) := by
              rw [projH_comm_liftLeft]
        _ = ((liftLeft M₁).comp (liftLeft M₂)).comp (projH.comp projH) := by
              simp only [LinearMap.comp_assoc]
        _ = (liftLeft (M₁.comp M₂)).comp projH := by
              rw [← liftLeft_comp, projH_comp_projH]
    rw [hcomp]
    congr 1
    dsimp only [M₁, M₂]
    conv_rhs => rw [outerChain]
    rw [LinearMap.comp_assoc]
    have hfn : (fun i : Fin (d + 1) => f ⟨a + 1 + i.val, by omega⟩) =
        (fun i : Fin (d + 1) => f ⟨a + i.succ.val, by omega⟩) := by
      funext i
      congr 1
      ext; dsimp; omega
    rw [hfn]
    rfl

/-- Operator norm bound for a slice with all `F` shifts (norm `≤ δ^d`). -/
private lemma opNormLe_allF_slice (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (hf : ∀ i x, |f i x| ≤ 1)
    {μ : (Fin r → G) → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hF : OpNormLe (shiftOp (X := X) μ - projH) δ) :
    ∀ (d a : ℕ) (had : a + d < r),
      OpNormLe (weightedSlice π f (fun _ => diffMeasure μ) a d had) (δ ^ d)
  | 0, a, had => by
    simpa [weightedSlice] using opNormLe_stepOp π (hf ⟨a, had⟩) ⟨a, had⟩
  | d + 1, a, had => by
    simp only [weightedSlice, shiftOp_diffMeasure]
    have h := (opNormLe_stepOp π (hf ⟨a, by omega⟩) ⟨a, by omega⟩).comp
      (hF.comp (opNormLe_allF_slice π f hf hδ0 hF d (a + 1) (by omega)))
    convert h using 1
    rw [one_mul, pow_succ']

omit [Fintype X] in
/-- `weightedSlice` depends on `ν` only at indices `j ∈ [a, a + d)`. -/
private lemma weightedSlice_congr (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (ν₁ ν₂ : ℕ → (Fin r → G) → ℝ) :
    ∀ (d a : ℕ) (had : a + d < r),
      (∀ j, a ≤ j → j < a + d → ν₁ j = ν₂ j) →
      weightedSlice π f ν₁ a d had = weightedSlice π f ν₂ a d had
  | 0, _, _, _ => rfl
  | d + 1, a, had, h => by
    simp only [weightedSlice]
    rw [h a le_rfl (by omega),
      weightedSlice_congr π f ν₁ ν₂ d (a + 1) (by omega) (fun j h1 h2 => h j (by omega) (by omega))]

omit [Fintype X] in
/-- Expansion of `weightedSlice π f (fun _ => μ) a d had` into `2^d` terms `P` vs `F`. -/
private lemma weightedSlice_expand_PF (π : G → Equiv.Perm X) (f : Fin r → X → ℝ)
    (μ : (Fin r → G) → ℝ) :
    ∀ (d a : ℕ) (had : a + d < r),
      weightedSlice π f (fun _ => μ) a d had =
        ∑ c : Fin d → Bool,
          weightedSlice π f
            (fun j => pfMeasure μ (fun k => if h : a ≤ k ∧ k < a + d then c ⟨k - a, by omega⟩ else false) j)
            a d had
  | 0, a, had => by
    rw [Fintype.sum_unique]
    rfl
  | d + 1, a, had => by
    have hB : shiftOp (X := X) μ = projH + (shiftOp μ - projH) := by abel
    have hsplit :
        ∑ c : Fin (d + 1) → Bool,
            weightedSlice π f
              (fun j => pfMeasure μ (fun k => if h : a ≤ k ∧ k < a + (d + 1) then c ⟨k - a, by omega⟩ else false) j)
              a (d + 1) had =
          ∑ b : Bool, ∑ c' : Fin d → Bool,
            weightedSlice π f
              (fun j => pfMeasure μ (fun k => if h : a ≤ k ∧ k < a + (d + 1) then (Fin.cons b c' : Fin (d + 1) → Bool) ⟨k - a, by omega⟩ else false) j)
              a (d + 1) had := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).symm _ _ ?_
      intro c
      simp
    rw [hsplit, Fintype.sum_bool]
    have hterm : ∀ (b : Bool) (c' : Fin d → Bool),
        weightedSlice π f
          (fun j => pfMeasure μ (fun k => if h : a ≤ k ∧ k < a + (d + 1) then (Fin.cons b c' : Fin (d + 1) → Bool) ⟨k - a, by omega⟩ else false) j)
          a (d + 1) had =
        (stepOp π (f ⟨a, by omega⟩) ⟨a, by omega⟩).comp
          ((if b then projH else shiftOp μ - projH).comp
            (weightedSlice π f
              (fun j => pfMeasure μ (fun k => if h : a + 1 ≤ k ∧ k < a + 1 + d then c' ⟨k - (a + 1), by omega⟩ else false) j)
              (a + 1) d (by omega))) := by
      intro b c'
      simp only [weightedSlice, shiftOp_pfMeasure]
      have ha : a ≤ a ∧ a < a + (d + 1) := ⟨le_rfl, by omega⟩
      rw [dite_eq_left ha]
      simp only [Nat.sub_self]
      congr 2
      refine weightedSlice_congr π f _ _ d (a + 1) (by omega) fun j hj1 hj2 => ?_
      have h1 : a ≤ j ∧ j < a + (d + 1) := ⟨by omega, by omega⟩
      have h2 : a + 1 ≤ j ∧ j < a + 1 + d := ⟨hj1, by omega⟩
      have hidx : (⟨j - a, by omega⟩ : Fin (d + 1)) = (⟨j - (a + 1), by omega⟩ : Fin d).succ := by
        ext; simp only [Fin.val_succ]; omega
      unfold pfMeasure
      dsimp only
      have hcond :
          (if h : a ≤ j ∧ j < a + (d + 1) then (Fin.cons b c' : Fin (d + 1) → Bool) ⟨j - a, by omega⟩ else false) =
          (if h : a + 1 ≤ j ∧ j < a + 1 + d then c' ⟨j - (a + 1), by omega⟩ else false) := by
        rw [dite_eq_left h1, dite_eq_left h2, hidx, Fin.cons_succ]
      simp only [hcond]
    simp_rw [hterm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [weightedSlice, weightedSlice_expand_PF π f μ d (a + 1) (by omega)]
    have hB' :
        (stepOp π (f ⟨a, by omega⟩) ⟨a, by omega⟩).comp
          ((shiftOp (X := X) μ).comp
            (∑ c : Fin d → Bool, weightedSlice π f
              (fun j => pfMeasure μ (fun k => if h : a + 1 ≤ k ∧ k < a + 1 + d then c ⟨k - (a + 1), by omega⟩ else false) j)
              (a + 1) d (by omega))) =
        (stepOp π (f ⟨a, by omega⟩) ⟨a, by omega⟩).comp
          ((projH + (shiftOp (X := X) μ - projH)).comp
            (∑ c : Fin d → Bool, weightedSlice π f
              (fun j => pfMeasure μ (fun k => if h : a + 1 ≤ k ∧ k < a + 1 + d then c ⟨k - (a + 1), by omega⟩ else false) j)
              (a + 1) d (by omega))) := by
      rw [← hB]
    rw [hB']
    simp only [linearMap_comp_sum, LinearMap.add_comp, LinearMap.comp_add]

/-- **Single-block operator norm bound**:
If `0 ≤ δ ≤ 1`, `‖A - J‖ ≤ δ^2`, `‖B - P‖ ≤ δ`, `|f_i x| ≤ 1`, and at most `v'` of the `r`
functions `f_i` fail `|mean (f_i)| ≤ 2 * δ`, then
`‖T_0 B T_1 ... B T_{r-1}‖ ≤ 8^r * δ^(r - 3 - v')`. -/
theorem singleBlock_opNorm_le [Nonempty X]
    (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (hμ_sum : ∑ s, μ s = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : OpNormLe (avgPermOp π - unifOp) (δ ^ 2))
    (hB : OpNormLe (shiftOp (X := X) μ - projH) δ)
    {v' : ℕ} (f : Fin r → X → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    (hbad : (univ.filter fun i : Fin r => 2 * δ < |mean (f i)|).card ≤ v') :
    OpNormLe (blockOp π μ f) ((8 : ℝ) ^ r * δ ^ (r - 3 - v')) := by
  cases r with
  | zero =>
    simp only [blockOp, pow_zero, Nat.zero_sub, mul_one]
    exact OpNormLe.id
  | succ r' =>
    simp only [blockOp]
    rw [weightedSlice_expand_PF π f μ r' 0 (by omega)]
    -- Bound each of the `2^r'` terms by `4^(r' + 1) * δ^(r' + 1 - 3 - v')`
    have hterm : ∀ c : Fin r' → Bool,
        OpNormLe
          (weightedSlice π f
            (fun j => pfMeasure μ (fun k => if h : 0 ≤ k ∧ k < 0 + r' then c ⟨k - 0, by omega⟩ else false) j)
            0 r' (by omega))
          ((4 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v')) := by
      intro c
      let cNat : ℕ → Bool := fun k => if h : 0 ≤ k ∧ k < 0 + r' then c ⟨k - 0, by omega⟩ else false
      let ν : ℕ → (Fin (r' + 1) → G) → ℝ := fun j => pfMeasure μ cNat j
      change OpNormLe (weightedSlice π f ν 0 r' (by omega)) _
      by_cases hex : ∃ i : Fin r', c i = true
      · -- At least one `P`: let `j₁` be the first `P` and `j₂` the last `P`.
        let S : Finset (Fin r') := univ.filter fun i => c i = true
        have hSne : S.Nonempty := by
          obtain ⟨i, hi⟩ := hex
          exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
        let j₁ : Fin r' := S.min' hSne
        let j₂ : Fin r' := S.max' hSne
        have hj₁_mem : c j₁ = true := (mem_filter.mp (min'_mem S hSne)).2
        have hj₂_mem : c j₂ = true := (mem_filter.mp (max'_mem S hSne)).2
        have hj₁₂ : j₁.val ≤ j₂.val := min'_le S j₂ (max'_mem S hSne)
        have hj₁_lt : j₁.val < r' := j₁.isLt
        have hj₂_lt : j₂.val < r' := j₂.isLt
        have hleft_false : ∀ k : ℕ, k < j₁.val → cNat k = false := by
          intro k hk
          have hk' : k < r' := lt_trans hk j₁.isLt
          have hnot : c ⟨k, hk'⟩ ≠ true := by
            intro ht
            have hle : j₁ ≤ ⟨k, hk'⟩ := min'_le S ⟨k, hk'⟩ (mem_filter.mpr ⟨mem_univ _, ht⟩)
            exact absurd hle (not_le.mpr hk)
          have h0k : 0 ≤ k ∧ k < 0 + r' := ⟨Nat.zero_le _, by omega⟩
          simp only [cNat, h0k, Nat.sub_zero]
          exact Bool.eq_false_iff.mpr hnot
        have hright_false : ∀ k : ℕ, j₂.val < k → k < r' → cNat k = false := by
          intro k hk1 hk2
          have hnot : c ⟨k, hk2⟩ ≠ true := by
            intro ht
            have hle : ⟨k, hk2⟩ ≤ j₂ := le_max' S ⟨k, hk2⟩ (mem_filter.mpr ⟨mem_univ _, ht⟩)
            exact absurd hle (not_le.mpr hk1)
          have h0k : 0 ≤ k ∧ k < 0 + r' := ⟨Nat.zero_le _, by omega⟩
          simp only [cNat, h0k, Nat.sub_zero]
          exact Bool.eq_false_iff.mpr hnot
        have hcNat_j₁ : cNat j₁.val = true := by
          simp [cNat, hj₁_lt, hj₁_mem]
        have hcNat_j₂ : cNat j₂.val = true := by
          simp [cNat, hj₂_lt, hj₂_mem]
        -- Case split: is `j₁ = j₂` (only 1 projection `P`) or `j₁ < j₂`?
        by_cases heq12 : j₁.val = j₂.val
        · -- Single projection `P` at `j₁`: split `weightedSlice` at `j₁`.
          have hsplit := weightedSlice_split π f ν j₁.val (r' - 1 - j₁.val) 0 (by omega)
          have hrew : weightedSlice π f ν 0 r' (by omega) =
              (weightedSlice π f ν 0 j₁.val (by omega)).comp
                ((shiftOp (ν j₁.val)).comp (weightedSlice π f ν (j₁.val + 1) (r' - 1 - j₁.val) (by omega))) := by
            rw [weightedSlice_congr_d π f ν 0 (d₁ := r') (d₂ := j₁.val + 1 + (r' - 1 - j₁.val)) (by omega)]
            simpa only [zero_add] using hsplit
          rw [hrew]
          have hL : weightedSlice π f ν 0 j₁.val (by omega) =
              weightedSlice π f (fun _ => diffMeasure μ) 0 j₁.val (by omega) :=
            weightedSlice_congr π f _ _ j₁.val 0 (by omega) fun j _ hj2 => by
              simp [ν, pfMeasure, hleft_false j (by omega)]
          have hR : weightedSlice π f ν (j₁.val + 1) (r' - 1 - j₁.val) (by omega) =
              weightedSlice π f (fun _ => diffMeasure μ) (j₁.val + 1) (r' - 1 - j₁.val) (by omega) :=
            weightedSlice_congr π f _ _ (r' - 1 - j₁.val) (j₁.val + 1) (by omega) fun j hj1 hj2 => by
              simp [ν, pfMeasure, hright_false j (by omega) (by omega)]
          have hM : shiftOp (X := X) (ν j₁.val) = projH := by
            simp [ν, shiftOp_pfMeasure, hcNat_j₁]
          rw [hL, hR, hM]
          have hnorm :=
            (opNormLe_allF_slice π f hf hδ0 hB j₁.val 0 (by omega)).comp
              (opNormLe_projH.comp
                (opNormLe_allF_slice π f hf hδ0 hB (r' - 1 - j₁.val) (j₁.val + 1) (by omega)))
          refine hnorm.mono ?_
          rw [one_mul, ← pow_add]
          have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (r' + 1) := one_le_pow₀ (by norm_num)
          have hd : δ ^ (j₁.val + (r' - 1 - j₁.val)) ≤ δ ^ (r' + 1 - 3 - v') :=
            pow_le_pow_of_le_one hδ0 hδ1 (by omega)
          calc
            δ ^ (j₁.val + (r' - 1 - j₁.val)) = 1 * δ ^ (j₁.val + (r' - 1 - j₁.val)) := (one_mul _).symm
            _ ≤ (4 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v') :=
                  mul_le_mul h1 hd (pow_nonneg hδ0 _) (by positivity)
        · -- `j₁ < j₂`: split at `j₁` and at `j₂`!
          have hlt12 : j₁.val < j₂.val := lt_of_le_of_ne hj₁₂ heq12
          let dMid := j₂.val - j₁.val - 1
          let dRight := r' - 1 - j₂.val
          have hsplit1 : weightedSlice π f ν 0 r' (by omega) =
              (weightedSlice π f ν 0 j₁.val (by omega)).comp
                ((shiftOp (ν j₁.val)).comp (weightedSlice π f ν (j₁.val + 1) (r' - 1 - j₁.val) (by omega))) := by
            rw [weightedSlice_congr_d π f ν 0 (d₁ := r') (d₂ := j₁.val + 1 + (r' - 1 - j₁.val)) (by omega)]
            simpa only [zero_add] using weightedSlice_split π f ν j₁.val (r' - 1 - j₁.val) 0 (by omega)
          have hsplit2 : weightedSlice π f ν (j₁.val + 1) (r' - 1 - j₁.val) (by omega) =
              (weightedSlice π f ν (j₁.val + 1) dMid (by omega)).comp
                ((shiftOp (ν j₂.val)).comp (weightedSlice π f ν (j₂.val + 1) dRight (by omega))) := by
            rw [weightedSlice_congr_d π f ν (j₁.val + 1) (d₁ := r' - 1 - j₁.val) (d₂ := dMid + 1 + dRight) (by omega)]
            have hs := weightedSlice_split π f ν dMid dRight (j₁.val + 1) (by omega)
            have hj2_eq : j₁.val + 1 + dMid = j₂.val := by omega
            have hj2_eq1 : j₁.val + 1 + dMid + 1 = j₂.val + 1 := by omega
            rw [hs]
            congr 1
            rw [weightedSlice_congr_a π f ν (a₁ := j₁.val + 1 + dMid + 1) (a₂ := j₂.val + 1) (by omega) dRight]
            exact congrArg (fun j => (shiftOp (X := X) (ν j)).comp _) hj2_eq
          rw [hsplit1, hsplit2]
          have hP1 : shiftOp (X := X) (ν j₁.val) = projH := by
            simp [ν, shiftOp_pfMeasure, hcNat_j₁]
          have hP2 : shiftOp (X := X) (ν j₂.val) = projH := by
            simp [ν, shiftOp_pfMeasure, hcNat_j₂]
          rw [hP1, hP2]
          -- Regroup around `projH ∘ weightedSlice (j₁ + 1) dMid ∘ projH`
          have hregroup :
              (weightedSlice π f ν 0 j₁.val (by omega)).comp
                (projH.comp ((weightedSlice π f ν (j₁.val + 1) dMid (by omega)).comp
                  (projH.comp (weightedSlice π f ν (j₂.val + 1) dRight (by omega))))) =
              (weightedSlice π f ν 0 j₁.val (by omega)).comp
                ((projH.comp ((weightedSlice π f ν (j₁.val + 1) dMid (by omega)).comp projH)).comp
                  (weightedSlice π f ν (j₂.val + 1) dRight (by omega))) := by
            simp only [LinearMap.comp_assoc]
          rw [hregroup]
          -- Case split: is there an intervening `F` strictly between `j₁` and `j₂`?
          by_cases hgap : ∃ k : ℕ, j₁.val + 1 ≤ k ∧ k < j₁.val + 1 + dMid ∧ cNat k = false
          · -- Cancellation! The middle `projH ∘ weightedSlice ∘ projH` is `0`!
            obtain ⟨k₀, hk1, hk2, hck⟩ := hgap
            have hzero_mass : ∑ s : Fin (r' + 1) → G, ν k₀ s = 0 := by
              simp [ν, pfMeasure, hck, sum_diffMeasure hμ_sum]
            have hmid0 := projH_weightedSlice_projH_eq_zero π f ν (j₁.val + 1) dMid (by omega)
              ⟨hk1, hk2⟩ hzero_mass
            rw [hmid0, LinearMap.zero_comp, LinearMap.comp_zero]
            exact OpNormLe.zero.mono (by positivity)
          · -- No gap: all slots in `[j₁ + 1, j₁ + 1 + dMid)` are `projH`!
            have hallP : ∀ k : ℕ, j₁.val + 1 ≤ k → k < j₁.val + 1 + dMid → cNat k = true := by
              intro k hk1 hk2
              by_contra hne
              exact hgap ⟨k, hk1, hk2, Bool.eq_false_iff.mpr hne⟩
            have hL : weightedSlice π f ν 0 j₁.val (by omega) =
                weightedSlice π f (fun _ => diffMeasure μ) 0 j₁.val (by omega) :=
              weightedSlice_congr π f _ _ j₁.val 0 (by omega) fun j _ hj2 => by
                simp [ν, pfMeasure, hleft_false j (by omega)]
            have hR : weightedSlice π f ν (j₂.val + 1) dRight (by omega) =
                weightedSlice π f (fun _ => diffMeasure μ) (j₂.val + 1) dRight (by omega) :=
              weightedSlice_congr π f _ _ dRight (j₂.val + 1) (by omega) fun j hj1 hj2 => by
                simp [ν, pfMeasure, hright_false j (by omega) (by omega)]
            have hM : weightedSlice π f ν (j₁.val + 1) dMid (by omega) =
                weightedSlice π f (fun _ _ => (Fintype.card (Fin (r' + 1) → G) : ℝ)⁻¹)
                  (j₁.val + 1) dMid (by omega) :=
              weightedSlice_congr π f _ _ dMid (j₁.val + 1) (by omega) fun j hj1 hj2 => by
                simp [ν, pfMeasure, hallP j hj1 hj2]
            rw [hL, hR, hM, projH_allProj_slice_projH]
            -- Bound the interior `outerChain (dMid + 1)`
            let fMid : Fin (dMid + 1) → X → ℝ := fun i => f ⟨j₁.val + 1 + i.val, by omega⟩
            have hbadMid : (univ.filter fun i : Fin (dMid + 1) => 2 * δ < |mean (fMid i)|).card ≤ v' := by
              let emb : Fin (dMid + 1) ↪ Fin (r' + 1) :=
                ⟨fun i => ⟨j₁.val + 1 + i.val, by omega⟩, fun i₁ i₂ h => by
                  ext; have := congrArg Fin.val h; dsimp at this; omega⟩
              calc
                (univ.filter fun i : Fin (dMid + 1) => 2 * δ < |mean (fMid i)|).card
                    = ((univ.filter fun i : Fin (dMid + 1) => 2 * δ < |mean (fMid i)|).map emb).card :=
                      (card_map emb).symm
                _ ≤ (univ.filter fun i : Fin (r' + 1) => 2 * δ < |mean (f i)|).card := by
                      refine card_le_card fun i hi => ?_
                      rcases mem_map.mp hi with ⟨k, hk, rfl⟩
                      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
                _ ≤ v' := hbad
            have hmid_norm :
                OpNormLe ((liftLeft (H := Fin (r' + 1) → G) (outerChain (dMid + 1) fMid (avgPermOp π))).comp projH)
                  ((4 : ℝ) ^ (dMid + 1) * δ ^ (dMid + 1 - 1 - v')) := by
              have h1 := (opNormLe_outerChain hδ0 hδ1 hA fMid (fun i => hf _) hbadMid).liftLeft
                (H := Fin (r' + 1) → G)
              have h2 := h1.comp (opNormLe_projH (X := X) (G := G) (r := r' + 1))
              simpa [mul_one] using h2
            have hfull :=
              (opNormLe_allF_slice π f hf hδ0 hB j₁.val 0 (by omega)).comp
                (hmid_norm.comp
                  (opNormLe_allF_slice π f hf hδ0 hB dRight (j₂.val + 1) (by omega)))
            refine hfull.mono ?_
            have hpow4 : (4 : ℝ) ^ (dMid + 1) ≤ (4 : ℝ) ^ (r' + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hexp : r' + 1 - 3 - v' ≤ j₁.val + (dMid + 1 - 1 - v') + dRight := by omega
            have hpowd : δ ^ (j₁.val + (dMid + 1 - 1 - v') + dRight) ≤ δ ^ (r' + 1 - 3 - v') :=
              pow_le_pow_of_le_one hδ0 hδ1 hexp
            calc
              δ ^ j₁.val * ((4 : ℝ) ^ (dMid + 1) * δ ^ (dMid + 1 - 1 - v') * δ ^ dRight)
                  = (4 : ℝ) ^ (dMid + 1) * δ ^ (j₁.val + (dMid + 1 - 1 - v') + dRight) := by
                    rw [pow_add, pow_add]; ring
              _ ≤ (4 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v') :=
                    mul_le_mul hpow4 hpowd (pow_nonneg hδ0 _) (by positivity)
      · -- No `P` at all (`p = 0`): all `r'` slots are `F`.
        have hallF : ∀ j, 0 ≤ j → j < 0 + r' → ν j = diffMeasure μ := by
          intro j _ hj2
          have hcf : c ⟨j, by omega⟩ = false :=
            Bool.eq_false_iff.mpr fun ht => hex ⟨⟨j, by omega⟩, ht⟩
          simp [ν, pfMeasure, cNat, hcf]
        rw [weightedSlice_congr π f ν (fun _ => diffMeasure μ) r' 0 (by omega) hallF]
        refine (opNormLe_allF_slice π f hf hδ0 hB r' 0 (by omega)).mono ?_
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (r' + 1) := one_le_pow₀ (by norm_num)
        have hd : δ ^ r' ≤ δ ^ (r' + 1 - 3 - v') :=
          pow_le_pow_of_le_one hδ0 hδ1 (by omega)
        calc
          δ ^ r' = 1 * δ ^ r' := (one_mul _).symm
          _ ≤ (4 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v') :=
                mul_le_mul h1 hd (pow_nonneg hδ0 _) (by positivity)
    have hsum := OpNormLe.sum univ _ (fun _ : Fin r' → Bool => (4 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v'))
      (fun c _ => hterm c)
    refine hsum.mono ?_
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ r' ≤ (2 : ℝ) ^ (r' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (2 : ℝ) ^ r' * ((4 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v'))
          ≤ (2 : ℝ) ^ (r' + 1) * ((4 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v')) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (8 : ℝ) ^ (r' + 1) * δ ^ (r' + 1 - 3 - v') := by
            rw [← mul_assoc, ← mul_pow]
            norm_num

/-! ### Section 7: Full walk operator and expectation bound across `w / r` blocks -/

/-- Full walk operator of length `w` cycling through coordinates of `H = Fin r → G` modulo `r`:
`T_0 ∘ B ∘ T_1 ∘ B ∘ ... ∘ B ∘ T_{w-1}` (and `id` for `w = 0`). -/
def walkOp (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (hr : 0 < r) :
    (w : ℕ) → (Fin w → X → ℝ) →
      ((X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ))
  | 0, _ => LinearMap.id
  | 1, f => stepOp π (f 0) ⟨0, hr⟩
  | w + 2, f =>
      (stepOp π (f 0) ⟨0, hr⟩).comp
        ((shiftOp μ).comp (walkOpAux π μ hr (w + 1) 1 (fun i => f i.succ)))
where
  walkOpAux (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (hr : 0 < r) :
      (len start : ℕ) → (Fin len → X → ℝ) →
        ((X × (Fin r → G) → ℝ) →ₗ[ℝ] (X × (Fin r → G) → ℝ))
    | 0, _, _ => LinearMap.id
    | 1, start, f => stepOp π (f 0) ⟨start % r, Nat.mod_lt _ hr⟩
    | len + 2, start, f =>
        (stepOp π (f 0) ⟨start % r, Nat.mod_lt _ hr⟩).comp
          ((shiftOp μ).comp (walkOpAux π μ hr (len + 1) (start + 1) (fun i => f i.succ)))

omit [Fintype X] in
private lemma walkOp_eq_aux (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (hr : 0 < r) :
    ∀ (w : ℕ) (f : Fin w → X → ℝ),
      walkOp π μ hr w f = walkOp.walkOpAux π μ hr w 0 f
  | 0, _ => rfl
  | 1, f => by simp [walkOp, walkOp.walkOpAux]
  | w + 2, f => by simp [walkOp, walkOp.walkOpAux]

omit [Fintype X] in
private lemma walkOpAux_congr (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (hr : 0 < r)
    {len₁ len₂ : ℕ} (hlen : len₁ = len₂) (start : ℕ)
    (f₁ : Fin len₁ → X → ℝ) (f₂ : Fin len₂ → X → ℝ)
    (hf : ∀ (i : ℕ) (h₁ : i < len₁) (h₂ : i < len₂), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩) :
    walkOp.walkOpAux π μ hr len₁ start f₁ = walkOp.walkOpAux π μ hr len₂ start f₂ := by
  subst hlen
  congr 1
  funext i
  exact hf i.val i.isLt i.isLt

omit [Fintype X] in
/-- `walkOpAux` splits across `len₁ + len₂` (for `len₁ ≥ 1, len₂ ≥ 1`) with an intervening `B`. -/
private lemma walkOpAux_add (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (hr : 0 < r) :
    ∀ (len₁ len₂ start : ℕ), 0 < len₁ → 0 < len₂ → ∀ (f : Fin (len₁ + len₂) → X → ℝ),
      walkOp.walkOpAux π μ hr (len₁ + len₂) start f =
        (walkOp.walkOpAux π μ hr len₁ start (fun i => f ⟨i.val, by omega⟩)).comp
          ((shiftOp μ).comp
            (walkOp.walkOpAux π μ hr len₂ (start + len₁) (fun i => f ⟨len₁ + i.val, by omega⟩)))
  | 1, len₂, start, _, h₂, f => by
    cases len₂ with
    | zero => omega
    | succ len₂' =>
      have hrew := walkOpAux_congr π μ hr (len₁ := 1 + (len₂' + 1)) (len₂ := len₂' + 2)
        (by omega) start f (fun i => f ⟨i.val, by omega⟩) (fun _ _ _ => rfl)
      rw [hrew]
      simp only [walkOp.walkOpAux]
      congr 2
      exact walkOpAux_congr π μ hr rfl (start + 1) _ _ fun i h₁ h₂ => by
        congr 1; ext; dsimp; omega
  | len₁ + 2, len₂, start, _, h₂, f => by
    have hrew := walkOpAux_congr π μ hr (len₁ := len₁ + 2 + len₂) (len₂ := (len₁ + len₂) + 2)
      (by omega) start f (fun i => f ⟨i.val, by omega⟩) (fun _ _ _ => rfl)
    rw [hrew]
    simp only [walkOp.walkOpAux]
    have hrew2 := walkOpAux_congr π μ hr (len₁ := len₁ + len₂ + 1) (len₂ := (len₁ + 1) + len₂)
      (by omega) (start + 1) (fun i => f ⟨i.succ.val, by omega⟩) (fun i => f ⟨i.val + 1, by omega⟩)
      (fun _ _ _ => rfl)
    rw [hrew2, walkOpAux_add π μ hr (len₁ + 1) len₂ (start + 1) (by omega) h₂ _]
    simp only [LinearMap.comp_assoc]
    have hs : start + 1 + (len₁ + 1) = start + (len₁ + 2) := by omega
    have htail :
        walkOp.walkOpAux π μ hr len₂ (start + 1 + (len₁ + 1))
          (fun i => f ⟨(len₁ + 1) + i.val + 1, by omega⟩) =
        walkOp.walkOpAux π μ hr len₂ (start + (len₁ + 2))
          (fun i => f ⟨(len₁ + 2) + i.val, by omega⟩) := by
      rw [hs]
      exact walkOpAux_congr π μ hr rfl (start + (len₁ + 2)) _ _ fun i h₁ h₂ => by
        congr 1; ext; dsimp; omega
    rw [htail]
    rfl

omit [Fintype X] in
/-- A single block of length `r` starting at a multiple of `r` equals `blockOp`. -/
private lemma walkOpAux_block (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ) (hr : 0 < r)
    (start : ℕ) (hstart : start % r = 0) (f : Fin r → X → ℝ) :
    walkOp.walkOpAux π μ hr r start f = blockOp π μ f := by
  have hgen :
      ∀ (d a : ℕ) (had : a + d < r) (g : Fin (d + 1) → X → ℝ),
        walkOp.walkOpAux π μ hr (d + 1) (start + a) g =
          weightedSlice π (fun i => if h : a ≤ i.val ∧ i.val ≤ a + d then g ⟨i.val - a, by omega⟩ else 0)
            (fun _ => μ) a d had := by
    intro d
    induction d with
    | zero =>
      intro a had g
      simp only [walkOp.walkOpAux, weightedSlice]
      have hmod : (start + a) % r = a := by
        rw [Nat.add_mod, hstart, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have ha : a ≤ a ∧ a ≤ a + 0 := ⟨le_rfl, by omega⟩
      simp only [ha, Nat.sub_self]
      congr 1
      ext; exact hmod
    | succ d ih =>
      intro a had g
      simp only [walkOp.walkOpAux, weightedSlice]
      have hmod : (start + a) % r = a := by
        rw [Nat.add_mod, hstart, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have ha : a ≤ a ∧ a ≤ a + (d + 1) := ⟨le_rfl, by omega⟩
      simp only [ha, Nat.sub_self]
      have harg : start + a + 1 = start + (a + 1) := by omega
      rw [harg, ih (a + 1) (by omega) (fun i => g i.succ)]
      congr 1
      · congr 1
        ext; exact hmod
      · congr 1
        have hcong :
            ∀ (m b : ℕ) (hbm : b + m < r) (f₁ f₂ : Fin r → X → ℝ),
              (∀ i : Fin r, b ≤ i.val → i.val ≤ b + m → f₁ i = f₂ i) →
              weightedSlice π f₁ (fun _ => μ) b m hbm = weightedSlice π f₂ (fun _ => μ) b m hbm := by
          intro m
          induction m with
          | zero =>
            intro b hbm f₁ f₂ hfeq
            simp only [weightedSlice, hfeq ⟨b, hbm⟩ le_rfl (by dsimp; omega)]
          | succ m ihm =>
            intro b hbm f₁ f₂ hfeq
            simp only [weightedSlice]
            rw [hfeq ⟨b, by omega⟩ le_rfl (by dsimp; omega),
              ihm (b + 1) (by omega) f₁ f₂ (fun i h1 h2 => hfeq i (by omega) (by omega))]
        refine hcong d (a + 1) (by omega) _ _ fun i hi1 hi2 => ?_
        have h1 : a + 1 ≤ i.val ∧ i.val ≤ a + 1 + d := ⟨hi1, hi2⟩
        have h2 : a ≤ i.val ∧ i.val ≤ a + (d + 1) := ⟨by omega, by omega⟩
        rw [dite_eq_left h1, dite_eq_left h2]
        congr 1
        ext; dsimp; omega
  cases r with
  | zero => omega
  | succ r' =>
    have h0 := hgen r' 0 (by omega) f
    rw [add_zero] at h0
    rw [h0]
    simp only [blockOp]
    have hfeq : (fun i : Fin (r' + 1) =>
        if h : 0 ≤ i.val ∧ i.val ≤ 0 + r' then f ⟨i.val - 0, by omega⟩ else 0) = f := by
      funext i
      have hi : 0 ≤ i.val ∧ i.val ≤ 0 + r' := ⟨Nat.zero_le _, by have := i.isLt; omega⟩
      rw [dite_eq_left hi]
      rfl
    rw [hfeq]

/-- Multi-block operator norm bound for `q` blocks of length `r` (`w = q * r`). -/
theorem walkOp_opNorm_le_blocks [Nonempty X]
    (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ)
    (hμ_nn : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s, μ s = 1)
    (hr : 0 < r) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : OpNormLe (avgPermOp π - unifOp) (δ ^ 2))
    (hB : OpNormLe (shiftOp (X := X) μ - projH) δ) :
    ∀ (q : ℕ) (start : ℕ), start % r = 0 →
      ∀ (v : ℕ) (f : Fin (q * r) → X → ℝ),
      (∀ t x, |f t x| ≤ 1) →
      (univ.filter fun t : Fin (q * r) => 2 * δ < |mean (f t)|).card ≤ v →
      OpNormLe (walkOp.walkOpAux π μ hr (q * r) start f)
        ((8 : ℝ) ^ (q * r) * δ ^ (q * r - 3 * q - v))
  | 0, start, _, v, f, _, _ => by
    simp only [zero_mul, Nat.zero_sub, pow_zero, mul_one]
    rw [walkOpAux_congr π μ hr (zero_mul r) start f Fin.elim0 (fun _ h₁ _ => absurd h₁ (by omega))]
    exact OpNormLe.id (Ω := X × (Fin r → G))
  | 1, start, hstart, v, f, hf, hbad => by
    let f' : Fin r → X → ℝ := fun i => f ⟨i.val, by omega⟩
    have hwalk : walkOp.walkOpAux π μ hr (1 * r) start f =
        walkOp.walkOpAux π μ hr r start f' :=
      walkOpAux_congr π μ hr (one_mul r) start f f' (fun _ _ _ => rfl)
    rw [hwalk, walkOpAux_block π μ hr start hstart f']
    have hbad' : (univ.filter fun t : Fin r => 2 * δ < |mean (f' t)|).card ≤ v := by
      let emb : Fin r ↪ Fin (1 * r) :=
        ⟨fun i => ⟨i.val, by omega⟩, fun i j h => by ext; exact Fin.mk.inj h⟩
      calc
        (univ.filter fun t : Fin r => 2 * δ < |mean (f' t)|).card
            = ((univ.filter fun t : Fin r => 2 * δ < |mean (f' t)|).map emb).card :=
              (card_map emb).symm
        _ ≤ (univ.filter fun t : Fin (1 * r) => 2 * δ < |mean (f t)|).card := by
              refine card_le_card fun t ht => ?_
              rcases mem_map.mp ht with ⟨i, hi, rfl⟩
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
        _ ≤ v := hbad
    simpa [one_mul, mul_one] using singleBlock_opNorm_le π μ hμ_sum hδ0 hδ1 hA hB f' (fun i => hf _) hbad'
  | q + 2, start, hstart, v, f, hf, hbad => by
    have hsplit : (q + 2) * r = r + (q + 1) * r := by ring
    let f' : Fin (r + (q + 1) * r) → X → ℝ := fun i => f ⟨i.val, by omega⟩
    have hwalk : walkOp.walkOpAux π μ hr ((q + 2) * r) start f =
        walkOp.walkOpAux π μ hr (r + (q + 1) * r) start f' :=
      walkOpAux_congr π μ hr hsplit start f f' (fun _ _ _ => rfl)
    rw [hwalk, walkOpAux_add π μ hr r ((q + 1) * r) start hr (by positivity) f']
    let f1 : Fin r → X → ℝ := fun i => f' ⟨i.val, by omega⟩
    let f2 : Fin ((q + 1) * r) → X → ℝ := fun i => f' ⟨r + i.val, by omega⟩
    let v1 := (univ.filter fun i : Fin r => 2 * δ < |mean (f1 i)|).card
    let v2 := (univ.filter fun i : Fin ((q + 1) * r) => 2 * δ < |mean (f2 i)|).card
    have hv_sum : v1 + v2 ≤ v := by
      let emb1 : Fin r ↪ Fin ((q + 2) * r) :=
        ⟨fun i => ⟨i.val, by omega⟩, fun i j h => by ext; exact Fin.mk.inj h⟩
      let emb2 : Fin ((q + 1) * r) ↪ Fin ((q + 2) * r) :=
        ⟨fun i => ⟨r + i.val, by omega⟩, fun i j h => by
          ext; have := congrArg Fin.val h; dsimp at this; omega⟩
      let S1 := (univ.filter fun i : Fin r => 2 * δ < |mean (f1 i)|).map emb1
      let S2 := (univ.filter fun i : Fin ((q + 1) * r) => 2 * δ < |mean (f2 i)|).map emb2
      have hdisj : Disjoint S1 S2 := by
        rw [disjoint_left]
        intro x hx1 hx2
        rcases mem_map.mp hx1 with ⟨i, _, rfl⟩
        rcases mem_map.mp hx2 with ⟨j, _, hj⟩
        have hi := i.isLt
        have hval : r + j.val = i.val := Fin.mk.inj hj
        omega
      calc
        v1 + v2 = S1.card + S2.card := by simp [S1, S2, v1, v2]
        _ = (S1 ∪ S2).card := (card_union_of_disjoint hdisj).symm
        _ ≤ (univ.filter fun t : Fin ((q + 2) * r) => 2 * δ < |mean (f t)|).card := by
              refine card_le_card fun t ht => ?_
              rcases mem_union.mp ht with ht1 | ht2
              · rcases mem_map.mp ht1 with ⟨i, hi, rfl⟩
                exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
              · rcases mem_map.mp ht2 with ⟨j, hj, rfl⟩
                exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
        _ ≤ v := hbad
    have hb1 : OpNormLe (walkOp.walkOpAux π μ hr r start f1) ((8 : ℝ) ^ r * δ ^ (r - 3 - v1)) := by
      rw [walkOpAux_block π μ hr start hstart f1]
      exact singleBlock_opNorm_le π μ hμ_sum hδ0 hδ1 hA hB f1 (fun i => hf _) le_rfl
    have hstart2 : (start + r) % r = 0 := by
      rw [Nat.add_mod, hstart, Nat.mod_self, add_zero, Nat.zero_mod]
    have hb2 : OpNormLe (walkOp.walkOpAux π μ hr ((q + 1) * r) (start + r) f2)
        ((8 : ℝ) ^ ((q + 1) * r) * δ ^ ((q + 1) * r - 3 * (q + 1) - v2)) :=
      walkOp_opNorm_le_blocks π μ hμ_nn hμ_sum hr hδ0 hδ1 hA hB (q + 1) (start + r) hstart2
        v2 f2 (fun i => hf _) le_rfl
    have hcomp := hb1.comp ((opNormLe_shiftOp hμ_nn hμ_sum).comp hb2)
    refine hcomp.mono ?_
    have hexp : (q + 2) * r - 3 * (q + 2) - v ≤
        (r - 3 - v1) + ((q + 1) * r - 3 * (q + 1) - v2) := by
      have : (q + 2) * r = r + (q + 1) * r := by ring
      omega
    have hpowd : δ ^ ((r - 3 - v1) + ((q + 1) * r - 3 * (q + 1) - v2)) ≤
        δ ^ ((q + 2) * r - 3 * (q + 2) - v) :=
      pow_le_pow_of_le_one hδ0 hδ1 hexp
    calc
      (8 : ℝ) ^ r * δ ^ (r - 3 - v1) *
          (1 * ((8 : ℝ) ^ ((q + 1) * r) * δ ^ ((q + 1) * r - 3 * (q + 1) - v2)))
          = (8 : ℝ) ^ (r + (q + 1) * r) *
              δ ^ ((r - 3 - v1) + ((q + 1) * r - 3 * (q + 1) - v2)) := by
            rw [one_mul, pow_add, pow_add]; ring
      _ = (8 : ℝ) ^ ((q + 2) * r) *
              δ ^ ((r - 3 - v1) + ((q + 1) * r - 3 * (q + 1) - v2)) := by
            rw [← hsplit]
      _ ≤ (8 : ℝ) ^ ((q + 2) * r) * δ ^ ((q + 2) * r - 3 * (q + 2) - v) :=
            mul_le_mul_of_nonneg_left hpowd (by positivity)

/-- **Full walk operator norm bound** for any walk length `w` divisible by `r`:
`‖T_0 B T_1 ... B T_{w-1}‖ ≤ 8^w * δ^(w - 3 * (w / r) - v)`. -/
theorem walkOp_opNorm_le [Nonempty X]
    (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ)
    (hμ_nn : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s, μ s = 1)
    (hr : 0 < r) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : OpNormLe (avgPermOp π - unifOp) (δ ^ 2))
    (hB : OpNormLe (shiftOp (X := X) μ - projH) δ)
    {w v : ℕ} (hdvd : r ∣ w) (f : Fin w → X → ℝ)
    (hf : ∀ t x, |f t x| ≤ 1)
    (hbad : (univ.filter fun t : Fin w => 2 * δ < |mean (f t)|).card ≤ v) :
    OpNormLe (walkOp π μ hr w f) ((8 : ℝ) ^ w * δ ^ (w - 3 * (w / r) - v)) := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [walkOp_eq_aux]
  have hmul : r * q = q * r := mul_comm r q
  have hdiv : r * q / r = q := Nat.mul_div_right q hr
  let f' : Fin (q * r) → X → ℝ := fun i => f ⟨i.val, by omega⟩
  have hwalk : walkOp.walkOpAux π μ hr (r * q) 0 f =
      walkOp.walkOpAux π μ hr (q * r) 0 f' :=
    walkOpAux_congr π μ hr hmul 0 f f' (fun _ _ _ => rfl)
  rw [hwalk, hdiv, hmul]
  have hbad' : (univ.filter fun t : Fin (q * r) => 2 * δ < |mean (f' t)|).card ≤ v := by
    let emb : Fin (q * r) ↪ Fin (r * q) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun i j h => by ext; exact Fin.mk.inj h⟩
    calc
      (univ.filter fun t : Fin (q * r) => 2 * δ < |mean (f' t)|).card
          = ((univ.filter fun t : Fin (q * r) => 2 * δ < |mean (f' t)|).map emb).card :=
            (card_map emb).symm
      _ ≤ (univ.filter fun t : Fin (r * q) => 2 * δ < |mean (f t)|).card := by
            refine card_le_card fun t ht => ?_
            rcases mem_map.mp ht with ⟨i, hi, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      _ ≤ v := hbad
  exact walkOp_opNorm_le_blocks π μ hμ_nn hμ_sum hr hδ0 hδ1 hA hB q 0 (Nat.zero_mod r) v f'
    (fun i => hf _) hbad'

/-- **Full walk expectation bound**:
Starting from uniform `(x, h) ∈ X × H`, the expected product of `w` outer signs `f_t` (with
`|f_t x| ≤ 1` and at most `v` exceptions to `|mean (f_t)| ≤ 2 * δ`) has magnitude at most
`8^w * δ^(w - 3 * (w / r) - v)`. -/
theorem walk_expectation_bound [Nonempty X]
    (π : G → Equiv.Perm X) (μ : (Fin r → G) → ℝ)
    (hμ_nn : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s, μ s = 1)
    (hr : 0 < r) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : OpNormLe (avgPermOp π - unifOp) (δ ^ 2))
    (hB : OpNormLe (shiftOp (X := X) μ - projH) δ)
    {w v : ℕ} (hdvd : r ∣ w) (f : Fin w → X → ℝ)
    (hf : ∀ t x, |f t x| ≤ 1)
    (hbad : (univ.filter fun t : Fin w => 2 * δ < |mean (f t)|).card ≤ v) :
    |uInner (fun _ => 1) (walkOp π μ hr w f (fun _ => 1))| ≤
      (8 : ℝ) ^ w * δ ^ (w - 3 * (w / r) - v) :=
  (walkOp_opNorm_le π μ hμ_nn hμ_sum hr hδ0 hδ1 hA hB hdvd f hf hbad).expectation_le

end ProductSpace

end
end AdaptiveMCSP
