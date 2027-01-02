module

public import ChartMiddleCoupledModel

@[expose] public section
namespace SphericalCovering.ChartMiddle.Coupled
open ChartGaussian ChartGaussian.Moments ChartQuotient ChartHighQuotient ChartMiddle.Cost
open Regular (Shape up_sum)

noncomputable def E (b : Table) (n : ℕ) (j : Bool) :=
  ((b n j [2,2]).sub ((Ball.scalar 2).mul (b n j [2,1,1]))).add (b n j [1,1,1,1])

noncomputable def L (b : Table) (n : ℕ) (j : Bool) :=
  ((b n j [2,2]).add ((Ball.scalar (n-4)).mul (b n j [2,1,1]))).sub
    ((Ball.scalar (n-3)).mul (b n j [1,1,1,1]))

namespace Compute
variable {b : Table} {x : Bank}

def E (x : Bank) (n : ℕ) (j : Bool) :=
  ((x n j [2,2]).sub ((scalar 2).mul (x n j [2,1,1]))).add (x n j [1,1,1,1])

def L (x : Bank) (n : ℕ) (j : Bool) :=
  ((x n j [2,2]).add (((scalar n).sub (scalar 4)).mul (x n j [2,1,1]))).sub
    (((scalar n).sub (scalar 3)).mul (x n j [1,1,1,1]))

theorem E_fits (h : Fits x b) (n : ℕ) (j : Bool) : (E x n j).Fits (Coupled.E b n j) := by
  have hs := scalar_fits 2
  rw [Nat.cast_ofNat] at hs
  exact ((h ..).sub (hs.mul (h ..))).add (h ..)

theorem L_fits (h : Fits x b) (n : ℕ) (j : Bool) : (L x n j).Fits (Coupled.L b n j) := by
  have hs (k : ℕ) : ((scalar n).sub (scalar k)).Fits (Ball.scalar ((n:ℝ)-k)) := by
    have hh := (scalar_fits n).sub (scalar_fits k)
    simpa [Ball.scalar,Ball.exactPoly,Ball.sub] using hh
  have h₄ := hs 4
  have h₃ := hs 3
  rw [Nat.cast_ofNat] at h₄ h₃
  exact ((h ..).add (h₄.mul (h ..))).sub (h₃.mul (h ..))

end Compute

structure Context (b : Table) (A : Ball) (F : Base) (n : ℕ) (a u z c : ℝ) : Prop where
  checked : Checked n b A
  dim : 6 ≤ n
  unit : |z| ≤ 1
  affine : A.Has z a
  nonneg : 0 ≤ a
  small : a < 1
  seed : Seed n b F z a c
  parameter : u = 1+((n:ℝ)-1)*a
  pos : ∀ j, 0 < (b n j []).lower ((-1+1)/2) ((1- -1)/2)

variable {b : Table} {A : Ball} {F : Base} {n : ℕ} {a u z c : ℝ} {p : Pattern}

lemma Context.den (h : Context b A F n a u z c) (j : Bool) :
    (b n j []).Has z (c*F (1-a) a n j) := h.seed _ le_rfl (by omega) rfl j

lemma Context.raw_mul (h : Context b A F n a u z c) (j : Bool) {v : Fin n → ℕ}
    (hs : Shape v p) (hp : p.SortedGE) (hd : p.sum = 4 ∨ p.sum = 6) :
    (b n j p).Has z (regular F u j v * (c*F (1-a) a n j)) := by
  have h₀ : off n u = a := by
    have hh := h.dim
    have hn : (n:ℝ)-1 ≠ 0 := by
      have hu : (6:ℝ) ≤ n := by exact_mod_cast hh
      linarith
    rw [off,h.parameter,add_sub_cancel_left,mul_div_cancel_left₀ _ hn]
  have he : z = (-1+1)/2+(1- -1)/2*z := by ring
  have hy := (h.pos j).trans_le ((h.den j).bounds h.unit he).1
  have hx := checked_iterate h.checked h.dim h.unit h.affine h.nonneg h.small h.seed hs hp
    (by unfold Active; omega) le_rfl j
  rw [regular,h₀,evaluate,sum_eq hs,mul_left_comm,div_mul_cancel₀ _ (right_ne_zero_of_mul hy.ne')]
  exact hx

lemma Context.mkRatio (h : Context b A F n a u z c) {j : Bool} {B : Ball} {x : ℝ}
    (hx : B.Has z (x * (c * F (1-a) a n j))) : (Ratio.mk B (b n j [])).Has z x := by
  have he : z = (-1+1)/2+(1- -1)/2*z := by ring
  have hy := (h.pos j).trans_le ((h.den j).bounds h.unit he).1
  exact ⟨_,_,hx,h.den j,(mul_div_cancel_right₀ _ hy.ne').symm⟩

lemma Context.raw (h : Context b A F n a u z c) (j : Bool) {v : Fin n → ℕ}
    (hs : Shape v p) (hp : p.SortedGE) (hd : p.sum = 4 ∨ p.sum = 6) :
    (Ratio.mk (b n j p) (b n j [])).Has z (regular F u j v) := h.mkRatio (h.raw_mul j hs hp hd)

lemma Context.orbit (h : Context b A F n a u z c) (j : Bool) (w : Fin 4 ↪ Fin n) :
    (Ratio.mk (E b n j) (b n j [])).Has z (eValue (regular F u j) w) ∧
    (Ratio.mk (L b n j) (b n j [])).Has z (lValue (regular F u j) w) := by
  let val := regular (n := n) F u j
  let y := c*F (1-a) a n j
  have h₂ : (b n j [2,2]).Has z (pair val (w 0) (w 1) (w 0) (w 1)*y) := by
    apply h.raw_mul j _ (by decide) (by decide)
    refine ⟨by simp,fun f => ?_⟩
    simp only [up_sum]
    simp [up,w.injective.eq_iff]
    ring
  have h₁ : (b n j [2,1,1]).Has z (pair val (w 0) (w 1) (w 0) (w 2)*y) := by
    apply h.raw_mul j _ (by decide) (by decide)
    refine ⟨by simp,fun f => ?_⟩
    simp only [up_sum]
    simp [up,w.injective.eq_iff]
    ring
  have h₀ : (b n j [1,1,1,1]).Has z (pair val (w 0) (w 1) (w 2) (w 3)*y) := by
    apply h.raw_mul j _ (by decide) (by decide)
    refine ⟨by simp,fun f => ?_⟩
    simp only [up_sum]
    simp [up,w.injective.eq_iff]
    ring
  constructor
  · apply h.mkRatio
    convert (h₂.sub ((Ball.scalar_has z 2).mul h₁ h.unit)).add h₀ using 1
    · rfl
    unfold eValue val y
    ring
  · apply h.mkRatio
    convert (h₂.add ((Ball.scalar_has z (n-4)).mul h₁ h.unit)).sub
      ((Ball.scalar_has z (n-3)).mul h₀ h.unit) using 1
    · rfl
    unfold lValue eValue val y
    ring

end SphericalCovering.ChartMiddle.Coupled
