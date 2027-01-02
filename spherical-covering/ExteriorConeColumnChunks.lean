module

public import ExteriorConeChunk
public import ExteriorConeContraction

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Finset Set

/-- The field in slot `(k,j)` already includes its homogeneous radius power.
The signed seed fields do not carry a radius power. -/
structure FieldPack where
  L : Field
  negOne : Field
  negB : Field
  hQ : ℕ → ℕ → Field
  hY : ℕ → ℕ → Field
  cQ : ℕ → ℕ → Field
  cY : ℕ → ℕ → Field
  bQ : ℕ → ℕ → Field

structure MomentPack where
  G : Moment
  M : Moment
  Q : ℕ → ℕ → Moment
  Y : ℕ → ℕ → Moment

/-- One row family of the triangular product. -/
def FieldRows (field : ℕ → ℕ → Field) (u : ℂ) (X : ℝ) (d : ℕ) (r : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ k ≤ d, ∀ j ≤ k, (field k j).Correct u X (F k * r^j)

structure FieldPack.Correct (f : FieldPack) (u : ℂ) (X : ℝ) (d : ℕ) (ℓ R τ : ℝ)
    (H C B : ℕ → ℝ) : Prop where
  L : f.L.Correct u X ℓ
  negOne : f.negOne.Correct u X (-1)
  negB : f.negB.Correct u X (-B 0)
  hQ : FieldRows f.hQ u X d (R/2.45) (fun k => -H k)
  hY : FieldRows f.hY u X d (R/2.45) (fun k => H k*(1-τ)*R)
  cQ : FieldRows f.cQ u X d (R/2.45) (fun k => R*C k)
  cY : FieldRows f.cY u X d (R/2.45) (fun k => R*(C k - τ*nextB d B k))
  bQ : FieldRows f.bQ u X d (R/2.45) (fun k => -nextB d B k)

structure MomentPack.Correct (m : MomentPack) (u : ℂ) (a : ℝ) (d : ℕ) (g s : ℝ → ℝ)
    (q y : ℕ → ℕ → ℝ → ℝ) : Prop where
  G : m.G.Correct u g
  M : m.M.Correct u s
  Q : ∀ k ≤ d, ∀ j ≤ k, (m.Q (k+1) j).Correct u (q (k+1) j)
  Y : ∀ k ≤ d, ∀ j ≤ k, (m.Y (k+1) j).Correct u (y (k+1) j)
  diffG : DifferentiableAt ℝ g a
  diffM : DifferentiableAt ℝ s a
  diffQ : ∀ k ≤ d, ∀ j ≤ k, DifferentiableAt ℝ (q (k+1) j) a
  diffY : ∀ k ≤ d, ∀ j ≤ k, DifferentiableAt ℝ (y (k+1) j) a

namespace Chunk

/-- At fixed power `p`, the inner triangular sum has at most one term for
any `k`. Test its support before requesting either packed factor. -/
def products (o d offset : ℕ) (field : ℕ → ℕ → Field) (moment : ℕ → ℕ → Moment) (p : ℕ) :=
  total (fun k => if offset ≤ p ∧ p ≤ k+offset then
    product o (field k (k+offset-p)) (moment (k+1) (k+offset-p)) else 0) (d+1)

def seed (b : Chunk) (p : ℕ) : Chunk := if p = 0 then b else 0

def U (o d : ℕ) (f : FieldPack) (m : MomentPack) (p : ℕ) :=
  seed (product o f.L m.G + product o f.negOne m.M) p +
    products o d 1 f.hQ m.Q p + products o d 0 f.hY m.Y p

def Column (o d : ℕ) (f : FieldPack) (m : MomentPack) (p : ℕ) :=
  products o d 0 f.cQ m.Q p

def Auxiliary (o d : ℕ) (f : FieldPack) (m : MomentPack) (p : ℕ) :=
  seed (product o f.negB m.M) p + products o d 0 f.cY m.Y p + products o d 1 f.bQ m.Q p

local notation "I" => Icc (-2.25:ℝ) 3.25
variable {u : ℂ} {X a x r ℓ R τ : ℝ} {d : ℕ} {H C B F : ℕ → ℝ}
  {G M : ℝ → ℝ} {Q Y : ℕ → ℕ → ℝ → ℝ} {f : FieldPack} {m : MomentPack}

lemma products_correct {field : ℕ → ℕ → Field} {moment : ℕ → ℕ → Moment}
    (hf : FieldRows field u X d r F)
    (hm : ∀ k ≤ d, ∀ j ≤ k, (moment (k+1) j).Correct u (Q (k+1) j))
    (hd : ∀ k ≤ d, ∀ j ≤ k, DifferentiableAt ℝ (Q (k+1) j) a)
    (o offset p : ℕ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    (products o d offset field moment p).Correct o u X a x
      (Contraction.products d offset r F Q p) := by
  unfold products Contraction.products
  refine total_correct (F := fun k z => ∑ j ∈ range (k+1),
    if k-j+offset = p then F k * r^j * Q (k+1) j z else 0) hne ?_
  intro k hk
  have hk' := Nat.le_of_lt_succ hk
  by_cases h : offset ≤ p ∧ p ≤ k+offset
  · have hj : k+offset-p ≤ k := by omega
    have eq (z : ℝ) : (∑ j ∈ range (k+1),
        if k-j+offset = p then F k * r^j * Q (k+1) j z else 0) =
        F k * r^(k+offset-p) * Q (k+1) (k+offset-p) z := by
      rw [sum_eq_single_of_mem (k+offset-p) (mem_range.mpr (Nat.lt_succ_of_le hj))]
      · rw [ite_eq_left (by omega)]
      · intro j hj' hne'
        have := mem_range.mp hj'
        rw [ite_eq_right (by omega)]
    simp only [ite_eq_left h,eq]
    exact product_correct (hf k hk' _ hj) (hm k hk' _ hj) (hd k hk' _ hj) o ha hx hne
  · have eq (z : ℝ) : (∑ j ∈ range (k+1),
        if k-j+offset = p then F k * r^j * Q (k+1) j z else 0) = 0 := by
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
    simp only [ite_eq_right h,eq]
    exact Correct.zero o u X a x

lemma seed_correct {b : Chunk} {o : ℕ} (h : b.Correct o u X a x G) (p : ℕ) :
    (seed b p).Correct o u X a x (Contraction.seed G p) := by
  unfold seed Contraction.seed
  by_cases hp : p = 0
  · simpa only [ite_eq_left hp] using h
  · simpa only [ite_eq_right hp] using Correct.zero o u X a x

variable (hf : f.Correct u X d ℓ R τ H C B) (hm : m.Correct u a d G M Q Y)
include hf hm

theorem U_correct (o p : ℕ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    (U o d f m p).Correct o u X a x (Contraction.U d ℓ R τ H G M Q Y p) := by
  have hs : (product o f.L m.G + product o f.negOne m.M).Correct o u X a x
      (fun z => ℓ*G z - M z) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      (product_correct hf.L hm.G hm.diffG o ha hx hne).add
        (product_correct hf.negOne hm.M hm.diffM o ha hx hne) hne
  exact ((seed_correct hs p).add
    (products_correct hf.hQ hm.Q hm.diffQ o 1 p ha hx hne) hne).add
      (products_correct hf.hY hm.Y hm.diffY o 0 p ha hx hne) hne

theorem Column_correct (o p : ℕ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    (Column o d f m p).Correct o u X a x (Contraction.Column d R C Q p) :=
  products_correct hf.cQ hm.Q hm.diffQ o 0 p ha hx hne

theorem Auxiliary_correct (o p : ℕ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    (Auxiliary o d f m p).Correct o u X a x (Contraction.Auxiliary d R τ C B M Q Y p) :=
  ((seed_correct (product_correct hf.negB hm.M hm.diffM o ha hx hne) p).add
    (products_correct hf.cY hm.Y hm.diffY o 0 p ha hx hne) hne).add
      (products_correct hf.bQ hm.Q hm.diffQ o 1 p ha hx hne) hne

end Chunk
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
