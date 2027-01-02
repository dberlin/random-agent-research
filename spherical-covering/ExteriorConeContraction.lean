module

public import ExteriorConeSignedReduction

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Finset Real

namespace Cone.Contraction

/-- The coefficient at power `p` of T. Each compact moment has order
`k+1` and radius exponent `j`. The extra T in the Q terms of the price
and auxiliary field is recorded by `offset = 1`. -/
def products (d offset : ℕ) (r : ℝ) (F : ℕ → ℝ) (Q : ℕ → ℕ → ℝ → ℝ) (p : ℕ) (z : ℝ) :=
  ∑ k ∈ range (d+1), ∑ j ∈ range (k+1),
    if k-j+offset = p then F k * r^j * Q (k+1) j z else 0

def eval (d : ℕ) (T : ℝ) (c : ℕ → ℝ → ℝ) (z : ℝ) :=
  ∑ p ∈ range (d+2), T^p * c p z

def seed (g : ℝ → ℝ) (p : ℕ) (z : ℝ) := if p = 0 then g z else 0

/-- The B column stops one order before the last retained Q and Y. -/
def nextB (d : ℕ) (B : ℕ → ℝ) (k : ℕ) : ℝ := if k < d then B (k+1) else 0

def U (d : ℕ) (ℓ R τ : ℝ) (H : ℕ → ℝ) (G M : ℝ → ℝ) (Q Y : ℕ → ℕ → ℝ → ℝ) :=
  seed (fun z => ℓ*G z - M z) + products d 1 (R/2.45) (fun k => -H k) Q +
    products d 0 (R/2.45) (fun k => H k*(1-τ)*R) Y

def Column (d : ℕ) (R : ℝ) (C : ℕ → ℝ) (Q : ℕ → ℕ → ℝ → ℝ) :=
  products d 0 (R/2.45) (fun k => R*C k) Q

def Auxiliary (d : ℕ) (R τ : ℝ) (C B : ℕ → ℝ) (M : ℝ → ℝ) (Q Y : ℕ → ℕ → ℝ → ℝ) :=
  seed (fun z => -B 0*M z) +
    products d 0 (R/2.45) (fun k => R*(C k - τ*nextB d B k)) Y +
    products d 1 (R/2.45) (fun k => -nextB d B k) Q

lemma eval_add (d : ℕ) (T : ℝ) (c f : ℕ → ℝ → ℝ) (z : ℝ) :
    eval d T (c+f) z = eval d T c z + eval d T f z := by
  simp only [eval, Pi.add_apply, mul_add, sum_add_distrib]

lemma eval_seed (d : ℕ) (T : ℝ) (g : ℝ → ℝ) (z : ℝ) : eval d T (seed g) z = g z := by
  unfold eval
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0 < d+2))]
  · simp [seed]
  · intro p _ hp
    simp [seed, hp]

lemma eval_products (d : ℕ) {offset : ℕ} (hoff : offset ≤ 1) (T r : ℝ)
    (F : ℕ → ℝ) (Q : ℕ → ℕ → ℝ → ℝ) (z : ℝ) :
    eval d T (products d offset r F Q) z = T^offset *
      ∑ k ∈ range (d+1), F k * homogeneous k T r (fun j => Q (k+1) j z) := by
  simp only [eval, products, homogeneous, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have hk' := mem_range.mp hk
  rw [sum_eq_single_of_mem (k-j+offset) (mem_range.mpr (by omega : k-j+offset < d+2))]
  · rw [ite_eq_left rfl, pow_add]
    ring
  · intro p _ hp
    rw [ite_eq_right hp.symm, mul_zero]

lemma nextB_sum (d : ℕ) (B : ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ k ∈ range (d+1), nextB d B k * f k) = ∑ k ∈ range d, B (k+1) * f k := by
  rw [sum_range_succ, show nextB d B d = 0 by simp [nextB], zero_mul, add_zero]
  exact sum_congr rfl fun k hk => by rw [nextB, ite_eq_left (mem_range.mp hk)]

end Cone.Contraction

namespace Laurent.Z.Bank.Decodes
open Cone Cone.Contraction SignedOutputs
variable {s w : ℕ} {u : ℂ} {d : Bank}

/-- Eliminate P by its exact linear recurrence, retaining the unshifted
mass separately and padding the shifted field by a terminal zero. -/
lemma plain_column (v : Decodes d s w u) (b : Strip) (R τ T z : ℝ) (B : ℕ → ℝ) :
    column b B (v.plain τ T (R/2.45)) z = B 0*v.M z +
      T*column b (nextB (degree b) B) (fun k => v.kept T (R/2.45) (k+1)) z +
      R*τ*column b (nextB (degree b) B) (fun k => v.tilted T (R/2.45) (k+1)) z := by
  unfold column
  rw [nextB_sum, nextB_sum, sum_range_succ', plain_zero, mul_sum, mul_sum, add_comm _ (B 0*v.M z),
    add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [plain_succ]
  ring

lemma eval_U (v : Decodes d s w u) (b : Strip) (ℓ R τ T z : ℝ) (H : ℕ → ℝ) :
    Contraction.eval (degree b) T (U (degree b) ℓ R τ H v.G v.M v.Q v.Y) z =
      ℓ*v.G z - v.M z - T*column b H (fun k => v.kept T (R/2.45) (k+1)) z +
        (1-τ)*R*column b H (fun k => v.tilted T (R/2.45) (k+1)) z := by
  rw [U, eval_add, eval_add, eval_seed, eval_products _ (by decide), eval_products _ (by decide)]
  simp only [column, kept, tilted, Nat.add_sub_cancel, pow_zero, pow_one, one_mul,
    neg_mul, sum_neg_distrib, mul_neg, sub_eq_add_neg]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

lemma eval_Column (v : Decodes d s w u) (b : Strip) (R T z : ℝ) (C : ℕ → ℝ) :
    Contraction.eval (degree b) T (Column (degree b) R C v.Q) z =
      R*column b C (fun k => v.kept T (R/2.45) (k+1)) z := by
  rw [Column, eval_products _ (by decide), pow_zero, one_mul]
  simp only [column, kept, Nat.add_sub_cancel, mul_sum, mul_assoc]

lemma eval_Auxiliary (v : Decodes d s w u) (b : Strip) (R τ T z : ℝ) (C B : ℕ → ℝ) :
    Contraction.eval (degree b) T (Auxiliary (degree b) R τ C B v.M v.Q v.Y) z =
      R*column b C (fun k => v.tilted T (R/2.45) (k+1)) z -
        column b B (v.plain τ T (R/2.45)) z := by
  rw [Auxiliary, eval_add, eval_add, eval_seed, eval_products _ (by decide),
    eval_products _ (by decide), plain_column]
  simp only [column, kept, tilted, Nat.add_sub_cancel, pow_zero, pow_one, one_mul,
    mul_assoc, sub_mul, mul_sub, sum_sub_distrib, neg_mul, sum_neg_distrib, ← mul_sum]
  ring

/-- The contracted column is positive `R*CQ`, so the argument B of
`grouped` is its negative. Both its value and its first difference use
this same signed contraction. -/
theorem groupedOutputs_eq_contraction (v : Decodes d s w u) (b : Strip) (n : ℕ)
    (K T x : ℝ) (positive : Bool) :
    v.groupedOutputs b n K T x positive =
      grouped b (√K) (1/n) T x positive
        (Contraction.eval (degree b) T
          (U (degree b) (L b n K) (√K) (1/n) (C16.H b n K) v.G v.M v.Q v.Y))
        (fun z => -Contraction.eval (degree b) T (Column (degree b) (√K) (C16.C b n K) v.Q) z)
        (Contraction.eval (degree b) T
          (Auxiliary (degree b) (√K) (1/n) (C16.C b n K) (C16.B b n K) v.M v.Q v.Y))
        v.M (v.Q 1 0) (fun z => L b n K*v.G z) (v.Y 1 0) := by
  unfold groupedOutputs
  dsimp only
  congr 1
  · funext z
    exact (v.eval_U b _ _ _ _ z _).symm
  · funext z
    rw [v.eval_Column, neg_mul]
  · funext z
    exact (v.eval_Auxiliary b _ _ _ z _ _).symm

end Laurent.Z.Bank.Decodes
end SphericalCovering.AngularLoss.Exterior.C16
