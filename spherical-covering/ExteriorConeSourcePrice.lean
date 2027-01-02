module

public import ExteriorConeSourceLink
public import ExteriorConeLiftCharge
public import ExteriorConeColumnChunks

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Finset Set Slab Laurent.Z

abbrev GridData := ℕ → ℕ → Contraction.Block

structure Targets where
  U : GridData
  Column : GridData
  Auxiliary : GridData
  M : GridData
  V : GridData
  G : GridData

def price (d o : ℕ) (b : ℕ → Chunk) (ref : GridData) : ℚ :=
  Bank.total (fun k => (b k).error) (d+1) +
    Bank.total (fun j => Bank.total (Chunk.residualFee d o b ref j) 14) (d+1)

def directPrice (o : ℕ) (f : Field) (m : Moment) (ref : GridData) :=
  price 0 o (fun _ => Chunk.product o f m) ref

def auxLimit : Strip → ℚ
  | .first => 0.0002
  | .second => 0.00025
  | .third => 0.0008

structure Prices (s : Strip) (f : FieldPack) (one radius : Field) (m : MomentPack) (t : Targets) : Prop where
  U : price (degree s+1) 2 (Chunk.U 2 (degree s) f m) t.U ≤ 0.001
  Column : price (degree s+1) 1 (Chunk.Column 1 (degree s) f m) t.Column ≤ 0.00024
  value : price (degree s+1) 0 (Chunk.Column 0 (degree s) f m) t.Column ≤ 0.00024
  Auxiliary : price (degree s+1) 1 (Chunk.Auxiliary 1 (degree s) f m) t.Auxiliary ≤ auxLimit s
  M : directPrice 0 one m.M t.M ≤ 0.00000001
  D : directPrice 1 one m.M t.M ≤ 0.000001
  V : directPrice 0 radius (m.Q 1 0) t.V ≤ 0.00000001
  G : directPrice 0 f.L m.G t.G ≤ 0.0000001

noncomputable section

def Represents (t : GridData) (d : ℕ) (u : ℂ) (X T : ℝ) (z : ℕ → ℂ) : Prop :=
  ∃ p : ℕ → ℕ → Plane, (∀ j ≤ d, ∀ i < 14, Supports (t j i) (p j i)) ∧
    ∀ x, poly z x = ∑ j ∈ range (d+1), ∑ i ∈ range 14,
      cheb X i * cheb (2*T-1) j * (spatial (p j i) u 26 x / 2^50)

structure Targets.Correct (t : Targets) (d : ℕ) (u : ℂ) (X T : ℝ) (z : Values) : Prop where
  U : Represents t.U (d+1) u X T z.U
  Column : Represents t.Column (d+1) u X T z.Column
  Auxiliary : Represents t.Auxiliary (d+1) u X T z.Auxiliary
  M : Represents t.M 0 u X T z.M
  V : Represents t.V 0 u X T z.V
  G : Represents t.G 0 u X T z.G

variable {u : ℂ} {X a x T : ℝ} {t : GridData} {z : ℕ → ℂ} {d o : ℕ} {e : ℚ}
local notation "I" => Icc (-2.25:ℝ) 3.25

structure Site (u : ℂ) (X a x T : ℝ) : Prop where
  hu : ‖u‖ = 1
  hX : |X| ≤ 1
  ha : a ∈ I
  hx : x ∈ I
  hne : x ≠ a
  hT : T ∈ Icc (0:ℝ) 1

lemma Site.estimate (h : Site u X a x T) {b : ℕ → Chunk} {F : ℕ → ℝ → ℝ}
    (ht : Represents t d u X T z) (hc : ∀ p ≤ d, (b p).Correct o u X a x (F p))
    (he : price d o b t ≤ e) :
    |atOrder o a x (poly z) - atOrder o a x (fun y => ∑ k ∈ range (d+1), T^k * F k y)| ≤ (e:ℝ) := by
  obtain ⟨q,hq,eq⟩ := ht
  rw [abs_sub_comm]
  refine (Chunk.comparison h.hu h.ha h.hx h.hne h.hT h.hX hc hq eq).trans ?_
  rw [← Rat.cast_add, Rat.cast_le]
  simpa only [price, Bank.total_eq] using he

lemma Site.direct (h : Site u X a x T) {F : Field} {M : Moment} {f : ℝ} {g : ℝ → ℝ}
    (ht : Represents t 0 u X T z) (hf : F.Correct u X f) (hm : M.Correct u g)
    (hd : DifferentiableAt ℝ g a) (he : directPrice o F M t ≤ e) :
    |atOrder o a x (poly z) - atOrder o a x (fun y => f*g y)| ≤ (e:ℝ) := by
  simpa only [Nat.zero_add, sum_range_one, pow_zero, one_mul] using
    h.estimate (b := fun _ => Chunk.product o F M) (F := fun _ y => f*g y) ht
      (fun _ _ => Chunk.product_correct hf hm hd o h.ha h.hx h.hne) he

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
