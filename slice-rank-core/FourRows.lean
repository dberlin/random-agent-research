module

public import FourList
public import FrameKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {X Y Z F : Type} [Field F] [Fintype X] [Fintype Y] [Fintype Z] {t k : ℕ}

private theorem tail_batches (P : Frame X Y F k) (z₀ : Z) (hz : Fintype.card Z = t*k+1) :
    ∃ (G : Fin t → X → Z → F), ∀ d : Z → F, d z₀ = 0 → ∃ l : Fin t → Y → F,
      ∀ z, (∑ x, ∑ y, P.matrix x y * ∑ i, G i x z * l i y) = d z := by
  let e := Fintype.equivOfCardEq (α := Fin t × Fin k) (β := {z : Z // z ≠ z₀}) (by
    rw [Fintype.card_subtype_compl (· = z₀)]
    simp [hz])
  let g (i : Fin t) (j : Fin k) (z : Z) : F := if (e (i,j)).val = z then 1 else 0
  choose G u hu using fun i => P.pack (g i) (fun j (d : Z → F) => d (e (i,j)))
  refine ⟨G, fun d hd => ⟨fun i y => u i y d, fun z => ?_⟩⟩
  calc
    _ = ∑ i, ∑ x, ∑ y, P.matrix x y * (G i x z * u i y d) := by
      simp only [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ p : Fin t × Fin k, (if (e p).val = z then (1 : F) else 0) * d (e p) := by
      rw [Fintype.sum_prod_type]
      simp only [hu, g]
    _ = ∑ p : {z : Z // z ≠ z₀}, (if p.val = z then (1 : F) else 0) * d p :=
      e.sum_comp (fun p => (if p.val = z then (1 : F) else 0) * d p)
    _ = d z := by
      by_cases h : z = z₀
      · subst z
        rw [hd]
        exact Finset.sum_eq_zero fun p _ => by rw [ite_eq_right p.property, zero_mul]
      · have cond (p : {z : Z // z ≠ z₀}) : p.val = z ↔ p = ⟨z,h⟩ :=
          ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
        simp [cond, ite_mul]

/-- A single fixed list works on the whole hyperplane, with just the free
multipliers chosen separately for each member. -/
theorem Frame.hyperplane (P : Frame X Y F k) (z₀ : Z) (hk : 0 < k)
    (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k) (hz : Fintype.card Z = t*k+1) :
    ∃ H : FourList X Y Z F t k, ∀ T : X × Y × Z → F,
      (∑ x, ∑ y, P.matrix x y * T (x,y,z₀)) = 0 → H.Generates T := by
  obtain ⟨f,g,A,ker⟩ := P.kernel_generators hk hx hy
  obtain ⟨G,pack⟩ := tail_batches P z₀ hz
  refine ⟨⟨f,g,A,G⟩, fun T hT => ?_⟩
  obtain ⟨l,hl⟩ := pack (fun z => ∑ x, ∑ y, P.matrix x y * T (x,y,z)) hT
  let R (z : Z) (x : X) (y : Y) := T (x,y,z) - ∑ i, G i x z * l i y
  have zero (z : Z) : (∑ x, ∑ y, P.matrix x y * R z x y) = 0 := by
    simp only [R, mul_sub, Finset.sum_sub_distrib, hl, sub_self]
  choose u v w eq using fun z => ker (R z) (zero z)
  exact ⟨fun i y z => u z i y, fun i x z => v z i x, fun i z => w z i, l,
    fun x y z => sub_eq_iff_eq_add.mp (eq z x y)⟩

abbrev Inputs (k : ℕ) := Fin (k*k+k) × Fin (k*k+k) × Fin (k*k*k+1)

/-- The list has length 4k²−1, strictly below the threshold. The integer bound
uses floor(sqrt q) so that all constants and roundings remain explicit. -/
theorem four_parameters (s q : ℕ) (hq : 4 ≤ q) :
    ∃ k : ℕ, 0 < k ∧ 3*(k*k) + (k*k-1) < q ∧
      s * q^3 * Nat.sqrt q ≤ 16384 * (s * ((k*k+k)^2 * (k*k*k+1))) := by
  let k := Nat.sqrt (q/4)
  have lo : k*k ≤ q/4 := Nat.sqrt_le _
  have hi : q/4 < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
  have hqk : q ≤ 16*(k*k) := by
    have step := Nat.mul_le_mul (show k+1 ≤ 2*k by omega) (show k+1 ≤ 2*k by omega)
    nlinarith [show q < 4*((k+1)*(k+1)) by omega]
  have root : Nat.sqrt q ≤ 4*k := by nlinarith [Nat.sqrt_le q]
  refine ⟨k,hk,by have := Nat.mul_pos hk hk; omega,?_⟩
  rw [sq, mul_assoc (k*k+k)]
  calc
    _ ≤ s * (16*(k*k))^3 * (4*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hqk 3)) root
    _ = 16384 * (s * (k*k * (k*k * (k*k*k)))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.le_add_right _ _) (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

#check four_parameters
#print axioms four_parameters
#check Frame.hyperplane
#print axioms Frame.hyperplane
end SliceCore.Block.FullPair
