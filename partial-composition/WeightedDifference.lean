module
public import WeightedScatter
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset Rotation
open scoped InnerProductSpace Classical

variable {N : ℕ} {Ω : Type} {f : Promise (Cube (Fin N))} {w : Fin N → ℝ} {B : ℝ}

def Difference (t : Ω → Fin N → ℝ) (g : Promise Ω) (w : Fin N → ℝ) (W : ℝ) : Prop :=
  ∃ G : Fin N → Room, ∃ U V : (x : Ω) → (i : Fin N) → (G i).E,
    (∀ x, g x = some false → ∑ i, w i * ‖U x i‖^2 ≤ W) ∧
    (∀ y, g y = some true → ∑ i, w i * ‖V y i‖^2 ≤ W) ∧
    ∀ x, g x = some false → ∀ y, g y = some true →
      ∑ i, (t x i-t y i) * ⟪U x i, V y i⟫_ℝ = 1

private theorem charge {H : Room} {G : Fin N → Room} (s : Bool) (t : Fin N → ℝ)
    (U : Cube (Fin N) → Fin N → H.E) (P : ∀ i, (G i).E)
    (pos : ∀ i, 0 ≤ w i) {C : ℝ} (nn : 0 ≤ C) (size : ∀ i, ‖P i‖^2 ≤ C)
    (cost : ∀ z, amp t z ≠ 0 → ∑ i, w i * ‖U z i‖^2 ≤ B) :
    ∑ i, w i * ‖scatter (H:=H) (G:=G i) s t i U (P i)‖^2 ≤ C*B := by
  simp_rw [scatter_norm, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ z, (amp t z)^2 * (C*B) := by
      refine sum_le_sum fun z _ => ?_
      by_cases h : amp t z = 0
      · simp [h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (cost z h) nn) (sq_nonneg _))
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hi := mul_le_mul_of_nonneg_left (size i)
        (mul_nonneg (pos i) (mul_nonneg (sq_nonneg (amp t z)) (sq_nonneg ‖U z i‖)))
      linarith only [hi]
    _ = _ := by rw [← sum_mul, amp_norm, one_mul]

/-- Every assignment in the support of the rotated product state is legal
with the prescribed label. Outside these assignments the vectors are unrestricted. -/
theorem HasWitness.difference
    (hw : HasWitness w {x | f x = some false} {y | f y = some true} B)
    (pos : ∀ i, 0 ≤ w i) (t : Ω → Fin N → ℝ) (g : Promise Ω)
    {C : ℝ} (nn : 0 ≤ C)
    (factor : ∀ i, ∃ G : Room, ∃ P Q : Ω → G.E,
      (∀ x, ‖P x‖^2 ≤ C) ∧ (∀ y, ‖Q y‖^2 ≤ C) ∧
      ∀ x y b, overlap (t x i) (t y i) b (!b) =
        (t x i-t y i) * (-sgn b) * ⟪P x,Q y⟫_ℝ)
    (legal : ∀ x b, g x = some b → ∀ z, amp (t x) z ≠ 0 → f z = some b) :
    Difference t g w (C*B) := by
  obtain ⟨H,U,V,hu,hv,eq⟩ := hw
  choose G P Q hp hq fac using factor
  refine ⟨fun i => { E := Rotation.Space N H (G i) },
    fun x i => scatter (H:=H) (G:=G i) false (t x) i U (P i x),
    fun y i => scatter (H:=H) (G:=G i) true (t y) i V (Q i y), ?_, ?_, ?_⟩
  · exact fun x hx => charge (H:=H) (G:=G) false (t x) U (fun i => P i x) pos nn (fun i => hp i x)
      (fun z hz => hu z (legal x _ hx z hz))
  · exact fun y hy => charge (H:=H) (G:=G) true (t y) V (fun i => Q i y) pos nn (fun i => hq i y)
      (fun z hz => hv z (legal y _ hy z hz))
  · intro x hx y hy
    refine (sum_congr rfl (fun i _ => scatter_cross (H:=H) (G:=G i) (t x) (t y) i U V
      (P i x) (Q i y) (fac i x y))).trans ?_
    rw [sum_comm]
    refine Eq.trans ?_ (kernel_total (t x) (t y))
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum, ← sum_filter]
    by_cases a : amp (t x) z = 0
    · simp [a]
    by_cases b : amp (t y) u = 0
    · simp [b]
    rw [eq z (legal x _ hx z a) u (legal y _ hy u b), mul_one]

theorem HasWitness.wildcard_difference {J : Fin N → Type} [∀ i, Fintype (J i)]
    (hw : HasWitness w {x | f x = some false} {y | f y = some true} B)
    (pos : ∀ i, 0 ≤ w i) (g : (i : Fin N) → Promise (Cube (J i)))
    (t : Blocks J → Fin N → ℝ) (unit : ∀ x i, |t x i| ≤ 1)
    (margin : ∀ x i b, g i (x i) = some b → 1/3 ≤ sgn b * t x i) :
    Difference t (wildcard f g) w (1134*B) := by
  apply hw.difference pos t _ (by norm_num : (0:ℝ) ≤ 1134)
    (fun i => factors (fun x => t x i) (fun x => unit x i))
  intro x b hx z hz
  unfold wildcard at hx
  split at hx
  · rename_i h
    rw [← Option.some.inj hx]
    apply h.choose_spec
    intro i a ha
    by_contra ne
    exact hz (prod_eq_zero (mem_univ i) (forced (margin x i a ha) ne))
  · contradiction

#check HasWitness.difference
#print axioms HasWitness.difference
#check HasWitness.wildcard_difference
#print axioms HasWitness.wildcard_difference
end PartialComposition.Weighted
