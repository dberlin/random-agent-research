module
public import WeightedCounts
public import WeightedWitness

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped InnerProductSpace

private theorem sum_suffix {n h k : ℕ} (e : n = h+k) (g : Fin n → ℝ)
    (zero : ∀ i : Fin n, i.val < h → g i = 0) :
    ∑ i, g i = ∑ j : Fin k, g ⟨h+j.val, by omega⟩ := by
  subst n
  rw [Fin.sum_univ_add, sum_eq_zero (fun i _ => zero _ i.isLt), zero_add]
  rfl

/-- Restore the physical coordinates by placing zero vectors before the suffix. -/
theorem HasWitness.restore {n h : ℕ} {w : Fin n → ℕ} {f : Promise (Cube (Fin n))} {B : ℝ}
    (hw : HasWitness (suffix w h) {x | Projected f h false (sites x).card}
      {y | Projected f h true (sites y).card} B) (layer : Layered f) (hn : h ≤ n) :
    HasWitness (fun i => (w i : ℝ)) {x | f x = some false} {y | f y = some true} B := by
  obtain ⟨H,U,V,hu,hv,inner⟩ := hw
  let lift (F : Cube (Fin (n-h)) → Fin (n-h) → H.E) (x : Cube (Fin n)) (i : Fin n) :=
    if hi : h ≤ i.val then F (dropBits h x) ⟨i.val-h, by omega⟩ else 0
  have tail (F : Cube (Fin (n-h)) → Fin (n-h) → H.E) (x : Cube (Fin n)) (j : Fin (n-h)) :
      lift F x ⟨h+j.val, by omega⟩ = F (dropBits h x) j := by
    simp [lift]
  have cost (F : Cube (Fin (n-h)) → Fin (n-h) → H.E) (x : Cube (Fin n)) :
      ∑ i, (w i : ℝ) * ‖lift F x i‖ ^ 2 =
        ∑ j, suffix w h j * ‖F (dropBits h x) j‖ ^ 2 := by
    rw [sum_suffix (Nat.add_sub_of_le hn).symm]
    · simp only [tail]; rfl
    · intro i hi
      simp [lift, not_le.mpr hi]
  refine ⟨H, lift U, lift V, fun x hx => ?_, fun y hy => ?_, fun x hx y hy => ?_⟩
  · rw [cost]
    exact hu _ (project_label layer hn hx)
  · rw [cost]
    exact hv _ (project_label layer hn hy)
  · rw [sum_filter, sum_suffix (Nat.add_sub_of_le hn).symm]
    · simp only [tail]
      rw [← sum_filter]
      exact inner _ (project_label layer hn hx) _ (project_label layer hn hy)
    · intro i hi
      simp [lift, not_le.mpr hi]

#check HasWitness.restore
#print axioms HasWitness.restore
end PartialComposition.Weighted
