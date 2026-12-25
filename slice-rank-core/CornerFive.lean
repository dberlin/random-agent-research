module
public import CornerIndices
public import CornerTwo
public import CornerThree

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Block Block.Joint
variable {K : Type} [Field K] [Infinite K] {n t q : ℕ}

/-- Both order statistics use the same normal and the same ordering of coordinates. -/
theorem Certified.bounds {G : System (univ : Finset (Fin 4)) (Fin n) K t}
    {f : Table (Fin 4) (Fin n) K} (cert : Certified G f)
    (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G (sorted 4 n))) (budget : t ≤ q) :
    Bounded f 2 (third q) ∧ Bounded f 3 (fourth q) := by
  have h₂ := cert.second fixed down budget
  have h₃ : Bounded f 2 (third q) := by
    apply advance (by decide) (le_max_left ..) h₂
    intro I card outside z b size nz small
    exact (cert.two fixed outside z size nz small card).trans (remote_prices G I budget).1
  refine ⟨h₃,advance (by decide) (third_le_fourth q) h₃ ?_⟩
  intro I card outside z b size nz small
  exact (cert.three fixed outside z size nz small card).trans (remote_prices G I budget).2

/-- Theorem 21 on the four input axes after singleton elimination. No
assumptions on a pivot set or the existence of a normal are needed. -/
theorem order_five {A : Type} [Finite A] (F : Subfield K) [Infinite F]
    {r : A → ℕ} (G : ∀ a, System (univ : Finset (Fin 4)) (Fin n) K (r a))
    (size : ∀ a, r a < q) (fixed : ∀ a j, ((G a).D j).card + 2 ≤ 4)
    (u : A → Table (Fin 4) (Fin n) K) (fail : ∀ a, u a ∉ (G a).space) :
    ∃ x : Parameters 4 n → K, (∀ p, x p ∈ F) ∧ Function.Injective (axisChange x) ∧
      ∀ a, ∃ f : Table (Fin 4) (Fin n) K,
        (∀ v ∈ (G a).space, (∑ z, f z * axisChange x v z) = 0) ∧
        (∑ z, f z * axisChange x (u a) z) = 1 ∧
        Bounded f 2 (third q) ∧ Bounded f 3 (fourth q) := by
  obtain ⟨x,P,base,act,inj,all⟩ := generic_separators_down F G u fail
  refine ⟨x,base,?_⟩
  rw [← act]
  refine ⟨inj,fun a => ?_⟩
  obtain ⟨f,cert,down,kill,unit⟩ := all a
  refine ⟨f,fun v hv => kill _ ?_,unit,cert.bounds
    (pencil_fixed (G := P.image (G a)) (by decide) (fixed a) (P.act univ (u a))) down (size a)⟩
  rw [← space_image inj]
  exact Submodule.mem_map_of_mem hv

#check Certified.bounds
#print axioms Certified.bounds
#check order_five
#print axioms order_five
end SliceCore.Corner.Locate
