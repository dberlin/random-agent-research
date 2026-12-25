module
public import ParityModel

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section

/-- Vary one independent draw and cancel the unchanged sign factors. -/
theorem separate {X Y : Type} (S : Finset X) (F : X → Y → ℝ)
    (sq : ∀ p a, F p a * F p a = 1) (b : Y)
    (h : ∀ a : X → Y, (∏ p ∈ S, F p (a p)) = ∏ p ∈ S, F p b)
    (p : X) (hp : p ∈ S) (a : Y) : F p a = F p b := by
  let g (q : X) := if q = p then a else b
  have rest : (∏ q ∈ S.erase p, F q (g q)) = ∏ q ∈ S.erase p, F q b := by
    refine prod_congr rfl fun q hq => ?_
    rw [show g q = b from ite_eq_right (mem_erase.mp hq).1]
  have eq := h g
  rw [← mul_prod_erase _ (fun q => F q (g q)) hp, ← mul_prod_erase _ (fun q => F q b) hp,
    rest, show g p = a from ite_eq_left rfl] at eq
  refine mul_right_cancel₀ (prod_ne_zero_iff.mpr fun q _ => ?_) eq
  intro hz
  simpa [hz] using sq q b

theorem mem_sites {N : ℕ} (l : List ℕ) (p : Place N l) : p ∈ sites N l := by
  induction l with
  | nil => exact mem_singleton_self ()
  | cons t l ih => exact mem_product.mpr ⟨ih p.1, mem_univ p.2⟩

theorem sites_map {N : ℕ} (l : List ℕ) :
    univ.map (position N l).toEmbedding = sites N l := by
  ext p
  exact ⟨fun _ => mem_sites l p, fun _ =>
    mem_map.mpr ⟨(position N l).symm p, mem_univ _, (position N l).apply_symm_apply p⟩⟩

theorem row_sq {N t : ℕ} {l : List ℕ} (v : Valid N) (f : Group N → Mask (labels N))
    (x : ℕ) (a : Draw N t l) : row v t l f x a * row v t l f x a = 1 := by
  unfold row
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ => (f j).sq _

theorem draws (N t : ℕ) (l : List ℕ) : Nonempty (Draw N t l) :=
  ⟨digitAt N t l ⟨0, by rw [radix_dyadic]; positivity⟩⟩

#check separate
#print axioms separate
#check mem_sites
#print axioms mem_sites
#check sites_map
#print axioms sites_map
#check row_sq
#print axioms row_sq
#check draws
#print axioms draws
end
end PartialComposition.Secret.Linear.ParityPrice
