module
public import WeightedAgreement
public import WeightedLift
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Prod
@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical
variable {N l t p r u : ℕ} {J : Fin N → Type}

namespace Groups

def place (G : Groups N t r p l) : Fin l × Fin t ↪ Fin N :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb G.fit)

theorem place_le (G : Groups N t r p l) (i : Fin l) (j : Fin t) :
    G.place (i,j) ≤ G.endpoint i := by
  change j.val + t * i.val ≤ (i.val+1)*t-1
  rw [Nat.succ_mul, Nat.mul_comm t i.val]; omega
end Groups

variable (e : Fin l × Fin t ↪ Fin N)

/-- Put a dependent family of whole blocks in its prescribed physical slots. -/
def placeBlocks (base : Blocks J)
    (x : Blocks (fun i => (j : Fin t) × J (e (i,j)))) : Blocks J := fun k =>
  if h : ∃ a, e a = k then
    h.choose_spec ▸ (fun j : J (e h.choose) => x h.choose.1 ⟨h.choose.2,j⟩)
  else base k

theorem place_at (base : Blocks J) (x : Blocks (fun i => (j : Fin t) × J (e (i,j))))
    (i : Fin l) (j : Fin t) :
    placeBlocks e base x (e (i,j)) = fun a => x i ⟨j,a⟩ := by
  have h : ∃ a, e a = e (i,j) := ⟨_,rfl⟩
  rw [placeBlocks, dite_eq_left h]
  have aux (z : Fin l × Fin t) (hz : e z = e (i,j)) :
      (hz ▸ (fun a : J (e z) => x z.1 ⟨z.2,a⟩) : Cube (J (e (i,j)))) = fun a => x i ⟨j,a⟩ := by
    obtain rfl : z = (i,j) := e.injective hz
    rfl
  exact aux h.choose h.choose_spec

theorem place_degree (base : Blocks J) {d : ℕ} {q : Blocks J → ℝ}
    (h : Deg (blocks J).coord d q) :
    Deg (blocks (fun i => (j : Fin t) × J (e (i,j)))).coord d (fun x => q (placeBlocks e base x)) := by
  have a := h.subst (a:=1) (y:=(blocks (fun i => (j : Fin t) × J (e (i,j)))).coord)
    (placeBlocks e base) (by
      rintro ⟨k,b⟩
      by_cases v : ∃ z, e z = k
      · obtain ⟨⟨i,j⟩,rfl⟩ := v
        simp only [Bits.coord, blocks, bit, place_at]
        exact Deg.var (x:=(blocks (fun i => (j : Fin t) × J (e (i,j)))).coord) ⟨i,j,b⟩
      · simp only [Bits.coord, blocks, bit, placeBlocks, dite_eq_right v]; exact Deg.constant _)
  rwa [mul_one] at a

/-- The ungrouped coordinates are disjoint from every full group. -/
theorem filler (fit : l*t+u ≤ N) :
    ∃ B : Finset (Fin N), B.card = u ∧ ∀ z, e z ∉ B := by
  have c : u ≤ (univ \ univ.image e).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ e.injective]
    simp only [card_univ, Fintype.card_fin, Fintype.card_prod]; omega
  obtain ⟨B,h,b⟩ := exists_subset_card_eq c
  exact ⟨B,b,fun z a => (mem_sdiff.mp (h a)).2 (mem_image_of_mem _ (mem_univ z))⟩

variable [Nonempty (Fin t)] (g : ∀ i, Promise (Cube (J i)))

def grouped (i : Fin l) := agreement (fun j : Fin t => g (e (i,j)))

theorem place_complete (B : Finset (Fin N)) (away : ∀ z, e z ∉ B)
    (base : Blocks J) (legal : ∀ k, g k (base k) = some (decide (k ∈ B)))
    (x : Blocks (fun i => (j : Fin t) × J (e (i,j)))) (s : Cube (Fin l))
    (h : complete (grouped e g) x s) :
    ∃ z, complete g (placeBlocks e base x) z ∧ (sites z).card = (sites s).card*t+B.card := by
  let A := ((sites s) ×ˢ (univ : Finset (Fin t))).image e
  have dis : Disjoint A B := by
    rw [disjoint_left]; intro k hk
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk; exact away a
  let z := (sitesEquiv N).symm (A ∪ B)
  have ez : sites z = A ∪ B := (sitesEquiv N).apply_symm_apply _
  refine ⟨z,?_,?_⟩
  · intro k
    have yes : z k = true ↔ k ∈ A ∪ B := by rw [← ez]; simp [sites]
    by_cases v : ∃ a, e a = k
    · obtain ⟨⟨i,j⟩,rfl⟩ := v
      have eq : z (e (i,j)) = s i := by
        apply Bool.eq_iff_iff.mpr; rw [yes]
        simp [A, away, e.injective.eq_iff, sites]
      rw [eq, place_at]; exact (agreement_eq_some_iff.mp (h i)) j
    · have out : k ∉ A := fun a => v (let ⟨i,_,r⟩ := mem_image.mp a; ⟨i,r⟩)
      have eq : z k = decide (k ∈ B) := Bool.eq_iff_iff.mpr (by simp [yes,out])
      rw [eq, placeBlocks, dite_eq_right v, legal]
  · rw [ez, card_union_of_disjoint dis]
    unfold A; rw [card_image_of_injective _ e.injective, card_product, card_univ, Fintype.card_fin]

#check place_degree
#print axioms place_degree
#check place_complete
#print axioms place_complete
end PartialComposition.Weighted
