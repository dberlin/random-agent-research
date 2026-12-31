module

public import DenseHCFactor
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sigma

@[expose] public section

namespace DenseHC.Factor

open Finset
open scoped Classical

abbrev Cube (A : Type) := A → Bool

variable {A I B : Type}

/-- Ternary sum over the binary field, in the input representation of `Distinct`. -/
def tern (x y z : Cube A) : Cube A := fun a => (x a ^^ y a) ^^ z a

/-- Closure under the ternary sum characterizes affine subsets (also allowing ∅). -/
def Flat (S : Finset (Cube A)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, tern x y z ∈ S

namespace Flat

abbrev Lists (I B : Type) := Cube (I × B)

def row (x : Lists I B) (i : I) : Cube B := fun b => x (i,b)

noncomputable def put (x : Lists I B) (i : I) (v : Cube B) : Lists I B :=
  fun p => if p.1 = i then v p.2 else x p

theorem put_self (x : Lists I B) (i : I) (v : Cube B) : row (put x i v) i = v := by
  funext b; simp [row, put]

theorem put_other (x : Lists I B) {i j : I} (h : j ≠ i) (v : Cube B) :
    row (put x i v) j = row x j := by
  funext b; simp [row, put, h]

theorem tern_cancel (x y : Cube A) : tern x x y = y := by
  funext a
  unfold tern
  cases x a <;> cases y a <;> rfl

theorem tern_cancel' (x y : Cube A) : tern y x x = y := by
  funext a
  unfold tern
  cases x a <;> cases y a <;> rfl

theorem tern_row (x y z : Lists I B) (i : I) :
    row (tern x y z) i = tern (row x i) (row y i) (row z i) := rfl

theorem tern_inj (y z : Cube A) : Function.Injective (fun x => tern x y z) := by
  intro x w h
  funext a
  have hx := congrFun h a
  change ((x a ^^ y a) ^^ z a) = ((w a ^^ y a) ^^ z a) at hx
  cases h₁ : x a <;> cases h₂ : w a <;> cases h₃ : y a <;> cases h₄ : z a <;>
    simp [h₁, h₂, h₃, h₄] at hx ⊢

variable [Fintype B]

noncomputable def ways (S : Finset (Lists I B)) (x : Lists I B) (i : I) : Finset (Cube B) :=
  univ.filter fun v => put x i v ∈ S

def Separate (J : Finset I) (S : Finset (Lists I B)) : Prop :=
  ∀ x ∈ S, Set.InjOn (row x) (J : Set I)

theorem disjoint_ways {J : Finset I} {S : Finset (Lists I B)} (hf : Flat S)
    (hs : Separate J S) {x : Lists I B} (hx : x ∈ S) :
    Set.PairwiseDisjoint (J : Set I) (ways S x) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  have h := hf _ (mem_filter.mp hvi).2 x hx _ (mem_filter.mp hvj).2
  apply hij
  apply hs _ h hi hj
  rw [tern_row, tern_row, put_self, put_self, put_other _ hij, put_other _ hij.symm,
    tern_cancel, tern_cancel']

theorem small_row {J : Finset I} {S : Finset (Lists I B)} (hf : Flat S)
    (hs : Separate J S) {x : Lists I B} (hx : x ∈ S) (hj : J.Nonempty) :
    ∃ i ∈ J, (ways S x i).card * J.card ≤ 2 ^ Fintype.card B := by
  obtain ⟨i, hi, hm⟩ := exists_min_image J (fun j => (ways S x j).card) hj
  refine ⟨i, hi, ?_⟩
  calc
    _ = ∑ _j ∈ J, (ways S x i).card := by simp [mul_comm]
    _ ≤ ∑ j ∈ J, (ways S x j).card := sum_le_sum hm
    _ = (J.biUnion (ways S x)).card := (card_biUnion (disjoint_ways hf hs hx)).symm
    _ ≤ Fintype.card (Cube B) := card_le_univ _
    _ = _ := by simp [Cube]

noncomputable def clear (i : I) (x : Lists I B) := put x i (fun _ => false)

omit [Fintype B] in
theorem clear_flat {S : Finset (Lists I B)} (hf : Flat S) (i : I) :
    Flat (S.image (clear i)) := by
  intro x hx y hy z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨_, hf _ ha _ hb _ hc, ?_⟩
  funext p
  by_cases h : p.1 = i <;> simp [clear, put, tern, h]

theorem clear_card {S : Finset (Lists I B)} (hf : Flat S)
    {x : Lists I B} (hx : x ∈ S) (i : I) :
    S.card ≤ (S.image (clear i)).card * (ways S x i).card := by
  let T := S.image (clear i)
  have lift : ∀ t : Lists I B, ∃ y : Lists I B, t ∈ T → y ∈ S ∧ clear i y = t := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨y, hy, he⟩ := mem_image.mp ht
      exact ⟨y, fun _ => ⟨hy, he⟩⟩
    · exact ⟨x, fun h => False.elim (ht h)⟩
  choose rep hr using lift
  let code := fun y => (clear i y, tern (row y i) (row (rep (clear i y)) i) (row x i))
  rw [← card_product]
  apply card_le_card_of_injOn code
  · intro y hy
    have ht : clear i y ∈ T := mem_image_of_mem _ hy
    obtain ⟨ha, he⟩ := hr _ ht
    refine mem_product.mpr ⟨ht, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have eq : put x i (code y).2 = tern y (rep (clear i y)) x := by
      funext p
      obtain ⟨j,b⟩ := p
      by_cases h : j = i
      · subst j; simp [put, code, row, tern]
      · have e : rep (clear i y) (j,b) = y (j,b) := by
          simpa only [clear,put,ite_eq_right h] using congrFun he (j,b)
        change (if j = i then (code y).2 b else x (j,b)) =
          ((y (j,b) ^^ rep (clear i y) (j,b)) ^^ x (j,b))
        rw [ite_eq_right h, e]
        exact (congrFun (tern_cancel y x) (j,b)).symm
    rw [eq]
    exact hf _ hy _ ha _ hx
  · intro a _ b _ h
    have he : clear i a = clear i b := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    change tern (row a i) (row (rep (clear i a)) i) (row x i) =
      tern (row b i) (row (rep (clear i b)) i) (row x i) at hv
    rw [he] at hv
    have hrw := tern_inj _ _ hv
    funext ⟨j,d⟩
    by_cases hj : j = i
    · subst j; exact congrFun hrw d
    · simpa [clear, put, hj] using congrFun he (j,d)

end Flat
end DenseHC.Factor
