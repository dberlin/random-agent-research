module

public import RankReleaseCenter
public import RankReleaseForms

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart Cube GraphWitness MvPolynomial

variable {k : ℕ} {E J X F : Type*} [Field F] [Fintype X] [Fintype J]
  {l r : E → Axis k} {D : Finset X} {i : Fin k} {S : System k J X F}

abbrev Focus (S : System k J X F) (s : Finset (Fin k)) := ∀ j, S.s j ⊆ s

namespace Site
variable (G : Site S l r D i)

abbrev Rest := {j : S.Index // i ∉ j.val.2}

def next : System k (Rest (S := S) (i := i)) X F where
  s j := (S.refineAt G.a).s j.val
  nonempty j := (S.refineAt G.a).nonempty j.val
  a j := (S.refineAt G.a).a j.val

omit [Field F] [Fintype X] in
theorem small : Fintype.card (Rest (S := S) (i := i)) ≤ Fintype.card J * 2^k :=
  (Fintype.card_le_of_injective _ Subtype.val_injective).trans S.count_index

theorem focus {s : Finset (Fin k)} (h : Focus S (insert i s)) : Focus G.next s := by
  intro j t ht
  exact (mem_insert.mp (h _ (j.val.property.1 ht))).resolve_left
    (fun e => j.property (e ▸ (show t ∈ j.val.val.2 from ht)))

def blend (s : Finset (Fin k)) (z : Fin k → X → F) (t : Finset (↥s)) (u : F) (j : Fin k) (x : X) :=
  (if h : j ∈ s then if (⟨j,h⟩ : ↥s) ∈ t then u else 0 else 0) * z j x + G.a j x

theorem solves {s : Finset (Fin k)} (hi : i ∉ s) {z : Fin k → X → F}
    (sol : G.next.Solves (RingHom.id F) z) (t : Finset (↥s)) (u : F) :
    S.Solves (RingHom.id F) (G.blend s z t u) := by
  let y := Function.update z i 0
  have h : (S.refineAt G.a).Solves (RingHom.id F) y := by
    intro j
    by_cases e : i ∈ j.val.2
    · apply sum_eq_zero; intro a _
      rw [prod_eq_zero (show i ∈ (S.refineAt G.a).s j from e) (by simp [y]),mul_zero]
    · refine Eq.trans ?_ (sol ⟨j,e⟩)
      apply sum_congr rfl
      intro a _; congr 1
      apply prod_congr rfl
      intro l hl
      rw [show y l = z l from Function.update_of_ne (show l ≠ i by rintro rfl; contradiction) _ _]
  let c (j : Fin k) := if h : j ∈ s then if (⟨j,h⟩ : ↥s) ∈ t then u else 0 else 0
  have eq : G.blend s z t u = fun j x => c j * y j x + G.a j x := by
    funext j x
    by_cases h : j = i <;> simp [blend,c,y,h,hi]
  rw [eq]; exact S.refined G.sol h c

theorem enlarged {B : Box k X} (hb : Admissible l r B) (fr : Free G.L B) :
    Admissible l r (fun j => G.A j ∪ B j) ∧ Free D (fun j => G.A j ∪ B j) := by
  refine ⟨adjoin_fresh G.adm hb G.old fr,?_⟩
  rintro j x (a|a)
  · exact G.fresh j x a
  · exact fun h => fr j x a (G.keep h)

theorem supported {B : Box k X} {z : Fin k → X → F} (hz : System.Supported (B ∘ some) z)
    (s : Finset (Fin k)) (t : Finset (↥s)) (u : F) :
    System.Supported (fun j => G.A (some j) ∪ B (some j)) (G.blend s z t u) := by
  intro j x hx
  rw [blend,hz j x (fun h => hx (Or.inr h)),G.supp j x (fun h => hx (Or.inl h)),mul_zero,add_zero]

def matrix (s : Finset (Fin k)) : Matrix J X (RingOf s X F) := Matrix.of (S.M C (affine s G.a) i)

theorem invertible (s : Finset (Fin k)) : eval 0 (G.p.mat (G.matrix s)).det ≠ 0 := by
  have h : (eval (0 : (↥s × X) → F)).comp MvPolynomial.C = RingHom.id F := by ext; simp
  have e : (fun j x => eval 0 (affine s G.a j x)) = G.a := by
    ext j x; by_cases hj : j ∈ s <;> simp [affine,hj]
  change eval 0 (G.p.mat (S.M C (affine s G.a) i)).det ≠ 0
  rw [Block.natural_mat]
  simp only [S.natural,h,e]
  exact G.unit

end Site

omit [Fintype J] in
theorem substitute {z : Fin k → X → F} (sol : S.Solves (RingHom.id F) z)
    (last : ∀ j, i ∈ S.s j → S.last j = i) (w : X → F)
    (ker : Output.applyRow (S.M (RingHom.id F) z i) w = 0) :
    S.Solves (RingHom.id F) (Function.update z i w) := by
  intro j
  by_cases h : i ∈ S.s j
  · rw [← S.linearize _ _ _ i h,Function.update_self]
    have e := congrFun ker j
    simp only [Output.applyRow,System.M,last j h,↓reduceIte] at e
    refine Eq.trans ?_ e
    apply sum_congr rfl; intro x _; congr 1
    apply sum_congr rfl; intro y _; split
    · congr 1; exact prod_congr rfl fun t ht => by rw [Function.update_of_ne (mem_erase.mp ht).1]
    · rfl
  · refine Eq.trans ?_ (sol j)
    apply sum_congr rfl; intro y _; congr 1
    exact prod_congr rfl fun t ht => by rw [Function.update_of_ne (show t ≠ i by rintro rfl; contradiction)]

end PartitionRank.Release
end
