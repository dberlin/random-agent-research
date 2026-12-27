module

public import RankProbe
public import RankSpecialize

@[expose] public section
noncomputable section
namespace PartitionRank.Probe
open Classical Finset MvPolynomial

variable {σ X J F : Type*} [Field F]

def liftPoly (p : MvPolynomial σ F) : RatFamily σ F :=
  algebraMap (MvPolynomial σ F) (RatFamily σ F) p

def indet (i : σ) : RatFamily σ F := liftPoly (MvPolynomial.X i)

def const (b : F) : RatFamily σ F := liftPoly (C b)

/-- Unit translations of individual indeterminates extend to the rational
function field. The inverse translates by minus one, in all characteristics. -/
theorem translation (i : σ) : ∃ φ : RatFamily σ F →+* RatFamily σ F,
    (∀ b : F, φ (const b) = const b) ∧
    ∀ j, φ (indet j) = indet j + if j = i then 1 else 0 := by
  let f (j : σ) : MvPolynomial σ F := MvPolynomial.X j + if j = i then 1 else 0
  let g (j : σ) : MvPolynomial σ F := MvPolynomial.X j - if j = i then 1 else 0
  have left : Function.LeftInverse (aeval g) (aeval f) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C b => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p j hp =>
      rw [map_mul,map_mul,hp,aeval_X]
      by_cases h : j = i <;> simp [f,g,h]
  let e := (algebraMap (MvPolynomial σ F) (RatFamily σ F)).comp
    (aeval (R := F) f).toRingHom
  have hinj : Function.Injective e := (IsFractionRing.injective _ _).comp left.injective
  refine ⟨IsFractionRing.lift hinj,?_,?_⟩
  · intro b
    simp [const,liftPoly,IsFractionRing.lift_algebraMap,e]
  · intro j
    by_cases h : j = i <;> simp [indet,liftPoly,IsFractionRing.lift_algebraMap,e,f,h]

abbrev Vars (k : ℕ) (J X : Type*) := Fin k × Option J × X

def center {k : ℕ} (i : Fin k) (x : X) : RatFamily (Vars k J X) F :=
  indet (i,none,x)

def column {k : ℕ} (i : Fin k) (j : J) (x : X) : RatFamily (Vars k J X) F :=
  indet (i,some j,x)

variable {k : ℕ} {Y : Type*} [Fintype J] [Fintype X] [Fintype Y]

/-- Each scalar equation uses a nonempty subset of the ordinary slots. `Y`
indexes its monomials; their letters may be repeated arbitrarily across
monomials and across different equations. -/
theorem affine_probes (s : J → Finset (Fin k)) (hs : ∀ j, (s j).Nonempty)
    (a : J → Y → F) (b : J → Y → Fin k → X) :
    ∃ (z : Fin k → X → RatFamily (Vars k J X) F) (v : Fin k → J → RatFamily (Vars k J X) F),
      (∀ i x, z i x = center i x + ∑ j, v i j * column i j x) ∧
      ∀ j, ∑ y, const (a j y) * ∏ i ∈ s j, z i (b j y i) = 0 := by
  let K := RatFamily (Vars k J X) F
  let last (j : J) := (s j).max' (hs j)
  have mem (j : J) : last j ∈ s j := max'_mem _ _
  let M (i : Fin k) (z : Fin k → X → K) (j : J) (x : X) :=
    if last j = i then ∑ y, if b j y i = x then
      const (a j y) * ∏ t ∈ (s j).erase i, z t (b j y t) else 0 else 0
  choose τ hC hX using fun (i : Fin k) (j : J) (x : X) =>
    translation (F := F) ((i,some j,x) : Vars k J X)
  have fixA : ∀ i j x t y, τ i j x (center t y) = center t y := by
    intro i j x t y
    simp [center,hX]
  have shift : ∀ i j x t l y, τ i j x (column t l y) =
      column t l y + if t = i ∧ l = j ∧ y = x then 1 else 0 := by
    intro i j x t l y
    simp [column,hX]
  have causal : ∀ i z w, (∀ t, t < i → z t = w t) → M i z = M i w := by
    intro i z w eq
    funext j x
    unfold M
    split
    next e =>
      apply sum_congr rfl
      intro y _
      split
      · congr 1
        apply prod_congr rfl
        intro t ht
        obtain ⟨hne,ht⟩ := mem_erase.mp ht
        have le : t ≤ i := e ▸ (show t ≤ last j from le_max' _ _ ht)
        rw [eq t (lt_of_le_of_ne le hne)]
      · rfl
    next => rfl
  have stable : ∀ i j x t z l y, τ i j x (M t z l y) = M t (fun u b => τ i j x (z u b)) l y := by
    intro i j x t z l y
    simp only [M,apply_ite (τ i j x),map_zero,map_sum,map_mul,map_prod,hC]
  obtain ⟨z,v,eq,sol⟩ := affine (center (F := F) (J := J)) column M τ fixA shift causal stable
  refine ⟨z,v,eq,?_⟩
  intro j
  have e := sol (last j) j
  simp only [dot,M,↓reduceIte,sum_mul,ite_mul,zero_mul] at e
  rw [sum_comm] at e
  rw [← e]
  apply sum_congr rfl
  intro y _
  rw [← mul_prod_erase _ _ (mem j)]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  ring

end PartitionRank.Probe
end
