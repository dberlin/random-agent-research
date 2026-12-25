module
public import WeightedGlobal
public import WeightedOutput
public import WeightedParity

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical
variable {n : ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)]

/-- Disagreement vectors alone suffice; symmetry is not used in this step. -/
theorem HasWitness.upper {f : Promise (Cube (Fin n))} (g : ∀ i, Promise (Cube (J i)))
    (pos : ∀ i, 0 < bdeg (g i)) {B : ℝ} (nn : 0 ≤ B)
    (h : HasWitness (fun i => (bdeg (g i) : ℝ)) {x | f x = some false} {y | f y = some true} B) :
    (degree (blocks J) (wildcard f g) : ℝ) ≤ 56700*B := by
  choose P hp using fun i => optimal (ordinary _) (g i)
  let t (x : Blocks J) (i : Fin n) := P i (x i)
  have unit (x : Blocks J) (i) : |t x i| ≤ 1 := (hp i).2.1 _
  have deg (i : Fin n) : Deg (blocks J).coord (bdeg (g i)) (fun x => t x i) := by
    have d := (hp i).1.subst (y:=(blocks J).coord) (fun x => x i) (a:=1)
      (fun j => Deg.var (x:=(blocks J).coord) (Sigma.mk i j))
    rwa [mul_one] at d
  have diff := h.wildcard_difference (fun i => Nat.cast_nonneg _) g t unit
    (fun x i => (hp i).2.2 (x i))
  obtain ⟨d,p,cost,budget,bound,margin⟩ := diff.polynomial pos (by positivity) unit
  have hd : degree (blocks J) (wildcard f g) ≤ d := minimum (p:=p)
    ⟨budget.toDeg deg, bound, fun x b hx => (by norm_num : (1:ℝ)/3 ≤ 3/5).trans (margin x b hx)⟩
  exact (Nat.cast_le.mpr hd).trans (cost.trans_eq (by ring))

def upperPrice : ℝ := 56700 * 153600

/-- The maximum over actual two-layer restrictions lies below ordinary degree,
which lies below wildcard degree. Both endpoints are controlled by the same formula. -/
theorem composition_bounds {f : Promise (Cube (Fin n))} (layer : Layered f)
    (g : ∀ i, Promise (Cube (J i))) (pos : ∀ i, 0 < bdeg (g i))
    (order : Antitone (fun i => bdeg (g i))) :
    formula f (fun i => bdeg (g i)) ≤ lowerPrice * pairDegree f g ∧
    pairDegree f g ≤ degree (blocks J) (composition f g) ∧
    degree (blocks J) (composition f g) ≤ degree (blocks J) (wildcard f g) ∧
    (degree (blocks J) (wildcard f g) : ℝ) ≤ upperPrice * formula f (fun i => bdeg (g i)) := by
  refine ⟨formula_le_pair f g pos order, pairDegree_le f g,
    degree_mono (blocks J) (composition_le_wildcard f g), ?_⟩
  have h := formula_witness layer _ order
  exact (h.upper g pos (mul_nonneg (by norm_num) (formula_nonneg _ _))).trans_eq (mul_assoc _ _ _).symm

/-- The least degree with a global cube bound, charging variable i its own cost. -/
def outerApprox (w : Fin n → ℕ) (f : Promise (Cube (Fin n))) : Set ℕ :=
  {d | ∃ p, Budget w bit d p ∧ (∀ z, |p z| ≤ 1) ∧ ∀ z b, f z = some b → 1/3 ≤ sgn b * p z}

-- Concrete parity blocks have decidable equality, whereas the abstract
-- composition lemma enumerates each cube classically.
private theorem parity_bounds (w : Fin n → ℕ) (pos : ∀ i, 0 < w i)
    (f : Promise (Cube (Fin n))) {F : Fintype (Blocks (fun i => Fin (w i)))}
    {p q : ℕ} (low : formula f w ≤ lowerPrice * p)
    (restr : p ≤ @degree _ _ _ F (blocks (fun i => Fin (w i)))
      (composition f (fun i => parity (w i))))
    (mono : @degree _ _ _ F (blocks (fun i => Fin (w i)))
      (composition f (fun i => parity (w i))) ≤ q)
    (high : (q : ℝ) ≤ upperPrice * formula f w) :
    ∃ d, IsLeast (outerApprox w f) d ∧ formula f w ≤ lowerPrice * d ∧
      (d : ℝ) ≤ upperPrice * formula f w := by
  rw [Subsingleton.elim F (inferInstance : Fintype (Blocks (fun i => Fin (w i))))] at restr mono
  refine ⟨_, ⟨(parity_degree_iff w pos f _).mp le_rfl,
    fun d hd => (parity_degree_iff w pos f d).mpr hd⟩,
    low.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr restr) ?_),
    (Nat.cast_le.mpr mono).trans high⟩
  unfold lowerPrice incidencePrice
  positivity

/-- Theorem 1′. All three comparisons refer to the same original promise and
actual block costs, including the no-opposite-pair case. -/
theorem weighted_composition {f : Promise (Cube (Fin n))} (layer : Layered f)
    (g : ∀ i, Promise (Cube (J i))) (both : ∀ i, Unbounded.Nonconstant (g i))
    (order : Antitone (fun i => bdeg (g i))) :
    let w := fun i => bdeg (g i)
    formula f w ≤ lowerPrice * pairDegree f g ∧
    pairDegree f g ≤ degree (blocks J) (composition f g) ∧
    degree (blocks J) (composition f g) ≤ degree (blocks J) (wildcard f g) ∧
    (degree (blocks J) (wildcard f g) : ℝ) ≤ upperPrice * formula f w ∧
    ∃ d, IsLeast (outerApprox w f) d ∧ formula f w ≤ lowerPrice * d ∧
      (d : ℝ) ≤ upperPrice * formula f w := by
  intro w
  have pos (i : Fin n) : 0 < w i := Unbounded.bdeg_pos (both i)
  obtain ⟨lo,pair,ext,hi⟩ := composition_bounds layer g pos order
  refine ⟨lo,pair,ext,hi,?_⟩
  let G (i : Fin n) := parity (w i)
  have same : (fun i => bdeg (G i)) = w := funext fun i => bdeg_parity (w i)
  have gp (i : Fin n) : 0 < bdeg (G i) := (congrFun same i).symm ▸ pos i
  have cmp := composition_bounds layer G gp (by rw [same]; exact order)
  rw [same] at cmp
  obtain ⟨low,restr,mono,high⟩ := cmp
  exact parity_bounds w pos f low restr mono high

#check HasWitness.upper
#print axioms HasWitness.upper
#check composition_bounds
#print axioms composition_bounds
#check weighted_composition
#print axioms weighted_composition
end PartialComposition.Weighted
