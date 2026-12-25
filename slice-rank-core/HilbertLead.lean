import HilbertUpper

noncomputable section
namespace SliceCore.Block.Rectangular.HilbertSeries
open Classical Finset MvPolynomial

variable {V F : Type} [Fintype V] [Field F]

def score (w : V → ℕ) : (V →₀ ℕ) →+ ℕ where
  toFun a := ∑ v, w v * a v
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, sum_add_distrib]

def Drops (w : V → ℕ) (a b : V →₀ ℕ) := score w a < score w b

theorem Drops.wf (w : V → ℕ) : WellFounded (Drops w) := (measure (score w)).wf

theorem Drops.translate {w : V → ℕ} (x y z : V →₀ ℕ) (h : Drops w x y) :
    Drops w (x+z) (y+z) := by
  unfold Drops at *
  rw [map_add, map_add]
  exact Nat.add_lt_add_right h _

private theorem score_edge (w : V → ℕ) (e : Finset V) :
    score w (edgeExp e) = ∑ v ∈ e, w v := by
  rw [edgeExp, Finsupp.indicator_eq_sum_single e (fun _ => 1), map_sum]
  refine sum_congr rfl fun v _ => ?_
  simp [score, Finsupp.single_apply]

omit [Fintype V] in
private theorem edge_degree (e : Finset V) : (edgeExp e).degree = e.card := by
  rw [edgeExp, Finsupp.indicator_eq_sum_single e (fun _ => 1), map_sum]
  simp

theorem reduce_zero (I : Ideal (MvPolynomial V F)) (w : V → ℕ) {e : Finset V}
    (h : (∏ v ∈ e, X v) ∈ I) : Reduces I (Drops w) (edgeExp e) := by
  have hz : quotientMonomial I (edgeExp e) = 0 := by
    rw [quotientMonomial, edge_monomial, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact h
  rw [Reduces, hz]
  exact Submodule.zero_mem _

/-- A strict weight drop suffices. No tie breaking or term order on the
variables within a gadget is needed. -/
theorem reduce_pair (I : Ideal (MvPolynomial V F)) (w : V → ℕ) {e f : Finset V}
    (eq : e.card = f.card) (lt : ∑ v ∈ f, w v < ∑ v ∈ e, w v)
    (h : (∏ v ∈ e, X v) + (∏ v ∈ f, X v) ∈ I) : Reduces I (Drops w) (edgeExp e) := by
  have zero : quotientMonomial I (edgeExp e) + quotientMonomial I (edgeExp f) = 0 := by
    rw [quotientMonomial, quotientMonomial, edge_monomial, edge_monomial, ← map_add,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h
  rw [Reduces, eq_neg_of_add_eq_zero_left zero]
  apply Submodule.neg_mem
  exact Submodule.subset_span ⟨edgeExp f, ⟨by rw [edge_degree,edge_degree,eq],
    by rwa [Drops,score_edge,score_edge]⟩,rfl⟩

/-- An unreduced support misses a variable of every reducible squarefree term. -/
theorem missing {I : Ideal (MvPolynomial V F)} {w : V → ℕ} {a : V →₀ ℕ}
    (stuck : ¬ Reduces I (Drops w) a) {e : Finset V}
    (red : Reduces I (Drops w) (edgeExp e)) : ∃ v ∈ e, v ∈ a.supportᶜ := by
  by_contra! h
  apply stuck
  exact red.of_dvd Drops.translate ((edgeExp_le_iff e a).mpr fun v hv => by simpa using h v hv)

variable {A : Type} [Fintype A]

def vertices (u : A → V) := univ.image u

omit [Fintype V] in
theorem vertex_prod {u : A → V} (inj : Function.Injective u) :
    (∏ v ∈ vertices u, (X v : MvPolynomial V F)) = ∏ i, X (u i) :=
  prod_image inj.injOn

theorem missing_point {I : Ideal (MvPolynomial V F)} {w : V → ℕ} {a : V →₀ ℕ}
    (stuck : ¬ Reduces I (Drops w) a) {u : A → V} (inj : Function.Injective u)
    (row : (∏ i, X (u i)) ∈ I) : ∃ i, u i ∈ a.supportᶜ := by
  obtain ⟨v,hv,h⟩ := missing stuck (reduce_zero I w (e := vertices u) (by rwa [vertex_prod inj]))
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact ⟨i,h⟩

theorem missing_pair {I : Ideal (MvPolynomial V F)} {w : V → ℕ} {a : V →₀ ℕ}
    (stuck : ¬ Reduces I (Drops w) a) {u v : A → V}
    (iu : Function.Injective u) (iv : Function.Injective v)
    (lt : ∑ i, w (v i) < ∑ i, w (u i))
    (row : (∏ i, X (u i)) + (∏ i, X (v i)) ∈ I) : ∃ i, u i ∈ a.supportᶜ := by
  have eq : (vertices u).card = (vertices v).card := by
    rw [vertices, vertices, card_image_of_injective _ iu, card_image_of_injective _ iv]
  have less : ∑ x ∈ vertices v, w x < ∑ x ∈ vertices u, w x := by
    rwa [vertices, vertices, sum_image iv.injOn, sum_image iu.injOn]
  obtain ⟨x,hx,h⟩ := missing stuck (reduce_pair I w eq less (by
    rwa [vertex_prod iu, vertex_prod iv]))
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ⟨i,h⟩

#check missing_pair
#print axioms missing_pair
#check reduce_pair
#print axioms reduce_pair
#check reduce_zero
#print axioms reduce_zero
end SliceCore.Block.Rectangular.HilbertSeries
