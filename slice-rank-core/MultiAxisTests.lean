module

public import MultiAxisTestsCurve

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Module Finset

variable {F A N : Type} [Field F] {X : A → Type} {d m : ℕ}

private theorem zero_coeff (G : Generator X F) : ∃ u : G.Coeff, ∀ z, G.term u z = 0 := by
  cases G with
  | fixed g => exact ⟨(0 : F),fun _ => zero_mul _⟩
  | free a g => exact ⟨fun _ => (0 : F),fun _ => zero_mul _⟩

private theorem add_coeff (G : Generator X F) (u v : G.Coeff) :
    ∃ w : G.Coeff, ∀ z, G.term w z = G.term u z + G.term v z := by
  cases G with
  | fixed g => exact ⟨u+v,fun _ => add_mul _ _ _⟩
  | free a g => exact ⟨fun i => u i + v i,fun _ => add_mul _ _ _⟩

private theorem smul_coeff (G : Generator X F) (r : F) (u : G.Coeff) :
    ∃ w : G.Coeff, ∀ z, G.term w z = r * G.term u z := by
  cases G with
  | fixed g => exact ⟨r*u,fun _ => mul_assoc _ _ _⟩
  | free a g => exact ⟨fun i => r * u i,fun _ => mul_assoc _ _ _⟩

/-- Sum of `d` generator spaces (each fixed or with one free axis) and a
further line. Take `extra = 0` to omit the line. -/
def space (G : Fin d → Generator X F) (extra : Point X → F) : Submodule F (Point X → F) where
  carrier := {T | ∃ (u : ∀ j, (G j).Coeff) (c : F), ∀ z,
    T z = c * extra z + ∑ j, (G j).term (u j) z}
  zero_mem' := by
    choose u hu using fun j => zero_coeff (G j)
    exact ⟨u,0,fun z => by simp [hu]⟩
  add_mem' := by
    rintro _ _ ⟨u,c,h⟩ ⟨v,r,g⟩
    choose w hw using fun j => add_coeff (G j) (u j) (v j)
    refine ⟨w,c+r,fun z => ?_⟩
    simp only [Pi.add_apply, h, g, hw, sum_add_distrib, add_mul]
    ring
  smul_mem' := by
    rintro r _ ⟨u,c,h⟩
    choose w hw using fun j => smul_coeff (G j) r (u j)
    exact ⟨w,r*c,fun z => by simp [h,hw,mul_add,mul_sum,mul_assoc]⟩

variable [Fintype A] [∀ a, Fintype (X a)]

/-- Density holds for the explicit polynomial parametrization, for every
independent family in the sum, and for any larger core as well. -/
theorem tucker_density [Infinite F] [Fintype N] (B : N → Point X → F)
    (ind : LinearIndependent F B) (sparse : Sparse B d) (dm : d ≤ m) (pos : 0 < m)
    (p : MvPolynomial N F) (hp : p ≠ 0) :
    ∃ (c : Cube A m → F) (U : Param X (Fin m) → F),
      MvPolynomial.eval (fun n => pair (tucker c U) (B n)) p ≠ 0 := by
  obtain ⟨x,c,onto⟩ := tangent_onto B ind sparse dm pos
  by_contra! bad
  apply hp
  apply jet_density p (fun n => ∑ y, c y * pair (entry x (low y)) (B n))
  intro v
  obtain ⟨r,hr⟩ := onto v
  refine ⟨fun t n => pair (tucker (coreCurve c r t) (deform x r t)) (B n),
    fun n => ?_, fun t => bad _ _⟩
  rw [← hr n]
  exact tucker_jet B x c r n

/-- Lemma 20. Genuine singleton flattening ranks, for any finite axes and
possibly unequal side lengths, with the cap `max 1 d` also when `d = 0`. -/
theorem density [Infinite F] (G : Fin d → Generator X F) (extra : Point X → F)
    (b : Basis N F (space G extra)) (p : MvPolynomial N F) (hp : p ≠ 0) :
    ∃ T : Point X → F, (∀ a, (flatten T a).rank ≤ max 1 d) ∧
      MvPolynomial.eval (fun n => pair T (b n).val) p ≠ 0 := by
  have := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite N
  let B := fun n => (b n).val
  have ind : LinearIndependent F B := b.linearIndependent.map' (space G extra).subtype
    (LinearMap.ker_eq_bot.mpr (space G extra).subtype_injective)
  have sparse : Sparse B d := ⟨G,extra,fun n => (b n).property⟩
  obtain ⟨c,U,h⟩ := tucker_density B ind sparse (le_max_right 1 d) (by omega) p hp
  exact ⟨tucker c U, tucker_rank c U, h⟩

private theorem realize_values {I : Type} [Fintype I] (B : I → Point X → F)
    (ind : LinearIndependent F B) (v : I → F) : ∃ T, ∀ i, pair T (B i) = v i := by
  let L : Point X → Dual F (I → F) := fun z =>
    ∑ i, B i z • (LinearMap.proj i : Dual F (I → F))
  have app (z) (u : I → F) : L z u = ∑ i, B i z * u i := by simp [L, LinearMap.sum_apply]
  have det (u : I → F) (hu : ∀ z, L z u = 0) : u = 0 := by
    apply funext
    apply Fintype.linearIndependent_iff.mp ind u
    funext z
    simpa [app, Finset.sum_apply, mul_comm] using hu z
  obtain ⟨T,hT⟩ := transpose_onto L det v
  exact ⟨T,fun i => by simpa [app, Pi.single_apply, pair] using hT i⟩

/-- An obstruction on an independent subfamily gives an obstruction in
the coordinates of any basis of the whole sum. -/
private theorem lift_obstruction [Infinite F] {I : Type} [Fintype I]
    {S : Submodule F (Point X → F)} (b : Basis N F S)
    (B : I → Point X → F) (mem : ∀ i, B i ∈ S) (ind : LinearIndependent F B)
    (p : MvPolynomial I F) (hp : p ≠ 0) :
    ∃ q : MvPolynomial N F, q ≠ 0 ∧ ∀ T : Point X → F,
      MvPolynomial.eval (fun n => pair T (b n).val) q = MvPolynomial.eval (fun i => pair T (B i)) p := by
  have := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite N
  let u := fun i => (⟨B i,mem i⟩ : S)
  let g (i : I) : MvPolynomial N F := ∑ n, MvPolynomial.C (b.repr (u i) n) * MvPolynomial.X n
  let f := MvPolynomial.eval₂Hom MvPolynomial.C g
  have eval (T : Point X → F) (i : I) :
      MvPolynomial.eval (fun n => pair T (b n).val) (g i) = pair T (B i) := by
    let l : Dual F S := {
      toFun t := pair T t.val
      map_add' v w := by simp [pair, mul_add, sum_add_distrib]
      map_smul' c v := by simp [pair, mul_sum, mul_left_comm] }
    have e := congrArg l (b.sum_repr (u i))
    simp only [map_sum, map_smul, smul_eq_mul] at e
    simp only [g, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact e
  have eq (T : Point X → F) : MvPolynomial.eval (fun n => pair T (b n).val) (f p) =
      MvPolynomial.eval (fun i => pair T (B i)) p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => simp [f]
    | add p q h k => rw [map_add, map_add, h, k, map_add]
    | mul_X p i h =>
      rw [map_mul, map_mul, h, map_mul, MvPolynomial.eval_X]
      rw [show f (MvPolynomial.X i) = g i by simp [f], eval]
  refine ⟨f p, fun zero => hp ?_, eq⟩
  apply MvPolynomial.funext
  intro v
  obtain ⟨T,hT⟩ := realize_values B ind v
  have e := eq T
  rw [zero, map_zero, funext hT] at e
  rw [map_zero]
  exact e.symm

/-- The cap is optimal on an actual sum of the stipulated form. For any
choice of basis a nonzero relation already follows from one smaller cut. -/
theorem sharpness (F : Type) [Field F] [Infinite F] (a b : A) (ne : b ≠ a) (d : ℕ) :
    ∃ (G : Fin d → Generator (fun _ : A => Fin d) F) (extra : (A → Fin d) → F),
      ∀ {J : Type} (e : Basis J F (space G extra)), ∃ p : MvPolynomial J F, p ≠ 0 ∧
        ∀ T : (A → Fin d) → F, (flatten T a).rank < d →
          MvPolynomial.eval (fun i => pair T (e i).val) p = 0 := by
  obtain ⟨B,ind,⟨G,extra,mem⟩,p,hp,h⟩ := sharp F a b ne d
  refine ⟨G,extra,fun {J} e => ?_⟩
  obtain ⟨q,hq,eq⟩ := lift_obstruction e B mem ind p hp
  exact ⟨q,hq,fun T ht => (eq T).trans (h T ht)⟩

#check sharpness
#print axioms sharpness
#check tucker_density
#print axioms tucker_density
#check density
#print axioms density
end SliceCore.Block.MultiAxis
