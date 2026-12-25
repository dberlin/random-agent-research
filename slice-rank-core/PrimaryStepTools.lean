module

public import PrimarySector

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.PrimaryBuild
open Classical Finset

variable {I F K L P : Type} {X : I → Type} {A : Finset I} {n : ℕ}
  [Field F] [Fintype I] [Fintype K] [Fintype L]
  {c : K → Cut I} {b : L → Cut I} {g : K → (∀ i, X i) → F} {h : L → (∀ i, X i) → F}
  {f f' : (∀ i, X i) → F}

def Gen (c : K → Cut I) (g : K → (∀ i, X i) → F) (f : (∀ i, X i) → F) :=
  ∃ u, Free c u ∧ f = eval g u

theorem Gen.single (k : K) (d : Dep (c k).rest f) : Gen c g (fun x => g k x * f x) := by
  refine ⟨fun j => if j = k then f else 0,fun j => ?_,?_⟩
  · by_cases hj : j = k
    · subst j; simpa using d
    · simp only [ite_eq_right hj]; exact fun _ _ _ => rfl
  · funext x
    simp [eval,ite_apply,mul_ite]

theorem Gen.add (u : Gen c g f) (v : Gen c g f') : Gen c g (f + f') := by
  obtain ⟨u,du,rfl⟩ := u
  obtain ⟨v,dv,rfl⟩ := v
  refine ⟨u + v,fun k x y e => ?_,?_⟩
  · simp only [Pi.add_apply,du k x y e,dv k x y e]
  · funext x
    simp only [Pi.add_apply,eval,mul_add,sum_add_distrib]

theorem Gen.sum {T : Type} [Fintype T] {v : T → (∀ i, X i) → F}
    (hv : ∀ i, Gen c g (v i)) : Gen c g (∑ i, v i) := by
  unfold Gen at hv
  choose u du eq using hv
  refine ⟨fun k x => ∑ i, u i k x,fun k x y e => sum_congr rfl fun i _ => du i k x y e,?_⟩
  funext x
  rw [Finset.sum_apply]
  simp only [eq,eval,mul_sum]
  rw [sum_comm]

omit [Fintype I] in
theorem eval_split (u : K ⊕ L → (∀ i, X i) → F) :
    eval (Sum.elim g h) u = eval g (fun k => u (.inl k)) + eval h (fun k => u (.inr k)) := by
  funext x
  simp only [eval,Fintype.sum_sum_type,Pi.add_apply,Sum.elim_inl,Sum.elim_inr]

theorem Gen.left (b : L → Cut I) (h : L → (∀ i, X i) → F) (u : Gen c g f) :
    Gen (Sum.elim c b) (Sum.elim g h) f := by
  obtain ⟨u,du,rfl⟩ := u
  refine ⟨Sum.elim u 0,?_,?_⟩
  · rintro (k|k)
    · exact du k
    · exact fun _ _ _ => rfl
  · rw [eval_split]; funext x; simp [eval]

theorem Gen.right (c : K → Cut I) (g : K → (∀ i, X i) → F) (u : Gen b h f) :
    Gen (Sum.elim c b) (Sum.elim g h) f := by
  obtain ⟨u,du,rfl⟩ := u
  refine ⟨Sum.elim 0 u,?_,?_⟩
  · rintro (k|k)
    · exact fun _ _ _ => rfl
    · exact du k
  · rw [eval_split]; funext x; simp [eval]

/-- Number a field-independent family only after constructing it on its natural slots. -/
def number (c : K → Cut I) (size : Fintype.card K = n) (i : Fin n) :=
  c ((Fintype.equivFinOfCardEq size).symm i)

omit [Fintype I] in
theorem number_early (size : Fintype.card K = n) (hc : ∀ k, (c k).fixed ⊆ A) :
    ∀ i, (number c size i).fixed ⊆ A := fun _ => hc _

theorem primary_number (size : Fintype.card K = n) {p : P → ∀ i, X i}
    (sys : ∀ r, ∃ (g : K → (∀ i, X i) → F) (φ : ((∀ i, X i) → F) →ₗ[F] F),
      Fixed c g ∧ (∀ s, s ≠ r → Gen c g (point A F (p s))) ∧
      (∀ u, Free c u → φ (eval g u) = 0) ∧ φ (point A F (p r)) ≠ 0) :
    Primary A F (number c size) p := by
  let e := Fintype.equivFinOfCardEq size
  intro r
  obtain ⟨g,φ,dg,other,kill,nz⟩ := sys r
  refine ⟨g ∘ e.symm,φ,fun k => dg _,?_,?_,nz⟩
  · intro s ne
    obtain ⟨u,du,eq⟩ := other s ne
    refine ⟨u ∘ e.symm,fun k => du _,?_⟩
    rw [eq]; funext x
    exact Fintype.sum_equiv e _ _ fun i => by simp
  · intro u du
    have eq : eval (g ∘ e.symm) u = eval g (u ∘ e) := by
      funext x
      exact Fintype.sum_equiv e.symm _ _ fun i => by simp
    rw [eq]; apply kill
    intro k
    simpa [number,e] using du (e k)

theorem dep_point (A : Finset I) (p : ∀ i, X i) : Dep A (point A F p) := by
  intro x y e
  have iff : (∀ i ∈ A, x i = p i) ↔ ∀ i ∈ A, y i = p i :=
    forall_congr' fun i => forall_congr' fun hi => by rw [e i hi]
  simp only [point,iff]

end SliceCore.Block.Joint.TwoList.PrimaryBuild
