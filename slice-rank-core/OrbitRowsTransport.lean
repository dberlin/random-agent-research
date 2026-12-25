module

public import OrbitRows
public import TwoListGuardBase

@[expose] public section
noncomputable section
namespace SliceCore.Block.OrbitRows
open Classical Finset Module Joint.TwoList

variable {I K F : Type} [Field F] {X : I → Type}

/-- Full fixed supports are allowed: their multipliers are scalar on the
input, and may still depend on the output when that axis is added. -/
def Supported (D : K → Finset I) (g : K → Point X → F) : Prop := ∀ k, Dep (D k) (g k)

private def carry (i : I) (L : End F (X i → F)) (D : K → Finset I) (g : K → Point X → F)
    (k : K) := if i ∈ D k then along i L (g k) else g k

private theorem carry_dep (i : I) (L : End F (X i → F)) {D : K → Finset I}
    {g : K → Point X → F} (hg : Supported D g) : Supported D (carry i L D g) := by
  intro k
  unfold carry
  split
  · rename_i hi
    intro x y h
    have e : (fun v => g k (Function.update x i v)) = fun v => g k (Function.update y i v) := by
      funext v
      apply hg k
      intro j hj
      by_cases eq : j = i
      · subst j; simp
      · simp [eq,h j hj]
    simp only [along,LinearMap.coe_mk,AddHom.coe_mk,e,h i hi]
  · exact hg k

omit [Field F] in
private theorem unaffected {S : Finset I} {f : Point X → F} (hf : Dep S f)
    {i : I} (hi : i ∉ S) (x : Point X) (v : X i) : f (Function.update x i v) = f x :=
  hf _ _ fun j hj => Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _

private theorem cancel_along (i : I) (e : (X i → F) ≃ₗ[F] (X i → F)) :
    Function.LeftInverse (along i e.symm.toLinearMap) (along i e.toLinearMap) := by
  intro f
  rw [← LinearMap.comp_apply,← along_comp,LinearEquiv.symm_comp,along_id,LinearMap.id_apply]

variable [Fintype I] [Fintype K]

def generated (D : K → Finset I) (g : K → Point X → F) : Submodule F (Point X → F) where
  carrier := {f | ∃ u, Supported (fun k => univ \ D k) u ∧ f = eval g u}
  zero_mem' := ⟨0,fun _ _ _ _ => rfl,by ext; simp [eval]⟩
  add_mem' := by
    rintro f h ⟨u,du,rfl⟩ ⟨v,dv,rfl⟩
    refine ⟨u+v,fun k x y e => congrArg₂ (· + ·) (du k x y e) (dv k x y e),?_⟩
    ext; simp [eval,mul_add,sum_add_distrib]
  smul_mem' := by
    rintro b f ⟨u,du,rfl⟩
    refine ⟨b • u,fun k x y e => congrArg (b • ·) (du k x y e),?_⟩
    ext; simp [eval,mul_sum,mul_left_comm]

variable {D : K → Finset I} {g : K → Point X → F}

/-- The axis acts on exactly one of the two blocks of each slot. -/
private theorem carry_mem (i : I) (L : End F (X i → F)) (hg : Supported D g)
    {f : Point X → F} (hf : f ∈ generated D g) :
    along i L f ∈ generated D (carry i L D g) := by
  obtain ⟨u,hu,rfl⟩ := hf
  let C := fun k => univ \ D k
  refine ⟨carry i L C u,carry_dep i L hu,?_⟩
  have sum : eval g u = ∑ k, g k * u k := by ext; simp [eval]
  rw [sum,map_sum]
  funext x
  rw [Finset.sum_apply,eval]
  apply sum_congr rfl
  intro k _
  change L (fun a => g k (Function.update x i a) * u k (Function.update x i a)) (x i) = _
  by_cases hi : i ∈ D k
  · have eq : (fun a => g k (Function.update x i a) * u k (Function.update x i a)) =
        u k x • (fun a => g k (Function.update x i a)) := by
      funext a
      rw [unaffected (hu k) (i := i) (by simp [hi]),Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [eq,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    simp [carry,C,hi,along]
  · have eq : (fun a => g k (Function.update x i a) * u k (Function.update x i a)) =
        g k x • (fun a => u k (Function.update x i a)) := by
      funext a
      rw [unaffected (hg k) hi,Pi.smul_apply,smul_eq_mul]
    rw [eq,map_smul,Pi.smul_apply,smul_eq_mul]
    simp [carry,C,hi,along]

/-- The genuine invertible tensor action and its pullback on prescribed
systems. The transported fixed factors work for the entire space at once. -/
theorem action (e : AxisGL X F) (D : K → Finset I) :
    ∃ A : (Point X → F) ≃ₗ[F] (Point X → F),
      (∀ u, A (tensor u) = tensor (fun i => e i (u i))) ∧
      ∀ g : K → Point X → F, Supported D g → ∃ g', Supported D g' ∧
        ∀ f, f ∈ generated D g' ↔ A f ∈ generated D g := by
  let P (A : End F (Point X → F)) := Function.Bijective A ∧
    ∀ g : K → Point X → F, Supported D g → ∃ g', Supported D g' ∧
      ∀ f, f ∈ generated D g' ↔ A f ∈ generated D g
  have base : P LinearMap.id := ⟨Function.bijective_id,fun g hg => ⟨g,hg,fun _ => Iff.rfl⟩⟩
  have step (i : I) (A : End F (Point X → F)) (h : P A) :
      P ((along i (e i).toLinearMap).comp A) := by
    have inv := cancel_along i (e i)
    have back := cancel_along i (e i).symm
    have bij : Function.Bijective (along i (e i).toLinearMap) := ⟨inv.injective,back.surjective⟩
    refine ⟨bij.comp h.1,fun g hg => ?_⟩
    have dep := carry_dep i (e i).symm.toLinearMap hg
    obtain ⟨g',hg',eq⟩ := h.2 _ dep
    refine ⟨g',hg',fun f => (eq f).trans ⟨fun hf => ?_,fun hf => ?_⟩⟩
    · have mem := carry_mem i (e i).toLinearMap dep hf
      have undo : carry i (e i).toLinearMap D (carry i (e i).symm.toLinearMap D g) = g := by
        funext k
        by_cases hi : i ∈ D k
        · simp only [carry,ite_eq_left hi]; exact back _
        · simp [carry,hi]
      rw [undo] at mem
      exact mem
    · have mem := carry_mem i (e i).symm.toLinearMap hg hf
      rw [LinearMap.comp_apply,inv (A f)] at mem
      exact mem
  obtain ⟨A,hA,act⟩ := assemble (fun i => (e i).toLinearMap) P base step
  exact ⟨LinearEquiv.ofBijective A hA.1,act,hA.2⟩

variable [∀ i, Fintype (X i)]

/-- All orbit hyperplanes are realized with precisely the original supports. -/
theorem orbit_transport {φ ψ : Dual F (Point X → F)} (hg : Supported D g)
    (eq : generated D g = LinearMap.ker φ) (h : ψ ∈ orbit φ) :
    ∃ g' : K → Point X → F, Supported D g' ∧ generated D g' = LinearMap.ker ψ := by
  obtain ⟨e,he⟩ := h
  obtain ⟨A,act,hA⟩ := action e D
  have id : ψ = φ.comp A.toLinearMap := by
    apply (Pi.basisFun F (Point X)).ext
    intro z
    rw [tensor_single,he,LinearMap.comp_apply,LinearEquiv.coe_coe,act]
  obtain ⟨g',dep,mem⟩ := hA g hg
  refine ⟨g',dep,?_⟩
  ext f
  rw [mem,eq,id]
  rfl

/-- The one distinguished hyperplane and the universal non-spanning claim
suffice: the resulting basis is impossible as a whole, but for each omitted
row one system generates exactly the corresponding coordinate hyperplane. -/
theorem omission_rows {φ : Dual F (Point X → F)} (hg : Supported D g)
    (eq : generated D g = LinearMap.ker φ)
    (proper : ∀ u : K → Point X → F, Supported D u → generated D u ≠ ⊤) :
    ∃ (R : Basis (Point X) F (Point X → F)) (G : Point X → K → Point X → F),
      (∀ u : K → Point X → F, Supported D u → ¬ ∀ i, R i ∈ generated D u) ∧
      ∀ i, Supported D (G i) ∧ ∀ j, R j ∈ generated D (G i) ↔ i ≠ j := by
  have hne : φ ≠ 0 := fun h => proper g hg (eq.trans (LinearMap.ker_eq_top.mpr h))
  obtain ⟨b,R,mem,pair⟩ := dual_rows hne
  choose G dep ker using fun i => orbit_transport hg eq (mem i)
  refine ⟨R,G,fun u hu all => proper u hu ?_,fun i => ⟨dep i,fun j => ?_⟩⟩
  · apply top_unique
    rw [← R.span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact all i)
  · rw [ker,LinearMap.mem_ker,pair]
    by_cases h : i = j <;> simp [h]

#check action
#print axioms action
#check orbit_transport
#print axioms orbit_transport
#check omission_rows
#print axioms omission_rows
end SliceCore.Block.OrbitRows
