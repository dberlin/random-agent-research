module

public import JointBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m n : ℕ} {K : Type} [Field K]

/-- Sum over the selected axes, retaining the output coordinates elsewhere. -/
private def partialChange (x : Parameters m n → K) (p : Fin m → Prop) [DecidablePred p] :
    Table (Fin m) (Fin n) K →ₗ[K] Table (Fin m) (Fin n) K where
  toFun u i := ∑ j : Subtype p → Fin n, (∏ a : Subtype p, x (a,i a,j a)) *
    u (fun a => if ha : p a then j ⟨a,ha⟩ else i a)
  map_add' _ _ := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_left_comm]

private theorem partialChange_on (x : Parameters m n → K) {D : Finset (Fin m)}
    {u : Table (Fin m) (Fin n) K} (hu : On D u) : On D (partialChange x (· ∈ D) u) := by
  intro i k hik
  apply sum_congr rfl
  intro j _
  congr 1
  · exact prod_congr rfl fun a _ => by rw [hik a a.property]
  · exact hu _ _ fun a ha => by simp [ha]

private theorem partialChange_split (x : Parameters m n → K) (p : Fin m → Prop) [DecidablePred p]
    {f g : Table (Fin m) (Fin n) K}
    (hf : ∀ i j, (∀ a, ¬p a → i a = j a) → f i = f j)
    (hg : ∀ i j, (∀ a, p a → i a = j a) → g i = g j) :
    axisChange x (f * g) = partialChange x (fun a => ¬p a) f * partialChange x p g := by
  rw [mul_comm (partialChange x _ f)]
  funext i
  simp only [axisChange, partialChange, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _ => Fin n)) _ _ ?_
  intro j
  have hf' : f j = f (fun a => dite (¬p a) (fun _ => j a) (fun _ => i a)) :=
    hf _ _ fun a ha => by simp [ha]
  have hg' : g j = g (fun a => dite (p a) (fun _ => j a) (fun _ => i a)) :=
    hg _ _ fun a ha => by simp [ha]
  rw [← Fintype.prod_subtype_mul_prod_subtype p (fun a => x (a,i a,j a)), hf', hg']
  ac_rfl

theorem basis_sketch (x : Parameters m n → K) :
    ∃ P : Sketch (univ : Finset (Fin m)) (Fin n) K, P.act univ = axisChange x := by
  have empty : partialChange x (· ∉ (univ : Finset (Fin m))) 1 = 1 := by
    have : IsEmpty {a : Fin m // a ∉ (univ : Finset (Fin m))} :=
      ⟨fun a => a.property (mem_univ a.val)⟩
    funext i
    simp [partialChange]
  have full : partialChange x (· ∈ (univ : Finset (Fin m))) = axisChange x := by
    apply LinearMap.ext
    intro u
    have hu : On univ u := fun i j h => congrArg u (funext fun a => h a (mem_univ a))
    simpa only [one_mul, empty] using
      (partialChange_split x (· ∈ univ) (f := 1) (g := u) (fun _ _ _ => rfl) hu).symm
  refine ⟨{ act := fun D => partialChange x (· ∈ D)
            localize := fun _ _ h => partialChange_on x h
            split := ?_ }, full⟩
  intro D _ f g hf hg
  rw [full, partialChange_split x (· ∈ D) (f := f) (g := g) _ hg]
  · congr 3
    ext a
    simp
  · exact fun i j h => hf i j fun a ha => h a (by simpa using ha)

#check basis_sketch
#print axioms basis_sketch
end SliceCore.Block.Joint
