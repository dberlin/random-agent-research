module
public import OrbitRowsList
public import AuxiliaryPencilFrame
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset Module OrbitRows
variable {I K F : Type} [Fintype I] [Fintype K] [Field F] {X : I → Type}
    [∀ i, Fintype (X i)]

def volume (X : I → Type) [∀ i, Fintype (X i)] (A : Finset I) : ℕ :=
  ∏ i ∈ A, Fintype.card (X i)

def charge (X : I → Type) [∀ i, Fintype (X i)] (A : Finset I) (D : K → Finset I) : ℕ :=
  ∑ k, volume X (A \ D k)

/-- Each independent multiplier entry supplies at most one dimension.
No genericity or independence of the generators is required. -/
theorem proper_of_charge {D : K → Finset I} (small : charge X univ D < volume X univ)
    (g : K → Tuple X → F) : OrbitRows.generated D g ≠ ⊤ := by
  let S (k : K) := univ \ D k
  let Y (k : K) := ∀ i : S k, X i.val
  let restrict (k : K) (x : Tuple X) : Y k := fun i => x i.val
  let L : (∀ k, Y k → F) →ₗ[F] (Tuple X → F) := {
    toFun := fun u x => ∑ k, g k x * u k (restrict k x)
    map_add' := by intros; funext x; simp [mul_add,sum_add_distrib]
    map_smul' := by intros; funext x; simp [mul_sum,mul_left_comm] }
  intro top
  have onto : Function.Surjective L := by
    intro f
    have mem : f ∈ OrbitRows.generated D g := by rw [top]; exact Submodule.mem_top
    obtain ⟨u,dep,rfl⟩ := mem
    let v (k : K) (y : Y k) : F := if h : ∃ x, restrict k x = y then u k h.choose else 0
    refine ⟨v,?_⟩
    funext x
    change ∑ k, g k x * v k (restrict k x) = _
    apply sum_congr rfl
    intro k _
    have h : ∃ z, restrict k z = restrict k x := ⟨x,rfl⟩
    rw [show v k (restrict k x) = u k h.choose by unfold v; rw [dite_eq_left h]]
    exact congrArg (g k x * ·) (dep k _ _ fun i hi => congrFun h.choose_spec ⟨i,hi⟩)
  have count (k : K) : finrank F (Y k → F) = volume X (S k) := by
    rw [finrank_pi,Fintype.card_pi (α := fun i : S k => X i.val),
      prod_coe_sort (S k) (fun i => Fintype.card (X i))]
    rfl
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  rw [finrank_pi,finrank_pi_fintype,Fintype.card_pi (α := X)] at dim
  simp only [count] at dim
  exact small.not_ge dim

/-- An exact pencil schedule, priced on the current prefix only. -/
def Tight (X : I → Type) [∀ i, Fintype (X i)] (A : Finset I) (H : Type) [Fintype H]
    (r b : ℕ) (F : Type) [Field F] : Prop :=
  ∃ (K R : Type) (_ : Fintype K) (_ : Fintype R) (C : Finset I) (c : K → Cut I),
    Fintype.card K ≤ b ∧ Fintype.card R = r ∧ volume X (A \ C) = r ∧
    charge X A (fun k => (c k).fixed) + Fintype.card H = volume X A ∧
    Nonempty (Frame X A C c H R F)

/-- A tight schedule with one trace on all inputs meets both hypotheses
of the orbit argument, with the same supports for the two assertions. -/
def Critical (X : I → Type) (b : ℕ) (F : Type) [Field F] : Prop :=
  ∃ (K : Type) (_ : Fintype K) (D : K → Finset I) (g : K → Tuple X → F)
    (φ : Dual F (Tuple X → F)), Fintype.card K ≤ b ∧ (∀ k, (D k).Nonempty) ∧
      Supported D g ∧ OrbitRows.generated D g = LinearMap.ker φ ∧
      ∀ u : K → Tuple X → F, Supported D u → OrbitRows.generated D u ≠ ⊤

theorem Tight.close {r b : ℕ} (p : Tight X univ Unit r b F) : Critical X b F := by
  obtain ⟨K,R,fK,fR,C,c,fee,_,_,price,⟨P⟩⟩ := p
  rw [Fintype.card_unit] at price
  refine ⟨K,fK,fun k => (c k).fixed,P.g,P.φ (),fee,fun k => (c k).ne,P.fixed,?_,
    fun u _ => proper_of_charge (by omega) u⟩
  ext f
  constructor
  · rintro ⟨u,du,rfl⟩; exact P.kill () u du
  · intro h
    exact P.cover f (fun x y eq => congrArg f (funext fun i => eq i (mem_univ _)))
      (by rintro ⟨⟩; exact h)

#check proper_of_charge
#print axioms proper_of_charge
#check Tight.close
#print axioms Tight.close
end SliceCore.Block.Joint.TwoList.AuxPencil
