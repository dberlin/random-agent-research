module
public import RepairSelection
@[expose] public section
noncomputable section
namespace SignedRepair.Cube
open Finset SignedRepair.Finite SignedRepair.Box

namespace Allocation
abbrev Slot (I : Type) := Finset I ⊕ Finset I
variable {I : Type} [Fintype I] [DecidableEq I]

def A (I : Type) [DecidableEq I] [Fintype I] : Slot I → V (Mon I) := Sum.elim feature feature

theorem full (I : Type) [Fintype I] [DecidableEq I] : Full (A I) := by
  intro d hd; apply LinearMap.ext; intro b
  obtain ⟨v,hv,_⟩ := standard.interpolate b
  rw [← hv,← push_eq]; simp only [push,map_sum,map_smul,LinearMap.zero_apply]
  exact sum_congr rfl fun i _ => by rw [show d (feature i) = 0 from hd (.inl i)]

def combine : (Slot I → ℝ) →ₗ[ℝ] Weights I where
  toFun x i := x (.inl i) + x (.inr i)
  map_add' := by intro x y; funext i; simp only [Pi.add_apply]; ring
  map_smul' := by intro t x; funext i; simp [mul_add]

theorem combine_push (x : Slot I → ℝ) : push (A I) x = push feature (combine x) := by
  simp only [push,Fintype.sum_sum_type,A,Sum.elim_inl,Sum.elim_inr,combine,LinearMap.coe_mk,
    AddHom.coe_mk,add_smul,sum_add_distrib]

/-- Caps on the second summand are redundant by the mass equation;
    using the total mass makes these caps linear on all sign regions. -/
def input (p : Weights I) : Params (Slot I) (Mon I) :=
  (Sum.elim (fun i => max (p i) 0) (fun _ => ∑ i, p i),push feature p)

def target : Weights I →ₗ[ℝ] V (Mon I) where
  toFun := push feature
  map_add' := push_add _
  map_smul' := fun t p => push_scale _ p t

theorem input_continuous : Continuous (input (I := I)) := by
  apply Continuous.prodMk _ target.continuous_of_finiteDimensional
  apply continuous_pi; intro j; cases j with
  | inl i => exact (continuous_apply i).max continuous_const
  | inr i => exact continuous_finsetSum _ fun j _ => continuous_apply j

def region (z : Option (Finset I)) : Weights I →ₗ[ℝ] Params (Slot I) (Mon I) where
  toFun p := (Sum.elim (fun i => if some i = z then 0 else p i) (fun _ => ∑ i, p i),push feature p)
  map_add' := by
    intro x y; apply Prod.ext
    · funext j; cases j with
      | inl i => simp; split <;> simp
      | inr i => simp [sum_add_distrib]
    · exact push_add _ _ _
  map_smul' := by
    intro t x; apply Prod.ext
    · funext j; cases j with
      | inl i => simp
      | inr i => simp [mul_sum]
    · exact push_scale _ _ _

theorem region_covers {p : Weights I} (hp : p ∈ domain I) : ∃ z, input p = region z p := by
  obtain ⟨z,hz⟩ := hp.2.2
  by_cases hn : 0 ≤ p z
  · have h (i) : 0 ≤ p i := if he : i = z then he.symm ▸ hn else hz i he
    refine ⟨none,Prod.ext ?_ rfl⟩
    funext j; cases j <;> simp [region,input,max_eq_left (h _)]
  · refine ⟨some z,Prod.ext ?_ rfl⟩
    funext j; cases j with
    | inl i =>
      by_cases he : i = z
      · subst i; simp [region,input,max_eq_right (not_le.mp hn).le]
      · simp [region,input,he,max_eq_left (hz i he)]
    | inr i => rfl

theorem possible {p : Weights I} (hp : p ∈ domain I) : input p ∈ allowed (A I) := by
  obtain ⟨r,hr,hq⟩ := hp.2.1
  refine ⟨Sum.elim (fun _ => 0) r,?_,?_⟩
  · rw [combine_push,show combine (Sum.elim (fun _ => 0) r) = r by funext i; exact zero_add _]
    change push feature r = push feature p; rw [push_eq,push_eq]; exact hr.symm
  · intro j; cases j with
    | inl i => exact ⟨le_rfl,le_max_right _ _⟩
    | inr i => exact ⟨hq i,(single_le_sum (fun i _ => hq i) (mem_univ i)).trans_eq hr.mass.symm⟩

theorem repaired {p : Weights I} {x : Slot I → ℝ} (hx : Feasible (A I) (input p).1 (input p).2 x) :
    same p (combine x) ∧ ∀ i, 0 ≤ combine x i := by
  refine ⟨?_,fun i => add_nonneg (hx.2 (.inl i)).1 (hx.2 (.inr i)).1⟩
  unfold same; rw [← push_eq,← push_eq,← combine_push,hx.1]; rfl

def sign (I : Type) : Slot I → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)

theorem fixed_optimum {p : Weights I} {x : Slot I → ℝ} {c : Slot I → ℝ}
    (hc : ∀ i, 0 < sign I i * c i) (hn : ∀ i, 0 ≤ p i)
    (hx : Feasible (A I) (input p).1 (input p).2 x)
    (hu : ∀ y, Feasible (A I) (input p).1 (input p).2 y → dot y c ≤ dot x c → y = x) :
    combine x = p := by
  let y : Slot I → ℝ := Sum.elim p (fun _ => 0)
  have he : combine y = p := by funext i; exact add_zero _
  have hf : Feasible (A I) (input p).1 (input p).2 y := by
    refine ⟨by rw [combine_push,he]; rfl,?_⟩
    intro j; cases j with
    | inl i => exact ⟨hn i,le_max_left _ _⟩
    | inr i => exact ⟨le_rfl,sum_nonneg fun i _ => hn i⟩
  have hle : dot y c ≤ dot x c := by
    apply sum_le_sum; intro j _; cases j with
    | inl i =>
      have h : x (.inl i) ≤ max (p i) 0 := (hx.2 _).2
      rw [max_eq_left (hn i)] at h
      exact mul_le_mul_of_nonpos_right h (by simpa [sign] using (hc (.inl i)).le)
    | inr i =>
      have h : 0 ≤ c (.inr i) := by simpa [sign] using (hc (.inr i)).le
      exact mul_le_mul_of_nonneg_right (hx.2 _).1 h
  rw [← hu y hf hle,he]
end Allocation

open Allocation

/-- A continuous retraction in table coordinates, with an explicit
    finite formula budget. The sign choice and the dual basis are the
    only indices of the linear maps. -/
theorem upper (I : Type) [Fintype I] [DecidableEq I] :
    ∃ L, achievable (domain I) L ∧ L ≤ (2^Fintype.card I + 1) *
      (2 * 2^Fintype.card I)^dimension (Fintype.card I) := by
  classical
  obtain ⟨c,hc,g⟩ := generic_exists (A I) (Allocation.sign I) (by intro i; cases i <;> simp [Allocation.sign])
  obtain ⟨index,hi⟩ := encode_vertex g
  let : _root_.Finite (Vertex (A I) c) := _root_.Finite.of_injective _ hi
  let : Fintype (Vertex (A I) c) := Fintype.ofFinite _
  obtain ⟨T,hT,hopt,F,hF⟩ := selection g (full I)
  let R (p : Weights I) := combine (T (input p))
  let K := Option (Finset I) × Vertex (A I) c
  let f (k : K) := (combine.comp ((F k.2).comp (region k.1))).toAffineMap
  let e := Fintype.equivFin K
  refine ⟨Fintype.card K,⟨R,⟨?_,?_,?_⟩,f ∘ e.symm,?_⟩,?_⟩
  · exact combine.continuous_of_finiteDimensional.comp_continuousOn
      (hT.comp input_continuous.continuousOn (fun _ hp => possible hp))
  · intro p hp; exact repaired (hopt _ (possible hp)).1
  · intro p hp hn; exact fixed_optimum hc hn (hopt _ (possible hp)).1 (hopt _ (possible hp)).2
  · intro p hp
    obtain ⟨z,hz⟩ := region_covers hp
    obtain ⟨l,hl⟩ := hF _ (possible hp)
    refine ⟨e (z,l),?_⟩
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    change combine (T (input p)) = combine (F l (region z p))
    rw [hl,hz]
  · have hh := Fintype.card_le_of_injective index hi
    simp only [Fintype.card_fun,Fintype.card_fin,Slot,Fintype.card_sum,Fintype.card_finset,card_mon,
      ← two_mul] at hh
    simp only [K,Fintype.card_prod,Fintype.card_option,Fintype.card_finset]
    exact Nat.mul_le_mul_left _ hh

#print axioms upper
end SignedRepair.Cube
