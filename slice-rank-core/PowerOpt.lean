module

public import TensorTransport
public import PowerPath
import Mathlib.Topology.Order.Compact

/-! Active-axis power minima for a family of actual coefficient tables.
A member has no basis axis and contributes no coordinate to the objective.
The same product basis and nonnegative weight array must serve every member.
The union of coefficient supports is finite even for an infinite family. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {s : ℝ} {ρ : I → ℝ} {a b : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w v : ∀ i, X i → ℝ}

/-- A cover of a possibly empty list. Nonnegativity is not vacuous
when the list is empty. -/
def Simultaneous (a : ∀ i, Basis (X i) F (X i → F)) (T : R → (∀ i, X i) → F)
    (w : ∀ i, X i → ℝ) : Prop :=
  0 ≤ w ∧ ∀ r e, coeff a (T r) e ≠ 0 → 1 ≤ ∑ i, w i (e i)

theorem Simultaneous.covers (hc : Simultaneous a T w) (r : R) : Covers a (T r) w 1 :=
  ⟨hc.1,hc.2 r⟩

/-- A global minimum among all product bases, with the basis labels
chosen to be the coordinate alphabets as in the deletion construction. -/
structure Optimum (s : ℝ) (ρ : I → ℝ) (T : R → (∀ i, X i) → F)
    (a : ∀ i, Basis (X i) F (X i → F)) (w : ∀ i, X i → ℝ) : Prop where
  cover : Simultaneous a T w
  minimal : ∀ b v, Simultaneous b T v → pathEnergy s ρ w ≤ pathEnergy s ρ v

theorem Simultaneous.changeBasis (hc : Simultaneous a T w)
    (tr : ∀ i, Transport (a i) (w i) (b i) (v i)) : Simultaneous b T v :=
  ⟨fun i => (tr i).nonneg,fun r => ((hc.covers r).changeBasis tr).2⟩

theorem change_energy (hs : 0 < s) (ρ : I → ℝ) (hw : 0 ≤ w)
    (tr : ∀ i, Transport (a i) (w i) (b i) (v i)) :
    pathEnergy s ρ v = pathEnergy s ρ w := by
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact congrArg (ρ i * ·) (Transport.sum_eq (a := a i) (tr i) (hw i) (fun x => x^s)
    (Real.zero_rpow hs.ne') (fun x hx => Real.rpow_nonneg hx.le _))

theorem Optimum.changeBasis (opt : Optimum s ρ T a w) (hs : 0 < s)
    (tr : ∀ i, Transport (a i) (w i) (b i) (v i)) : Optimum s ρ T b v := by
  refine ⟨opt.cover.changeBasis tr,fun c u hu => ?_⟩
  rw [change_energy hs ρ opt.cover.1 tr]
  exact opt.minimal c u hu

private def clip (w : ∀ i, X i → ℝ) := fun i j => min (w i j) 1

private theorem clip_cover (hc : Simultaneous a T w) : Simultaneous a T (clip w) := by
  have nn : 0 ≤ clip w := fun i j => le_min (hc.1 i j) zero_le_one
  refine ⟨nn,fun r e he => ?_⟩
  by_cases h : ∀ i, w i (e i) ≤ 1
  · simpa only [clip,fun i => min_eq_left (h i)] using hc.2 r e he
  push Not at h
  obtain ⟨i,hi⟩ := h
  have p := single_le_sum (f := fun k => clip w k (e k)) (fun k _ => nn k _) (mem_univ i)
  exact le_trans (show 1 ≤ clip w i (e i) from le_min hi.le le_rfl) p

private theorem clip_le (hs : 0 ≤ s) (hr : ∀ i, 0 ≤ ρ i) (hw : 0 ≤ w) :
    pathEnergy s ρ (clip w) ≤ pathEnergy s ρ w := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hr i)
  exact Real.rpow_le_rpow (le_min (hw i j) zero_le_one) (min_le_left _ _) hs

private theorem compact_set (a : ∀ i, Basis (X i) F (X i → F)) (T : R → (∀ i, X i) → F) :
    IsCompact {w : ∀ i, X i → ℝ | Simultaneous a T w ∧ w ≤ 1} := by
  let S : Set (∀ i, X i → ℝ) := {u | ∀ r e, coeff a (T r) e ≠ 0 → 1 ≤ ∑ i, u i (e i)}
  have closed : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun r => isClosed_iInter fun e => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
  have eq : {w : ∀ i, X i → ℝ | Simultaneous a T w ∧ w ≤ 1} = Set.Icc 0 1 ∩ S := by
    ext u; exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm
  rw [eq]
  exact isCompact_Icc.inter_right closed

private theorem fixed_optimum [Nonempty I] (hs : 1 < s) (hr : ∀ i, 0 ≤ ρ i)
    (a : ∀ i, Basis (X i) F (X i → F)) (T : R → (∀ i, X i) → F) :
    ∃ w, Simultaneous a T w ∧ w ≤ 1 ∧
      ∀ v, Simultaneous a T v → pathEnergy s ρ w ≤ pathEnergy s ρ v := by
  have one : Simultaneous a T 1 := by
    refine ⟨fun _ _ => zero_le_one,fun r e _ => ?_⟩
    simp only [Pi.one_apply,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast Fintype.card_pos (α := I)
  have pow : Continuous (fun x : ℝ => x^s) := continuous_iff_continuousAt.mpr fun x =>
    (Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inr hs.le)).continuousAt
  have cont : Continuous (fun u : ∀ i, X i → ℝ => pathEnergy s ρ u) := by
    unfold pathEnergy
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (pow.comp (by fun_prop))
  obtain ⟨w,⟨hw,le⟩,min⟩ := (compact_set a T).exists_isMinOn ⟨1,one,le_rfl⟩ cont.continuousOn
  refine ⟨w,hw,le,fun v hv => ?_⟩
  exact (min (show clip v ∈ {u | Simultaneous a T u ∧ u ≤ 1} from
    ⟨clip_cover hv,fun _ _ => min_le_right _ _⟩)).trans (clip_le (by linarith) hr hv.1)

/-- Attainment, including a clipped witness, over an arbitrary field.
Only the active axes have to form a nonempty family. The members and
individual active alphabets may be empty. -/
theorem exists_optimum [Nonempty I] (hs : 1 < s) (hr : ∀ i, 0 ≤ ρ i)
    (T : R → (∀ i, X i) → F) :
    ∃ a w, Optimum s ρ T a w ∧ w ≤ 1 := by
  let pat (a : ∀ i, Basis (X i) F (X i → F)) := univ.filter fun e => ∃ r, coeff a (T r) e ≠ 0
  choose rep hrep using fun p : Set.range pat => p.property
  choose w hw le hm using fun p => fixed_optimum hs hr (rep p) T
  let _ : Fintype (Set.range pat) := Fintype.ofFinite _
  let a := fun i => Pi.basisFun F (X i)
  have hn : (univ : Finset (Set.range pat)).Nonempty :=
    ⟨⟨pat a,Set.mem_range_self a⟩,mem_univ _⟩
  obtain ⟨p,_,hp⟩ := univ.exists_min_image (fun q => pathEnergy s ρ (w q)) hn
  refine ⟨rep p,w p,⟨hw p,fun c v hv => ?_⟩,le p⟩
  let q : Set.range pat := ⟨pat c,Set.mem_range_self c⟩
  refine (hp q (mem_univ _)).trans (hm q v ⟨hv.1,fun r e he => ?_⟩)
  have mem : e ∈ pat (rep q) := mem_filter.mpr ⟨mem_univ _,r,he⟩
  rw [hrep] at mem
  obtain ⟨r',hr'⟩ := (mem_filter.mp (show e ∈ pat c from mem)).2
  exact hv.2 r' e hr'

#check Simultaneous.covers
#print axioms Simultaneous.covers
#check Simultaneous.changeBasis
#print axioms Simultaneous.changeBasis
#check change_energy
#print axioms change_energy
#check Optimum.changeBasis
#print axioms Optimum.changeBasis
#check exists_optimum
#print axioms exists_optimum
end SliceCore.TensorTransport.Power
