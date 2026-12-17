module
public import FourCycle
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles
open Finset GrowingBudget
noncomputable section
open scoped Classical

variable {X Y Z W : Type} {r s : ℕ} {A B : X → Y → ℝ}

/-- Rank certificates used internally to compose pointwise products. -/
def RankLE (A : X → Y → ℝ) (r : ℕ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ r ∧ ∃ (u : I → X → ℝ) (v : I → Y → ℝ),
    ∀ x y, A x y = ∑ i, u i x * v i y

namespace RankLE

theorem mono (h : RankLE A r) (le : r ≤ s) : RankLE A s := by
  obtain ⟨I,inst,hc,u,v,e⟩ := h; exact ⟨I,inst,hc.trans le,u,v,e⟩

theorem restrict (h : RankLE A r) (a : Z → X) (b : W → Y) :
    RankLE (fun x y => A (a x) (b y)) r := by
  obtain ⟨I,inst,hc,u,v,e⟩ := h
  exact ⟨I,inst,hc,fun i x => u i (a x),fun i y => v i (b y),fun x y => e _ _⟩

theorem const (c : ℝ) : RankLE (fun _ : X => fun _ : Y => c) 1 :=
  ⟨Unit,inferInstance,by simp,fun _ _ => c,fun _ _ => 1,by simp⟩

theorem scale (h : RankLE A r) (c : ℝ) : RankLE (fun x y => c * A x y) r := by
  obtain ⟨I,inst,hc,u,v,e⟩ := h
  exact ⟨I,inst,hc,fun i x => c*u i x,v,fun x y => by simp only [e,mul_sum,mul_assoc]⟩

theorem add (h : RankLE A r) (k : RankLE B s) : RankLE (fun x y => A x y + B x y) (r+s) := by
  obtain ⟨I,inst,hc,u,v,e⟩ := h
  obtain ⟨J,inst',hc',u',v',e'⟩ := k
  exact ⟨I ⊕ J,inferInstance,by rw [Fintype.card_sum]; omega,Sum.elim u u',Sum.elim v v',
    fun x y => by simp [Fintype.sum_sum_type,e,e']⟩

theorem mul (h : RankLE A r) (k : RankLE B s) : RankLE (fun x y => A x y * B x y) (r*s) := by
  obtain ⟨I,inst,hc,u,v,e⟩ := h
  obtain ⟨J,inst',hc',u',v',e'⟩ := k
  refine ⟨I × J,inferInstance,by rw [Fintype.card_prod]; exact Nat.mul_le_mul hc hc',
    fun i x => u i.1 x * u' i.2 x,fun i y => v i.1 y * v' i.2 y,fun x y => ?_⟩
  dsimp only
  rw [e,e',Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem of_matrix [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) : RankLE A A.rank := by
  let V := Submodule.span ℝ (Set.range A.col)
  let b := Module.finBasis ℝ V
  let col : Y → V := fun y => ⟨A.col y,Submodule.subset_span (Set.mem_range_self _)⟩
  refine ⟨Fin (Module.finrank ℝ V),inferInstance,by rw [Fintype.card_fin,A.rank_eq_finrank_span_cols],
    fun i x => (b i).val x,fun i y => b.repr (col y) i,fun x y => ?_⟩
  have h := congrArg (fun z : V => z.val x) (b.sum_repr (col y))
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] at h
  exact h.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

end RankLE

theorem fourth_sum {I : Type} (S : Finset I) (a : I → ℝ) :
    (∑ i ∈ S, a i)^4 ≤ (S.card:ℝ)^3 * ∑ i ∈ S, (a i)^4 := by
  have h (b : I → ℝ) : (∑ i ∈ S, b i)^2 ≤ S.card * ∑ i ∈ S, (b i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) b
  rw [show 4 = (2:ℕ)*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (h a) 2).trans
  rw [mul_pow]
  simp_rw [pow_mul]
  exact (mul_le_mul_of_nonneg_left (h (fun i => a i ^ 2)) (sq_nonneg _)).trans_eq (by ring)

variable [Fintype X] [Fintype Y]

def corr (K A : X → Y → ℝ) := ∑ x, ∑ y, K x y * A x y

private theorem one_corr (K : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ)
    (hu : ∑ x, (u x)^2 = 1) :
    (corr K (fun x y => u x * v y))^4 ≤ trace4 K * (∑ y, (v y)^2)^2 := by
  let w (y : Y) := ∑ x, K x y * u x
  let p (z : X × X) := u z.1 * u z.2
  have e : corr K (fun x y => u x * v y) = ∑ y, w y * v y := by
    unfold corr w; rw [sum_comm]; simp only [sum_mul,mul_assoc]
  have ep : ∑ z, (p z)^2 = 1 := by
    simp only [p,Fintype.sum_prod_type,mul_pow,← mul_sum,hu,mul_one]
  have ew : ∑ y, (w y)^2 = ∑ z, gram K z * p z := by
    unfold w gram p
    simp only [sq,Finset.sum_mul_sum,Fintype.sum_prod_type]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  have cs : (∑ y, (w y)^2)^2 ≤ trace4 K := by
    rw [ew]; simpa only [ep,mul_one,trace4] using sum_mul_sq_le_sq_mul_sq univ (gram K) p
  rw [e,show 4 = (2:ℕ)*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq univ w v) 2).trans
  rw [mul_pow]; exact mul_le_mul_of_nonneg_right cs (sq_nonneg _)

/-- No uniform bound on the input factorisation is required. Orthogonalise
its left factors and use the fourth trace moment against each component. -/
theorem rank_corr (K : X → Y → ℝ) (h : RankLE A r) {H : ℝ} (ha : ∀ x y, |A x y| ≤ H) :
    (corr K A)^4 ≤ (r:ℝ)^4 * trace4 K * ((Fintype.card X:ℝ)*Fintype.card Y*H^2)^2 := by
  obtain ⟨I,inst,hi,u,v,e⟩ := h
  let f := fun i => (WithLp.toLp 2 (u i) : EuclideanSpace ℝ X)
  let V := Submodule.span ℝ (Set.range f)
  have hcol (y : Y) : (WithLp.toLp 2 (fun x => A x y) : EuclideanSpace ℝ X) ∈ V := by
    have eq : (WithLp.toLp 2 (fun x => A x y) : EuclideanSpace ℝ X) = ∑ i, v i y • f i := by
      ext x
      simp [WithLp.ofLp_sum,Finset.sum_apply,f,e,mul_comm]
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let z : Y → V := fun y => ⟨_,hcol y⟩
  let t := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let l (i : Fin t) (x : X) := (b i).val.ofLp x
  let g (i : Fin t) (y : Y) := (b.repr (z y)).ofLp i
  have ht : t ≤ r := (finrank_range_le_card f).trans hi
  have norm (i : Fin t) : ∑ x, (l i x)^2 = 1 := by
    have a : ‖(b i).val‖ = 1 := b.orthonormal.norm_eq_one i
    have h := EuclideanSpace.norm_sq_eq (b i).val
    rw [a,one_pow] at h
    simpa only [l,Real.norm_eq_abs,sq_abs] using h.symm
  have cap (i : Fin t) (y : Y) : (g i y)^2 ≤ (Fintype.card X:ℝ)*H^2 := by
    have h : (g i y)^2 ≤ ‖b.repr (z y)‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Real.norm_eq_abs,sq_abs] using single_le_sum
        (f := fun j => ‖(b.repr (z y)).ofLp j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [LinearIsometryEquiv.norm_map] at h
    apply h.trans
    change ‖(z y).val‖^2 ≤ _
    rw [EuclideanSpace.norm_sq_eq,← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum; intro x _
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha x y) _
  have eq (x : X) (y : Y) : A x y = ∑ i, l i x * g i y := by
    have hh := congrArg (fun w : V => w.val.ofLp x) (b.sum_repr (z y))
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,WithLp.ofLp_sum,Finset.sum_apply,
      PiLp.smul_apply,smul_eq_mul] at hh
    exact hh.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  let term := fun i : Fin t => corr K (fun x y => l i x * g i y)
  have corr_eq : corr K A = ∑ i, term i := by
    unfold corr term
    simp only [corr,eq,mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  let D := (Fintype.card X:ℝ)*Fintype.card Y*H^2
  have up (i : Fin t) : (term i)^4 ≤ trace4 K * D^2 := by
    apply (one_corr K (l i) (g i) (norm i)).trans
    apply mul_le_mul_of_nonneg_left _ (trace4_nonneg K)
    refine pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) ?_ _
    exact (sum_le_card_nsmul _ _ _ (fun y _ => cap i y)).trans_eq (by rw [card_univ,nsmul_eq_mul]; unfold D; ring)
  rw [corr_eq]
  apply (fourth_sum univ term).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun i _ => up i)) (by positivity)).trans
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = (t:ℝ)^4 * trace4 K * D^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) _) (trace4_nonneg _)) (sq_nonneg _)

#print axioms rank_corr
end
end DivisorProfiles
