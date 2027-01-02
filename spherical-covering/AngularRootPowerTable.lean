module

public import AngularRootPowers
public import AngularRootQuotientTable
public import AngularRootExpansion

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.OffAxis
open Finset Real Exterior Exterior.C14 Exterior.C16.Cone AngularBands.Polynomial
open Exterior.C16 (Gcoef Gseries)

/-- Insert an unshifted spatial series in the constant time column. -/
def single (p : ℕ → ℝ) (a l : ℕ) := if a = 0 then p l else 0

def byT (p : Grid) (a l : ℕ) := if 1 ≤ a then p (a-1) l else 0

def byX (p : Grid) (a l : ℕ) := 3.5 * (if 1 ≤ l then p a (l-1) else 0)

/-- The moving linear factor is applied after truncating the C series. -/
def Agrid (a l : ℕ) := √6.5 * (byX (powers proposal.C 1 0) a l -
  Expansion.speed 46 6.5 * byT (powers proposal.C 1 0) a l)

def Ugrid (a l : ℕ) :=
  proposal.L * single (row (fun i => (Gcoef (invDim 46) i:ℝ))) a l -
    (byT (powers proposal.H 1 0) a l - (1-1/((46:ℕ):ℝ))*√6.5*powers proposal.H 0 1 a l) -
    Agrid a l - single (row (coef 46 0 0)) a l

def Vgrid (a l : ℕ) := √6.5 * powers proposal.C 0 1 a l - powers proposal.B 0 0 a l +
  theta * Agrid a l

private lemma eval_single (p : ℕ → ℝ) (T x : ℝ) :
    eval (single (row p)) T x = ∑ l ∈ range 1122, p l*x^l := by
  rw [eval,sum_eq_single_of_mem 0 (by simp)]
  · rw [pow_zero,one_mul,← row_val p]
    rfl
  intro a _ ha
  simp [valueAt,single,ha]

private lemma eval_byT (h : ℕ → ℝ) (u v : ℕ) (T x : ℝ) :
    eval (byT (powers h u v)) T x = T * eval (powers h u v) T x := by
  have hz : valueAt (powers h u v 31) x = 0 := by
    simp only [valueAt,powers_zero h u v 31 _ (.inl le_rfl),zero_mul,sum_const_zero]
  have hb : valueAt (byT (powers h u v) 0) x = 0 := by simp [valueAt,byT]
  rw [eval,eval,sum_range_succ' _ 31,sum_range_succ _ 31,hb,hz,mul_zero,mul_zero,add_zero,
    add_zero,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_succ',mul_assoc]
  simp only [valueAt,byT,Nat.le_add_left,Nat.add_sub_cancel,↓reduceIte]

private lemma eval_byX (h : ℕ → ℝ) (u v : ℕ) (T x : ℝ) :
    eval (byX (powers h u v)) T x = x * eval (powers h u v) T x := by
  rw [eval,eval,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm x]
  apply congrArg (fun y : ℝ => T^a*y)
  have hx : valueAt (powers h u v a) x =
      ∑ l ∈ range 1122, powers h u v a l * (x/3.5)^l := by
    rw [valueAt,sum_range_succ _ 1122,powers_zero h u v a 1122 (.inr le_rfl),zero_mul,add_zero]
  rw [hx,valueAt,sum_range_succ' _ 1122,mul_sum]
  simp only [byX,not_le.mpr (by decide : 0 < 1),Nat.le_add_left,Nat.add_sub_cancel,
    ↓reduceIte,mul_zero,zero_mul,add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [pow_succ]
  ring

private lemma scale (c : ℝ) (p : Grid) (T x : ℝ) :
    eval (fun a l => c*p a l) T x = c*eval p T x := by
  simp only [eval,valueAt,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma sub (p q : Grid) (T x : ℝ) :
    eval (fun a l => p a l - q a l) T x = eval p T x - eval q T x := by
  simp only [eval,valueAt,sub_mul,sum_sub_distrib,mul_sub]

private lemma add (p q : Grid) (T x : ℝ) :
    eval (fun a l => p a l + q a l) T x = eval p T x + eval q T x := by
  simp only [eval,valueAt,add_mul,sum_add_distrib,mul_add]

private lemma eval_A (T x : ℝ) : eval Agrid T x =
    √6.5*((x-axis 46 6.5 T)*expandPoly 46 6.5 T x 30 proposal.C 1 0) := by
  unfold Agrid
  rw [scale,sub,scale,eval_byX,eval_byT,powers_val,Expansion.speed,axis,axis]
  ring

theorem U_table (T : ℝ) : U T = Division.table 32 Ugrid T := by
  funext x
  change U T x = eval Ugrid T x
  unfold Ugrid
  rw [sub,sub,sub,scale,sub,scale,eval_A,eval_byT,powers_val,powers_val,eval_single,eval_single]
  rfl

theorem V_table (T : ℝ) : V T = Division.table 32 Vgrid T := by
  funext x
  change V T x = eval Vgrid T x
  unfold Vgrid
  rw [add,sub,scale,scale,eval_A,powers_val,powers_val,V,mul_assoc theta]

private lemma support (a j : ℕ) (h : 32 ≤ a ∨ 1123 ≤ j) :
    (∀ p, single (row p) a j = 0) ∧ (∀ p u v, powers p u v a j = 0) ∧
    (∀ p u v, byT (powers p u v) a j = 0) ∧ Agrid a j = 0 := by
  have ht (p : ℕ → ℝ) (u v : ℕ) : byT (powers p u v) a j = 0 := by
    rw [byT,powers_zero p u v (a-1) j (by omega),ite_self]
  refine ⟨fun p => ?_,fun p u v => powers_zero p u v a j (by omega),ht,?_⟩
  · unfold single row
    split_ifs <;> first | rfl | omega
  rw [Agrid,ht,byX,powers_zero proposal.C 1 0 a (j-1) (by omega),ite_self,mul_zero,mul_zero,
    sub_zero,mul_zero]

theorem U_support (a j : ℕ) (h : 32 ≤ a ∨ 1123 ≤ j) : Ugrid a j = 0 := by
  obtain ⟨hs,hp,ht,ha⟩ := support a j h
  simp only [Ugrid,hs,hp,ht,ha,mul_zero,sub_zero]

theorem V_support (a j : ℕ) (h : 32 ≤ a ∨ 1123 ≤ j) : Vgrid a j = 0 := by
  obtain ⟨_,hp,_,ha⟩ := support a j h
  simp only [Vgrid,hp,ha,mul_zero,sub_zero,add_zero]

end SphericalCovering.AngularLoss.AngularRoot.Cell.OffAxis
