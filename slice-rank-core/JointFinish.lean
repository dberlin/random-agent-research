module

public import JointOne
public import RectangleTest
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y H : Type} [Field F] [Fintype X] [Fintype Y]

private theorem coefficients (f : Dual F (X → F)) :
    ∃ a : X → F, ∀ v, f v = ∑ i, a i * v i := by
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun v => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Complete the prescribed row and column by the same number of tests on
each axis. The additional tests are fixed for the whole space. -/
theorem joint_finish [Infinite F] (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (e : ℕ) (bound : finrank F (kernel W x y) ≤ e) :
    ∃ (r : Fin e.sqrt → X → F) (c : Fin e.sqrt → Y → F),
      ∀ M ∈ W, evaluation x y M = 0 → (∀ t, evaluation (r t) (c t) M = 0) → M = 0 := by
  obtain ⟨row,col,detect⟩ := rectangle_test (kernel W x y) e.sqrt e.sqrt
    (bound.trans_lt (Nat.lt_succ_sqrt e))
  choose r hr using fun t => coefficients (row t)
  choose c hc using fun t => coefficients (col t)
  refine ⟨r,c,fun M hM hxy h => detect M ⟨hM,hxy⟩ ?_ ?_⟩
  · intro t j
    rw [hr]
    exact congrFun (congrArg Prod.snd (h t)) j
  · intro t i
    rw [hc]
    exact congrFun (congrArg Prod.fst (h t)) i

/-- Finish an arbitrary family of column tests without introducing any row tests. -/
theorem column_finish [Infinite F] (W : Submodule F (X → Y → F)) (y : H → Y → F)
    (m : ℕ) (bound : finrank F (columnKernel W y) ≤ m) :
    ∃ c : Fin m → Y → F, ∀ M ∈ W, columnEvaluation y M = 0 → columnEvaluation c M = 0 →
      M = 0 := by
  obtain ⟨_,col,detect⟩ := rectangle_test (columnKernel W y) 0 m
    (by simpa only [zero_add, one_mul] using Nat.lt_succ_of_le bound)
  choose c hc using fun t => coefficients (col t)
  refine ⟨c,fun M hM hy h => detect M ⟨hM,hy⟩ (fun t => Fin.elim0 t) ?_⟩
  intro t i
  rw [hc]
  exact congrFun (congrFun h t) i

private theorem expand_pair (x : X → F) (y : Y → F) (L : Dual F ((X → F) × (Y → F))) :
    ∃ (u : X → F) (v : Y → F), ∀ M, L (evaluation x y M) =
      (∑ i, ∑ j, u i * y j * M i j) + ∑ i, ∑ j, x i * v j * M i j := by
  obtain ⟨u,hu⟩ := coefficients (L.comp (LinearMap.inl F _ _))
  obtain ⟨v,hv⟩ := coefficients (L.comp (LinearMap.inr F _ _))
  refine ⟨u,v,fun M => ?_⟩
  have split (a : X → F) (b : Y → F) :
      L (a,b) = (∑ i, u i * a i) + ∑ j, v j * b j := by
    rw [← hu, ← hv]
    change L (a,b) = L (a,0) + L (0,b)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine (split (evaluation x y M).1 (evaluation x y M).2).trans ?_
  congr 1
  · simp only [evaluation, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc]
  · conv_rhs => rw [Finset.sum_comm]
    simp only [evaluation, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, mul_assoc,
      mul_left_comm]

/-- A single linear retraction works for every functional. Thus the separable
extensions on the ambient space can be chosen compatibly, even off `W`. -/
theorem joint_projection [Infinite F] (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (e : ℕ) (bound : finrank F (kernel W x y) ≤ e) :
    ∃ P : (X → Y → F) →ₗ[F] W, (∀ M : W, P M.val = M) ∧
      ∀ f : Dual F W, ∃ (a : Fin (2 + 2 * e.sqrt) → X → F) (b : Fin (2 + 2 * e.sqrt) → Y → F),
        ∀ M, f (P M) = ∑ t, ∑ i, ∑ j, a t i * b t j * M i j := by
  obtain ⟨r,c,detect⟩ := joint_finish W x y e bound
  let R : Fin (e.sqrt + 1) → X → F := Fin.cons x r
  let C : Fin (e.sqrt + 1) → Y → F := Fin.cons y c
  let E := LinearMap.pi fun t => evaluation (R t) (C t)
  have inj : LinearMap.ker (E.domRestrict W) = ⊥ := by
    refine eq_bot_iff.mpr fun M hM => ?_
    have h : ∀ t, evaluation (R t) (C t) M.val = 0 :=
      fun t => congrFun (LinearMap.mem_ker.mp hM) t
    refine Subtype.ext (detect M M.property ?_ ?_)
    · simpa only [R,C,Fin.cons_zero] using h 0
    · intro t
      simpa only [R,C,Fin.cons_succ] using h t.succ
  obtain ⟨g,hg⟩ := (E.domRestrict W).exists_leftInverse_of_injective inj
  refine ⟨g.comp E, fun M => DFunLike.congr_fun hg M, fun f => ?_⟩
  let L := f.comp g
  choose u v huv using fun t => expand_pair (R t) (C t)
    (L.comp (LinearMap.single F (fun _ => (X → F) × (Y → F)) t))
  rw [show 2 + 2 * e.sqrt = (e.sqrt + 1) + (e.sqrt + 1) by omega]
  refine ⟨Fin.append u R, Fin.append C v, fun M => ?_⟩
  change L (E M) = _
  conv_lhs => rw [← Finset.univ_sum_single (E M), map_sum]
  conv_rhs => rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  simp only [Fin.append_left, Fin.append_right]
  exact Finset.sum_congr rfl fun t _ => huv t M

/-- Every functional on `W` is the restriction of at most `2 + 2 √e`
separable terms (with zero terms allowed). -/
theorem joint_dual [Infinite F] (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (e : ℕ) (bound : finrank F (kernel W x y) ≤ e) (f : Dual F W) :
    ∃ (a : Fin (2 + 2 * e.sqrt) → X → F) (b : Fin (2 + 2 * e.sqrt) → Y → F),
      ∀ M : W, f M = ∑ t, ∑ i, ∑ j, a t i * b t j * M.val i j := by
  obtain ⟨P,retract,extend⟩ := joint_projection W x y e bound
  obtain ⟨a,b,h⟩ := extend f
  exact ⟨a,b,fun M => (congrArg f (retract M)).symm.trans (h M.val)⟩

private def coord (p : X × Y) : Dual F (X → Y → F) where
  toFun M := M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem corrected_span (W : Submodule F (X → Y → F)) (P : (X → Y → F) →ₗ[F] W)
    (retract : ∀ M : W, P M.val = M) :
    span F (Set.range fun p : X × Y => (coord p).comp (LinearMap.id - W.subtype.comp P)) =
      W.dualAnnihilator := by
  let T := LinearMap.id - W.subtype.comp P
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    refine (mem_dualAnnihilator _).mpr fun M hM => ?_
    change M p.1 p.2 - (P M).val p.1 p.2 = 0
    rw [show P M = ⟨M,hM⟩ from retract ⟨M,hM⟩, sub_self]
  intro f hf
  choose a ha using fun i => coefficients
    (f.comp (LinearMap.single F (fun _ : X => Y → F) i))
  have expand (M : X → Y → F) : f M = ∑ i, ∑ j, a i j * M i j := by
    conv_lhs => rw [← Finset.univ_sum_single M, map_sum]
    exact Finset.sum_congr rfl fun i _ => ha i (M i)
  have eq : f = ∑ i, ∑ j, a i j • (coord (i,j)).comp T := by
    apply LinearMap.ext
    intro M
    have h : f (T M) = f M := by
      change f (M - (P M).val) = f M
      rw [map_sub, (mem_dualAnnihilator f).mp hf _ (P M).property, sub_zero]
    rw [← h, expand]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (subset_span ⟨(i,j),rfl⟩)

private theorem correction_matrix (p : X × Y) {n : ℕ}
    (a : Fin n → X → F) (b : Fin n → Y → F) :
    ∃ D : Matrix X Y F, D.rank ≤ n + 1 ∧ ∀ M : X → Y → F,
      M p.1 p.2 - (∑ t, ∑ i, ∑ j, a t i * b t j * M i j) = ∑ i, ∑ j, D i j * M i j := by
  let A : Fin (n + 1) → X → F := Fin.cons (fun i => if p.1 = i then 1 else 0) (-a)
  let B : Fin (n + 1) → Y → F := Fin.cons (fun j => if p.2 = j then 1 else 0) b
  let L : Matrix X (Fin (n + 1)) F := Matrix.of fun i t => A t i
  let R : Matrix (Fin (n + 1)) Y F := Matrix.of B
  refine ⟨L * R, (Matrix.rank_mul_le_left L R).trans (L.rank_le_card_width.trans ?_), fun M => ?_⟩
  · exact (Fintype.card_fin _).le
  have swap : (∑ i, ∑ j, (L * R) i j * M i j) =
      ∑ t, ∑ i, ∑ j, A t i * B t j * M i j := by
    simp only [L,R,Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul]
    conv_lhs =>
      enter [2,i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [swap, Fin.sum_univ_succ]
  simp [A,B,ite_mul,sub_eq_add_neg]

/-- Subtract the same retraction from all rank-one coordinate evaluations.
The corrected matrices span the full annihilator and have rank at most
`3 + 2 √e`, not merely a bound on their number of distinct coordinates. -/
theorem joint_corrections [Infinite F] (W : Submodule F (X → Y → F)) (x : X → F) (y : Y → F)
    (e : ℕ) (bound : finrank F (kernel W x y) ≤ e) :
    ∃ C : X × Y → Dual F (X → Y → F), span F (Set.range C) = W.dualAnnihilator ∧
      ∀ p, ∃ (a : Fin (2 + 2 * e.sqrt) → X → F) (b : Fin (2 + 2 * e.sqrt) → Y → F)
        (D : Matrix X Y F), D.rank ≤ 3 + 2 * e.sqrt ∧ ∀ M,
          C p M = M p.1 p.2 - (∑ t, ∑ i, ∑ j, a t i * b t j * M i j) ∧
          C p M = ∑ i, ∑ j, D i j * M i j := by
  obtain ⟨P,retract,extend⟩ := joint_projection W x y e bound
  refine ⟨_,corrected_span W P retract, fun p => ?_⟩
  obtain ⟨a,b,h⟩ := extend ((coord p).comp W.subtype)
  obtain ⟨D,rank,eq⟩ := correction_matrix p a b
  refine ⟨a,b,D,by omega,fun M => ?_⟩
  have hc := congrArg (M p.1 p.2 - ·) (h M)
  exact ⟨hc,hc.trans (eq M)⟩

#check joint_finish
#print axioms joint_finish
#check column_finish
#print axioms column_finish
#check joint_projection
#print axioms joint_projection
#check joint_dual
#print axioms joint_dual
#check joint_corrections
#print axioms joint_corrections

end SliceCore.Block.JointKernel
