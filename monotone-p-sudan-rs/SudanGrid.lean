module
public import SudanCore
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped Classical
namespace Sudan

/-- Uniformity of a surjective additive statistic, by translation of each fiber. -/
theorem uniform_stat {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A → B) (lin : ∀ x y, f (x+y) = f x + f y)
    (onto : Function.Surjective f) (z : B) :
    Law.uniform.pr (fun x => f x = z) = 1 / Fintype.card B := by
  let D := Law.uniform (α := A)
  have eq (b : B) : D.pr (fun x => f x = b) = D.pr (fun x => f x = z) := by
    obtain ⟨y,hy⟩ := onto (b-z)
    change (∑ x, hit (f x = b)) / _ = (∑ x, hit (f x = z)) / _
    congr 1
    symm
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ ?_
    intro x
    change hit (f x = z) = hit (f (x+y) = b)
    rw [lin,hy,← add_sub_assoc,sub_eq_iff_eq_add,add_comm b z,add_left_inj]
  have tot : (∑ b : B, D.pr (fun x => f x = b)) = 1 := by
    unfold Law.pr
    rw [← D.sum univ (fun b x => hit (f x = b))]
    simp [hit,D.const]
  rw [sum_congr rfl (fun b _ => eq b),sum_const,nsmul_eq_mul,card_univ] at tot
  exact (eq_div_iff (by positivity : (Fintype.card B : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans tot)

abbrev Grid (K : Type) := K × K
abbrev Msg (K : Type) (d : ℕ) := Fin (d+1) → K

def cutoff (Q d : ℕ) := Q^2 / (3*d)

variable {K : Type} [Field K] {d : ℕ}

def poly (u : Msg K d) : K[X] := ((degreeLTEquiv K (d+1)).symm u).val

theorem poly_le (u : Msg K d) : (poly u).natDegree ≤ d := by
  have h : poly u ∈ degreeLT K (d+1) := ((degreeLTEquiv K (d+1)).symm u).property
  rw [degreeLT_succ_eq_degreeLE,mem_degreeLE] at h
  exact natDegree_le_iff_degree_le.mpr h

theorem poly_onto (P : K[X]) (hp : P.natDegree ≤ d) : ∃ u : Msg K d, poly u = P := by
  have h : P ∈ degreeLT K (d+1) := by
    rw [degreeLT_succ_eq_degreeLE,mem_degreeLE]
    exact natDegree_le_iff_degree_le.mp hp
  exact ⟨degreeLTEquiv K _ ⟨P,h⟩,by simp [poly]⟩

variable [Fintype K] [DecidableEq K]
def graph (P : K[X]) : Finset (Grid K) := univ.image (fun a => (a,P.eval a))

@[simp] theorem mem_graph {t : Grid K} {P : K[X]} : t ∈ graph P ↔ P.eval t.1 = t.2 := by
  rcases t with ⟨a,b⟩
  simp [graph]

@[simp] theorem card_graph (P : K[X]) : (graph P).card = Fintype.card K := by
  rw [graph,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]

/-- The nondegenerate branch. The guard and the padding are handled at the
length-indexed interface. -/
def Accept (d : ℕ) (S : Finset (Grid K)) : Prop :=
  cutoff (Fintype.card K) d < S.card ∨ ∃ P : K[X], P.natDegree ≤ d ∧ graph P ⊆ S

theorem monotone_grid (d : ℕ) : Monotone (Accept (K := K) d) := by
  intro x y hxy hx
  rcases hx with h | ⟨P,h,sub⟩
  · exact .inl (h.trans_le (card_le_card hxy))
  · exact .inr ⟨P,h,sub.trans hxy⟩

def yes (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) : Law (Finset (Grid K)) :=
  Law.uniform.map (fun u : Msg K d => graph (poly u))

theorem yes_all : (yes K d).pr (Accept d) = 1 := by
  change Law.uniform.pr (fun u : Msg K d => Accept d (graph (poly u))) = 1
  exact Law.pr_all _ fun u => .inr ⟨poly u,poly_le u,Subset.refl _⟩

/-- Exact probabilities at all sets of at most d+1 coordinates. -/
theorem yes_joint (T : Finset (Grid K)) (ht : T.card ≤ d+1) :
    (yes K d).pr (fun x => T ⊆ x) =
      if Set.InjOn Prod.fst (T : Set (Grid K)) then 1 / (Fintype.card K : ℝ)^T.card else 0 := by
  change Law.uniform.pr (fun u : Msg K d => T ⊆ graph (poly u)) = _
  split
  next hinj =>
    let v : T → K := fun t => t.val.1
    have hv : Set.InjOn v (univ : Finset T) := fun x _ y _ h =>
      Subtype.ext (hinj x.property y.property h)
    let f : Msg K d → (T → K) := fun u t => (poly u).eval (v t)
    have lin (x y : Msg K d) : f (x+y) = f x + f y := by
      funext t; simp [f,poly,eval_add]
    have surj : Function.Surjective f := by
      intro r
      let P := Lagrange.interpolate univ v r
      have hp : P ∈ degreeLT K (d+1) := by
        apply mem_degreeLT.mpr
        apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt r hv)
        rw [card_univ,Fintype.card_coe]
        exact WithBot.coe_le_coe.mpr ht
      refine ⟨degreeLTEquiv K _ ⟨P,hp⟩, ?_⟩
      funext t
      simpa only [f,poly,LinearEquiv.symm_apply_apply] using Lagrange.eval_interpolate_at_node r hv (mem_univ t)
    let z : T → K := fun t => t.val.2
    have eq : (fun u : Msg K d => T ⊆ graph (poly u)) = fun u => f u = z := by
      funext u; apply propext
      exact ⟨fun h => funext fun t => mem_graph.mp (h t.property),
        fun h t ht' => mem_graph.mpr (congrFun h ⟨t,ht'⟩)⟩
    rw [eq,uniform_stat f lin surj]
    simp
  next hn =>
    apply Law.pr_none
    intro u hu
    apply hn
    intro x hx y hy e
    exact Prod.ext e ((mem_graph.mp (hu hx)).symm.trans
      ((congrArg (fun a => (poly u).eval a) e).trans (mem_graph.mp (hu hy))))

theorem yes_bound (T : Finset (Grid K)) (ht : T.card ≤ d+1) :
    (yes K d).pr (fun x => T ⊆ x) ≤ 1 / (Fintype.card K : ℝ)^T.card := by
  rw [yes_joint T ht]; split <;> first | exact le_rfl | positivity

/-- Union bound for graph containment on a product sample. -/
theorem code_tail {p : ℝ} {Y : Law (Finset (Grid K))} (hy : ProductLaw p Y) (d : ℕ) :
    Y.pr (fun y => ∃ P : K[X], P.natDegree ≤ d ∧ graph P ⊆ y) ≤
      (Fintype.card K : ℝ)^(d+1) * p^(Fintype.card K) := by
  refine (Y.union univ (fun u : Msg K d => fun y => graph (poly u) ⊆ y) ?_).trans ?_
  · rintro y ⟨P,hp,sub⟩
    obtain ⟨u,rfl⟩ := poly_onto P hp
    exact ⟨u,mem_univ _,sub⟩
  · simp [hy _,Msg]

end Sudan
