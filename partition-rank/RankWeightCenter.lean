module

public import RankWeight
public import RankDiagonal

@[expose] public section
noncomputable section
namespace PartitionRank.Weight
open Classical Finset GraphWitness Chart MvPolynomial

variable {k p : ℕ} {J E X F : Type*} [Field F] [Fintype X] [Fintype J]
variable (T : Table k X F) (S : System k J X F)

def test (R : Finset X) (z : Fin k → X → F) := ∏ b ∈ R, value T z b

omit [Fintype J] in
theorem symbolic (R : Finset X) (z : Fin k → X → F) (t : Fin k)
    (L : (X → F) →ₗ[F] X → F) : ∃ q : MvPolynomial X F, q.totalDegree ≤ R.card ∧
      ∀ y, eval y q = test T R (Function.update z t (L y)) := by
  let U := Function.update (fun i x => (C (z i x) : MvPolynomial X F)) t (Thin.linear L)
  let f (b : X) := ∑ w, C (T b w) * ∏ i, U i (w i)
  have deg (b : X) : (f b).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro w _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    have bound (i : Fin k) : (U i (w i)).totalDegree ≤ if i = t then 1 else 0 := by
      by_cases he : i = t
      · simpa [U,he] using Thin.degree_linear L (w t)
      · simp [U,he]
    exact (sum_le_sum fun i _ => bound i).trans (by simp)
  refine ⟨∏ b ∈ R, f b,(totalDegree_finsetProd _ _).trans ?_,?_⟩
  · simpa using sum_le_sum (s := R) (fun b _ => deg b)
  · intro y
    have e (i : Fin k) (x : X) : eval y (U i x) = Function.update z t (L y) i x := by
      by_cases he : i = t <;> simp [U,he,Thin.eval_linear]
    simp only [f,test,value,map_prod,map_sum,map_mul,eval_C,e]

variable (l r : E → Option (Fin k))

def feasible (A : Option (Fin k) → Set X) (a : Fin k → X → F) :=
  Admissible l r A ∧ System.Supported (A ∘ some) a ∧ S.Solves (RingHom.id F) a

omit [Fintype J] in
theorem maximize_weight (bound : ∀ A a, feasible S l r A a → (active T a (A none)).card ≤ p) :
    ∃ A a, feasible S l r A a ∧ (active T a (A none)).card ≤ p ∧
      ∀ B b, feasible S l r B b → (active T b (B none)).card ≤ (active T a (A none)).card := by
  let P (n : ℕ) := ∃ A a, feasible S l r A a ∧ (active T a (A none)).card = n
  have ok : feasible S l r (fun _ => ∅) 0 := ⟨fun _ => by simp,fun _ _ _ => rfl,S.zero⟩
  have hp : P (active T 0 ∅).card := ⟨_,_,ok,rfl⟩
  obtain ⟨A,a,h,eq⟩ := Nat.findGreatest_spec (bound _ _ ok) hp
  refine ⟨A,a,h,bound A a h,?_⟩
  intro B b hb
  rw [eq]
  exact Nat.le_findGreatest (bound B b hb) (show P _ from ⟨B,b,hb,rfl⟩)

/-- Delete the old row witnesses and all the thinned support labels from
*every* axis. No choice made below depends on the new box or solution. -/
theorem center [Fintype F] (hq : k ≤ Fintype.card F) (hj : Fintype.card J ≤ p)
    (bound : ∀ A a, feasible S l r A a → (active T a (A none)).card ≤ p) :
    ∃ (L : Finset X) (a : Fin k → X → F), L.card ≤ (2*k+1)*p ∧
      ∀ B, Admissible l r B → (∀ i x, x ∈ B i → x ∉ L) → ∀ z,
        System.Supported (B ∘ some) z → (S.refineAt a).Solves (RingHom.id F) z →
        (active T z (B none)).card * (Fintype.card F-k) ≤ k*p := by
  obtain ⟨A,w,⟨ha,hw,sol⟩,size,best⟩ := maximize_weight T S l r bound
  let R := active T w (A none)
  have ne : test T R w ≠ 0 := prod_ne_zero_iff.mpr (fun _ hb => (active_iff.mp hb).2)
  obtain ⟨a,supp,hs,good,small⟩ := S.thin _ _ hw sol _ ne _ (symbolic T R) univ
  choose P hp off using fun i => small i (mem_univ _)
  let L := R ∪ univ.biUnion P
  let C : Option (Fin k) → Set X := fun i => Option.elim i (↑R) (fun j => A (some j) ∩ ↑(P j))
  have sub (i) : C i ⊆ A i := by
    cases i with
    | none => exact fun _ h => (active_iff.mp h).1
    | some i => exact Set.inter_subset_left
  have old (i x) (h : x ∈ C i) : x ∈ L := by
    cases i with
    | none => exact mem_union_left _ h
    | some i => exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h.2⟩)
  have adm : Admissible l r C := fun e => (ha e).mono (sub _) (sub _)
  have hR : active T a (C none) = R := by
    ext x; rw [active_iff]
    exact ⟨And.left,fun h => ⟨h,prod_ne_zero_iff.mp good x h⟩⟩
  refine ⟨L,a,?_,?_⟩
  · have sum : ∑ i, (P i).card ≤ k * (p+p) := by
      simpa using sum_le_sum (s := univ) (fun i _ => (hp i).trans (Nat.add_le_add hj size))
    exact (card_union_le _ _).trans ((Nat.add_le_add size (card_biUnion_le.trans sum)).trans_eq
      (by ring))
  intro B hb fresh z hz hzsol
  have enlarged := adjoin_fresh adm hb old fresh
  have dis : Disjoint (C none) (B none) := Set.disjoint_left.mpr
    fun x h h' => fresh _ x h' (old _ x h)
  have max (t : F) : (active T (fun i x => t*z i x + a i x) (C none ∪ B none)).card ≤
      (active T a (C none)).card := by
    rw [hR]
    refine best _ _ ⟨enlarged,?_,S.refined hs hzsol (fun _ => t)⟩
    intro i x h
    have hb' : x ∉ B (some i) := fun m => h (Or.inr m)
    have zer : a i x = 0 := by
      by_cases m : x ∈ A (some i)
      · exact off i x (fun u => h (Or.inl ⟨m,u⟩))
      · exact supp i x m
    change t * z i x + a i x = 0
    rw [hz i x hb',zer,mul_zero,add_zero]
  apply (new_support T a z _ _ dis hq max).trans
  rw [hR]; exact Nat.mul_le_mul_left _ size

end PartitionRank.Weight
end
