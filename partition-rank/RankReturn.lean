module

public import RankCenter
public import RankMinors

@[expose] public section
noncomputable section
namespace PartitionRank.Center
open Classical Finset MvPolynomial Probe Contract

variable {X F J : Type*} [Field F] {k : ℕ} [Fintype J] [Fintype X]

def embed (k : ℕ) (J X F : Type*) [Field F] : F →+* RatFamily (Vars k J X) F :=
  (algebraMap (Poly k J X F) (RatFamily (Vars k J X) F)).comp C

def probe (v : Fin k → J → RatFamily (Vars k J X) F) (i : Fin k) (x : X) :=
  center i x + ∑ j, v i j * column i j x

theorem univ_eq {Y : Type*} {a b : Fintype Y} : @univ Y a = @univ Y b := by
  rw [Subsingleton.elim a b]

private theorem cleared (T : (Slot (Fin k) → X) → F)
    (v : Fin k → J → RatFamily (Vars k J X) F) (d : Poly k J X F)
    (P : Fin k → J → Poly k J X F) (hp : ∀ i j, liftPoly (P i j) = liftPoly d * v i j)
    (x : Slot (Fin k) → X) :
    liftPoly (table T (affine d P) x) = (liftPoly d)^k *
      matrix (embed k J X F) (probe v) T (x none) (x (some none)) := by
  let φ := algebraMap (Poly k J X F) (RatFamily (Vars k J X) F)
  have eq (i : Fin k) (b : X) : φ (affine d P i b) = φ d * probe v i b := by
    have e (j : J) : φ (P i j) = φ d * v i j := hp i j
    simp only [affine,map_add,map_sum,map_mul,e,probe,center,column,indet,mul_add,mul_sum,
      mul_assoc]
    rfl
  change φ _ = φ d ^ k * _
  rw [table,matrix,map_sum,mul_sum]
  apply sum_congr univ_eq
  intro y _
  rw [map_mul,map_prod]
  simp only [eq,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [mul_left_comm]
  rfl

omit [Fintype J] [Fintype X] in
private theorem split_cost {L : Type*} [Fintype L] (a : Vars k J X → F)
    (d : Poly k J X F) (A : X → L → Poly k J X F) (B : L → X → Poly k J X F) :
    Cost (fun x : Slot (Fin k) → X => eval a ((deriv k J X F).mixed (roles k) x
      (∑ l, (d^k * A (x none) l) * B l (x (some none))))) (Fintype.card L * 2^k) := by
  have aux (s : Finset L) :
      Cost (fun x : Slot (Fin k) → X => ∑ l ∈ s, eval a ((deriv k J X F).mixed (roles k) x
        ((d^k * A (x none) l) * B l (x (some none))))) (s.card * 2^k) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty,card_empty,Nat.zero_mul]; exact Cost.zero
    | insert l s hl ih =>
      have hL : On ({none} : Set (Slot (Fin k))) (fun x => d^k * A (x none) l) :=
        fun _ _ e => congrArg (fun b => d^k * A b l) (e none rfl)
      have hR : On ({some none} : Set (Slot (Fin k))) (fun x => B l (x (some none))) :=
        fun _ _ e => congrArg (B l) (e _ rfl)
      have hf (i : Slot (Fin k)) (hi : i ∈ roles k) :
          i ∉ ({none} : Set (Slot (Fin k))) ∧ i ∉ ({some none} : Set (Slot (Fin k))) := by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
        simp [role]
      have term := (deriv k J X F).split (eval a) (roles k) (distinct k)
        (Set.singleton_nonempty none) (Set.singleton_nonempty (some none))
        (Set.disjoint_singleton.mpr (by simp)) hf hL hR
      rw [length] at term
      simp only [sum_insert hl,card_insert_of_notMem hl,Nat.add_mul,Nat.one_mul]
      rw [Nat.add_comm (s.card * _)]
      exact term.add ih
  simp only [Directions.mixed_sum,map_sum]
  exact aux univ

/-- Matrix recovery for generic affine probes. Denominators are cleared
simultaneously and normalized at one ground-field point. A single extra
scalar correction accounts for their variation, without quotient calculus. -/
theorem return_edge [Infinite F] (T : (Slot (Fin k) → X) → F)
    (v : Fin k → J → RatFamily (Vars k J X) F) {m : ℕ} {U V : Set X}
    (h : ∃ M, Outer M m ∧ ∀ i ∈ U, ∀ j ∈ V, i ≠ j →
      M i j = matrix (embed k J X F) (probe v) T i j) :
    ∃ B, Cost B (m * 2^k + (k*Fintype.card J + 1)*(2^k-1)) ∧
      ∀ x : Slot (Fin k) → X, x none ∈ U → x (some none) ∈ V →
        x none ≠ x (some none) → B x = T x := by
  obtain ⟨M,hm,matchM⟩ := h
  obtain ⟨L,instL,A,B,hL,eq⟩ := hm.factor
  let Y := (Fin k × J) ⊕ ((X × L) ⊕ (L × X))
  let f : Y → RatFamily (Vars k J X) F := Sum.elim (fun j => v j.1 j.2)
    (Sum.elim (fun y => A y.1 y.2) (fun y => B y.1 y.2))
  obtain ⟨a,d,P,hd,hp⟩ := normalize f
  let W (i : Fin k) (j : J) := P (.inl (i,j))
  let C (i : X) (l : L) := P (.inr (.inl (i,l)))
  let D (l : L) (i : X) := P (.inr (.inr (l,i)))
  have hw (i : Fin k) (j : J) : liftPoly (W i j) = liftPoly d * v i j := hp (.inl (i,j))
  let φ := algebraMap (Poly k J X F) (RatFamily (Vars k J X) F)
  have hc (i : X) (l : L) : φ (C i l) = φ d * A i l := hp (.inr (.inl (i,l)))
  have hb (l : L) (i : X) : φ (D l i) = φ d * B l i := hp (.inr (.inr (l,i)))
  let R (x : Slot (Fin k) → X) := ∑ l, (d^k * C (x none) l) * D l (x (some none))
  have he (x : Slot (Fin k) → X) (hu : x none ∈ U) (hv : x (some none) ∈ V)
      (ne : x none ≠ x (some none)) : R x = d^2 * table T (affine d W) x := by
    apply IsFractionRing.injective (Poly k J X F) (RatFamily (Vars k J X) F)
    change φ (R x) = φ _
    have clear : φ (table T (affine d W) x) = φ d ^ k *
        matrix (embed k J X F) (probe v) T (x none) (x (some none)) := cleared T v d W hw x
    rw [map_mul,clear,← matchM _ hu _ hv ne,eq,Matrix.mul_apply,mul_sum,mul_sum]
    unfold R
    rw [map_sum]
    apply sum_congr rfl
    intro l _
    simp only [map_mul,map_pow,hc,hb]
    ring
  have c := (split_cost a d C D).mono (Nat.mul_le_mul_right _ hL)
  have e := error a d hd W T
  refine ⟨_,c.add e.neg,?_⟩
  intro x hu hv ne
  change eval a ((deriv k J X F).mixed (roles k) x (R x)) +
    -(eval a ((deriv k J X F).mixed (roles k) x (d^2 * table T (affine d W) x)) - T x) = T x
  rw [he x hu hv ne,← sub_eq_add_neg,sub_sub_cancel]

end PartitionRank.Center
end
