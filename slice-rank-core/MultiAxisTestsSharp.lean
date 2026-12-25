module

public import MultiAxisTestsFaces
public import MatrixDensity

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Module Finset

variable {F A : Type} [Field F] [Fintype A] {X : A → Type} [∀ a, Fintype (X a)]
  {m d : ℕ}

/-- The actual matrix of a singleton cut, without repeated columns. -/
def flatten (T : Point X → F) (a : A) : Matrix (X a) (Tail X a) F :=
  Matrix.of fun i y => T ((Equiv.piSplitAt a X).symm (i,y))

def tucker (C : Cube A m → F) (U : Param X (Fin m) → F) (z : Point X) : F :=
  ∑ p, C p * entry U p z

omit [∀ a, Fintype (X a)] in
theorem cube_sum (a : A) (f : Cube A m → F) :
    ∑ p, f p = ∑ i, ∑ y, f (insertAt a i y) := by
  rw [← Fintype.sum_prod_type (fun p : Fin m × Face a m => f (insertAt a p.1 p.2))]
  exact (Fintype.sum_equiv (Equiv.piSplitAt a (fun _ => Fin m)).symm _ _ (fun _ => rfl)).symm

omit [∀ a, Fintype (X a)] in
private theorem split_entry (U : Param X (Fin m) → F) (a : A) (i : Fin m) (y : Face a m)
    (v : X a) (w : Tail X a) :
    entry U (insertAt a i y) ((Equiv.piSplitAt a X).symm (v,w)) =
      U ⟨a,i,v⟩ * ∏ b : {b // b ≠ a}, U ⟨b.val,y b,w b⟩ := by
  let e := Equiv.piSplitAt a X
  have h : e.symm (v,w) a = v := congrArg Prod.fst (e.apply_symm_apply (v,w))
  have g (b : {b // b ≠ a}) : e.symm (v,w) b.val = w b :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (v,w))) b
  unfold entry
  rw [prod_axis a, insert_self, h]
  congr 1
  exact prod_congr rfl fun b _ => by rw [insert_other a i y b.val b.property, g]

/-- Every test of the polynomial family has all the required ranks at once. -/
theorem tucker_rank (C : Cube A m → F) (U : Param X (Fin m) → F) (a : A) :
    (flatten (tucker C U) a).rank ≤ m := by
  let L := Matrix.of fun (v : X a) (i : Fin m) => U ⟨a,i,v⟩
  let R := Matrix.of fun (i : Fin m) (w : Tail X a) =>
    ∑ y : Face a m, C (insertAt a i y) * ∏ b : {b // b ≠ a}, U ⟨b.val,y b,w b⟩
  have eq : flatten (tucker C U) a = L * R := by
    ext v w
    simp only [flatten, Matrix.of_apply, tucker, Matrix.mul_apply, L, R, mul_sum]
    rw [cube_sum a]
    refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
    rw [split_entry, mul_left_comm]
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans (Fintype.card_fin _).le)

/-- Sharpness on any axis set with at least two axes. All `d` generators
have the same free axis, and the dual values are a square minor on that cut. -/
theorem sharp (F : Type) [Field F] (a b : A) (ne : b ≠ a) (d : ℕ) :
    ∃ B : Fin d × Fin d → (A → Fin d) → F, LinearIndependent F B ∧ Sparse B d ∧
      ∃ p : MvPolynomial (Fin d × Fin d) F, p ≠ 0 ∧
        ∀ T : (A → Fin d) → F, (flatten T a).rank < d →
          MvPolynomial.eval (fun n => pair T (B n)) p = 0 := by
  let E := Equiv.piSplitAt a (fun _ => Fin d)
  let k : Fin d → Face a d := fun j _ => j
  let z := fun n : Fin d × Fin d => E.symm (n.1,k n.2)
  have inj : Function.Injective z := by
    intro i j eq
    have h := E.symm.injective eq
    have fst := congrArg Prod.fst h
    have snd := congrArg Prod.snd h
    exact Prod.ext fst (congrFun snd ⟨b,ne⟩)
  let B : Fin d × Fin d → (A → Fin d) → F := fun n => Pi.single (z n) 1
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro v hv n
    have h := congrFun hv (z n)
    simpa [Finset.sum_apply, B, Pi.single_apply, inj.eq_iff] using h
  · refine ⟨fun j => .free a (fun y => if k j = y then 1 else 0), 0, fun n =>
      ⟨fun j i => if j = n.2 then (if n.1 = i then 1 else 0) else 0, 0, fun w => ?_⟩⟩
    simp only [Generator.term]
    have h : z n = w ↔ n.1 = w a ∧ k n.2 = dropAxis a w := by
      rw [show z n = w ↔ (n.1,k n.2) = E w from E.symm_apply_eq, Prod.mk.injEq]
      rfl
    rw [sum_eq_single n.2]
    · simp only [B, Pi.single_apply, eq_comm (a := w), h, zero_mul, zero_add, ite_true]
      split_ifs <;> simp_all
    · intro i _ hi; simp [hi]
    · simp
  · obtain ⟨p,hp,van⟩ := square_obstruction F d
    refine ⟨p,hp,fun T ht => ?_⟩
    have eq : (fun n => pair T (B n)) = (fun n : Fin d × Fin d =>
        ((flatten T a).submatrix id k) n.1 n.2) := by
      funext n
      simp [pair, B, Pi.single_apply, flatten, z, E]
    rw [eq]
    exact van _ (lt_of_le_of_lt (Matrix.rank_submatrix_le _ _ _) ht)

#check tucker_rank
#print axioms tucker_rank
#check sharp
#print axioms sharp
end SliceCore.Block.MultiAxis
