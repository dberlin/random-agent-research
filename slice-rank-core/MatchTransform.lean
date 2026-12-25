module

public import MatchTensor
public import MatchLower

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset MvPolynomial

variable {r t : ℕ} {U G D J F : Type} [Field F] (P : Design r t U G D)

private theorem input_prod (z : J × Label r t G D) (u : Fin r → Input r t U D) :
    monomialOn F (@erase (Option (Fin r)) (fun _ _ => Classical.propDecidable _) univ none)
      (join z u) =
      ∏ i, (X (inputVar (G := G) J (i,u i)) : Poly (Alphabet r t U G D J) F) := by
  symm
  apply prod_bij (fun i _ => some i)
  · simp
  · exact fun _ _ _ _ h => Option.some.inj h
  · rintro (_ | i) h
    · simp at h
    · exact ⟨i,mem_univ _,rfl⟩
  · intros; rfl

variable [Fintype U] [Fintype G] [Fintype D] [Fintype J]

/-- Evaluate a point on the fibre with the specified output. The monomial
uses only the input variables, independently of the output copy. -/
private theorem pulse (z : J × Label r t G D) (u : Fin r → Input r t U D) (a : F) :
    transform none z (fun x : Point r t U G D J => if arg x = u then a else 0) =
      C a * ∏ i, (X (inputVar (G := G) J (i,u i)) : Poly (Alphabet r t U G D J) F) := by
  unfold transform
  rw [sum_eq_single (join z u)]
  · simp only [ite_eq_left (show join z u none = z from rfl),
      ite_eq_left (show arg (join z u) = u from rfl)]
    exact congrArg (C a * ·) (input_prod z u)
  · intro x _ ne
    by_cases h : x none = z
    · have hu : arg x ≠ u := by
        intro e
        apply ne
        funext i
        cases i with
        | none => exact h
        | some i => exact congrFun e i
      simp [hu]
    · simp [h]
  · simp

private theorem fibre_add (z : J × Label r t G D) (T A B : Point r t U G D J → F)
    (eq : ∀ x, out x = z → T x = A x + B x) :
    transform none z T = transform none z A + transform none z B := by
  unfold transform
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : x none = z
  · rw [eq x h]
    simp only [ite_eq_left h,map_add,add_mul]
  · simp [h]

theorem transform_weighted (hr : 3 ≤ r) (w : J → F) (j : J) (z : Label r t G D) :
    let ι := inputVar (r := r) (t := t) (U := U) (G := G) (D := D) J
    transform none (j,z) (P.weighted hr w) =
      C (w j) * ((∏ i, X (ι (i, P.left hr z i))) +
        ((P.right z).map (fun u => ∏ i, X (ι (i,u i)))).getD 0) := by
  let A (x : Point r t U G D J) := if arg x = P.left hr z then w j else 0
  let B (x : Point r t U G D J) := if P.right z = some (arg x) then w j else 0
  have eq (x) (h : out x = (j,z)) : P.weighted hr w x = A x + B x := by
    simp [weighted,cell,h,A,B,mul_add]
  dsimp only
  rw [fibre_add (j,z) _ A B eq, mul_add]
  congr 1
  · exact pulse (j,z) _ _
  · cases e : P.right z with
    | none => simp [B,e,transform]
    | some u =>
      have be : B = fun x => if arg x = u then w j else 0 := by
        funext x; simp [B,e,eq_comm]
      rw [be]
      exact pulse (j,z) u (w j)

/-- A single nonzero coefficient recovers the row ideal of the design.
The allowed partitions need not themselves be bipartitions. -/
theorem weighted_lower {b : ℕ} {R : Set (Pattern (Option (Fin r)))}
    (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : P.Priced b) (hm : P.marked.Nonempty)
    {w : J → F} (hw : w ≠ 0) : b + fee r t D ≤ rank hR (P.weighted hr w) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  obtain ⟨z₀,_⟩ := hm
  let x₀ : Point r t U G D J := join (j,.inl z₀) (P.left hr (.inl z₀))
  obtain ⟨Q,prime,mem,height⟩ := row_prime_height none x₀ proper (ranked hR (P.weighted hr w))
  apply P.lower_height hr ht hp (inputVar (G := G) J) prime height
  intro z
  have h := mem (j,z)
  rw [P.transform_weighted hr w j z] at h
  exact (prime.mem_or_mem h).resolve_left
    (Q.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr (show w j ≠ 0 from hj)).map C))

#check weighted_lower
#print axioms weighted_lower
#check transform_weighted
#print axioms transform_weighted
end SliceCore.Block.Rectangular.MonomialCover.Design
