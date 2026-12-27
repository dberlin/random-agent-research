module

public import PurePad

@[expose] public section
noncomputable section
namespace PureWords
open Classical Matrix Finset

variable {I W J F : Type*} [Field F] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype J] {t : ℕ}

def filtered (A B : I → Matrix W W F) (f : I → I → F) (i j : I) (u v : W) :=
  f i j * (A i * B j) u v

/-- The polynomial filter enters only through a scalar factorization. The
commutator need only be invertible, and commutation is used exclusively
at off-diagonal pairs surviving the filter. No missing block is read. -/
theorem filtered_lower (A B : I → Matrix W W F) (f : I → I → F)
    (a b : J → I → F) (fac : ∀ i j, f i j = ∑ l, a l i * b l j)
    (symm : ∀ i j, f i j = f j i)
    (comm : ∀ i j, i ≠ j → f i j ≠ 0 → Commute (A i) (B j))
    (inv : ∀ i, ∃ D : Matrix W W F, (f i i • (A i * B i - B i * A i)) * D = 1)
    (h : BorderAt (filtered A B f) t) :
    Fintype.card W * Fintype.card I ≤ 2*t + 2*(Fintype.card W * Fintype.card J) := by
  let φ := algebraMap F (AlgebraicClosure F)
  let L (M : I → Matrix W W F) : Matrix (W × I) (W × J) (AlgebraicClosure F) :=
    Matrix.of fun x y => φ (a y.2 x.2 * M x.2 x.1 y.1)
  let R (M : I → Matrix W W F) : Matrix (W × J) (W × I) (AlgebraicClosure F) :=
    Matrix.of fun x y => φ (b x.2 y.2 * M y.2 x.1 y.1)
  have prod (M N : I → Matrix W W F) (u v : W) (i j : I) :
      (L M * R N) (u,i) (v,j) = φ (f i j * (M i * N j) u v) := by
    rw [Matrix.mul_apply,fac,Matrix.mul_apply,Fintype.sum_prod_type,mul_sum,map_sum]
    apply sum_congr rfl; intro w _
    rw [sum_mul,map_sum]
    apply sum_congr rfl; intro l _
    simp only [L,R,of_apply,← map_mul]
    congr 1; ac_rfl
  let P := fromCols (L A) (-(L B))
  let Q := fromRows (R B) (R A)
  rw [← Fintype.card_prod (α := W) (β := J),two_mul (Fintype.card (W × J)),← Fintype.card_sum]
  apply border_obstruction _ h P Q
  let D := fun i => f i i • (A i * B i - B i * A i)
  have eq : P * Q - alt (project φ (filtered A B f)) = blockDiagonal (fun i => (D i).map φ) := by
    simp only [P,Q,fromCols_mul_fromRows,Matrix.neg_mul,← sub_eq_add_neg]
    ext ⟨u,i⟩ ⟨v,j⟩
    simp only [Matrix.sub_apply,prod,alt,of_apply]
    by_cases e : i = j
    · subst j; rw [sub_self,sub_zero,blockDiagonal_apply_eq]
      simp [D,mul_sub]
    · rw [blockDiagonal_apply_ne _ _ _ e]
      simp only [entry,dite_eq_left e,dite_eq_left (Ne.symm e),project,filtered,symm j i]
      by_cases z : f i j = 0
      · simp [z]
      · rw [(comm j i (Ne.symm e) (by rwa [symm j i])).eq,sub_self]
  rw [eq]
  choose U hu using inv
  have inverse : (fun i => (D i).map φ) * (fun i => (U i).map φ) = (1 : I → Matrix W W (AlgebraicClosure F)) := by
    funext i
    ext u v
    have he := congrArg (fun M : Matrix W W F => φ (M u v)) (hu i)
    simpa only [Pi.mul_apply,Pi.one_apply,D,Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,
      Matrix.one_apply,apply_ite φ,map_one,map_zero] using he
  have right := congrArg blockDiagonal inverse
  change blockDiagonal (fun i => (D i).map φ * (U i).map φ) =
    blockDiagonal (fun _ : I => (1 : Matrix W W (AlgebraicClosure F))) at right
  rw [blockDiagonal_mul] at right
  have det := congrArg Matrix.det (right.trans blockDiagonal_one)
  rw [det_mul,det_one] at det
  exact left_ne_zero_of_mul (det.trans_ne one_ne_zero)

end PureWords
end
