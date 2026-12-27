module

public import AnchorPrice

@[expose] public section
noncomputable section
namespace Anchor
open Classical Matrix Finset

variable {I W F : Type*} [Field F] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {t : ℕ}

def extend (A : I → Matrix W W F) : Option I → Matrix W W F
  | none => 1
  | some i => A i

def pair (A B : I → Matrix W W F) : Array I W F := fun x y => extend A x * extend B y

/-- Centering both pure factors at the private labels is block Gaussian
elimination on the two anchor rows and columns of the alternating matrix. -/
theorem lower (A B : I → Matrix W W F)
    (comm : ∀ i j, i ≠ j → Commute (A i) (B j))
    (sqC : ∀ i, (A i * B i - B i * A i)^2 = -1)
    (U : Array I W F) (cost : Price U t) (agree : ∀ x y, Spec x y → U x y = pair A B x y) :
    Fintype.card W * (Fintype.card I + 2) ≤ 2 * t := by
  obtain ⟨a,b,c,d,eq⟩ := cost
  let L (p : Fin t → Option I → F) (i) : Matrix W (Fin t) F := of fun u l => p l i * c l u
  let R (p : Fin t → Option I → F) (i) : Matrix (Fin t) W F := of fun l v => p l i * d l v
  have prod (x y) : L a x * R b y = U x y := by
    ext u v; rw [eq,Matrix.mul_apply]
    apply sum_congr rfl; intro l _; simp only [L,R,of_apply]; ac_rfl
  have swap (x y) : L b x * R a y = U y x := by
    ext u v; rw [eq,Matrix.mul_apply]
    apply sum_congr rfl; intro l _; simp only [L,R,of_apply]; ac_rfl
  have first (x) : U x none = extend A x := by
    rw [agree _ _ (by cases x <;> trivial),pair,extend,mul_one]
  have second (y) : U none y = extend B y := by
    rw [agree _ _ (by cases y <;> trivial),pair,extend,one_mul]
  let X : I ⊕ Bool → Matrix W (Fin t ⊕ Fin t) F
    | .inl i => fromCols (L b (some i) - B i * L b none) (-(L a (some i) - A i * L a none))
    | .inr false => fromCols (L b none) 0
    | .inr true => fromCols 0 (L a none)
  let Y : I ⊕ Bool → Matrix (Fin t ⊕ Fin t) W F
    | .inl i => fromRows (R a (some i) - R a none * A i) (R b (some i) - R b none * B i)
    | .inr false => fromRows (R a none) 0
    | .inr true => fromRows 0 (R b none)
  let C : I ⊕ Bool → Matrix W W F := Sum.elim (fun i => A i * B i - B i * A i) (fun _ => 1)
  have ordinary (i j) : X (.inl i) * Y (.inl j) = U (some j) (some i) - B i * A j -
      (U (some i) (some j) - A i * B j) := by
    simp only [X,Y,fromCols_mul_fromRows,Matrix.neg_mul,Matrix.sub_mul,
      Matrix.mul_sub,← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc (B i) (L b none) (R a _),Matrix.mul_assoc (A i) (L a none) (R b _),
      prod,swap,first,second,extend,mul_one,sub_self,neg_zero,sub_zero,← sub_eq_add_neg]
  have prodXY (i j) : X i * Y j = if i = j then C i else 0 := by
    rcases i with i|(_|_) <;> rcases j with j|(_|_)
    · rw [ordinary]
      by_cases e : i = j
      · subst j; simp [C]
      · simp [e,agree (some i) (some j) e,agree (some j) (some i) (Ne.symm e),pair,extend,
          (comm j i (Ne.symm e)).eq]
    all_goals simp [X,Y,C,fromCols_mul_fromRows,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_assoc _ (L _ none) _,← Matrix.mul_assoc (L _ none) (R _ none) _,prod,swap,
      first,second,extend]
  let D : I ⊕ Bool → Matrix W W F := Sum.elim (fun i => -(A i * B i - B i * A i)) (fun _ => 1)
  have inv : C * D = 1 := by
    funext x; cases x with
    | inl i => simp only [Pi.mul_apply,Pi.one_apply,C,D,Sum.elim_inl,Matrix.mul_neg,← sq,sqC,neg_neg]
    | inr b => simp [C,D]
  let P : Matrix (W × (I ⊕ Bool)) (Fin t ⊕ Fin t) F := of fun x => X x.2 x.1
  let Q : Matrix (Fin t ⊕ Fin t) (W × (I ⊕ Bool)) F := of fun l x => Y x.2 l x.1
  have fac : P * Q = blockDiagonal C := by
    ext ⟨u,i⟩ ⟨v,j⟩
    change (X i * Y j) u v = _
    rw [prodXY]
    by_cases e : i = j
    · subst j; simp
    · rw [ite_eq_right e,blockDiagonal_apply_ne _ _ _ e]; rfl
  have one : P * (Q * blockDiagonal D) = 1 := by
    rw [← Matrix.mul_assoc,fac,← blockDiagonal_mul]
    exact (congrArg blockDiagonal inv).trans blockDiagonal_one
  have bound := (rank_mul_le_left P (Q * blockDiagonal D)).trans (rank_le_card_width P)
  rw [one,rank_one,Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,Fintype.card_bool,
    Fintype.card_fin,← two_mul] at bound
  exact bound

end Anchor
end
