module

public import MultiAnchorAlt
public import MultiAnchorSites

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {J W R : Type*} [CommRing R] {m : ℕ}

def expand (M : Matrix J J (Matrix W W R)) : Matrix (J × W) (J × W) R :=
  Matrix.of fun x y => M x.1 y.1 x.2 y.2

theorem expand_mul [Fintype J] [Fintype W] (M N : Matrix J J (Matrix W W R)) :
    expand M * expand N = expand (M * N) := by
  ext x y
  simp only [Matrix.mul_apply,expand,of_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem expand_one [DecidableEq J] [DecidableEq W] [Fintype W] :
    expand (1 : Matrix J J (Matrix W W R)) = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases e : i = j <;> simp [expand,Matrix.one_apply,e]

section
variable {S : Type*} [Ring S]

def skew : Matrix Bool Bool S := Matrix.of fun x y => if x = y then 0 else if x then -1 else 1

theorem skew_square : (skew : Matrix Bool Bool S) * -skew = 1 := by
  ext x y; cases x <;> cases y <;> simp [skew,Matrix.mul_apply]

def schur (A B : Fin m → S) : Matrix (Label m) (Label m) S :=
  Matrix.of fun x y => match x,y with
  | .inl i,.inl j => A i * B j - A j * B i
  | .inl i,.inr false => -B i
  | .inl i,.inr true => A i
  | .inr false,.inl j => B j
  | .inr true,.inl j => -A j
  | .inr b,.inr a => skew b a

/-- Block elimination over the site matrix ring, with no division. -/
theorem schur_inv (A B : Fin m → S) (comm : ∀ i j, i ≠ j → Commute (A i) (B j))
    (sqC : ∀ i, (A i * B i - B i * A i)^2 = -1) : ∃ D, schur A B * D = 1 := by
  let X : Matrix (Fin m) Bool S := Matrix.of fun i b => if b then B i else A i
  let C := diagonal fun i => A i * B i - B i * A i
  let L : Matrix (Label m) (Label m) S := fromBlocks 1 X 0 1
  let D : Matrix (Label m) (Label m) S := fromBlocks (-C) 0 0 skew
  let U : Matrix (Label m) (Label m) S := fromBlocks 1 0 Xᵀ 1
  have eq : schur A B = L * D * U := by
    simp only [L,D,U,fromBlocks_multiply,one_mul,mul_one]
    ext x y
    rcases x with i|(_|_) <;> rcases y with j|(_|_)
    · by_cases h : j = i
      · subst j
        simp [schur,C,Matrix.mul_apply,X,skew,sub_eq_add_neg,add_comm]
      · simp [schur,C,Matrix.mul_apply,X,skew,Ne.symm h,(comm j i h).eq,sub_eq_add_neg,add_comm]
    all_goals simp [schur,Matrix.mul_apply,X,skew]
  have ci : -C * C = 1 := by
    rw [neg_mul,show C * C = -1 from ?_,neg_neg]
    unfold C; rw [diagonal_mul_diagonal]; simp only [← sq,sqC]
    ext i j; by_cases e : i = j <;> simp [e]
  have li : L * fromBlocks 1 (-X) 0 1 = 1 := by simp [L,fromBlocks_multiply,fromBlocks_one]
  have di : D * fromBlocks C 0 0 (-skew) = 1 := by
    unfold D; rw [fromBlocks_multiply,skew_square,ci]; simp [fromBlocks_one]
  have ui : U * fromBlocks 1 0 (-Xᵀ) 1 = 1 := by simp [U,fromBlocks_multiply,fromBlocks_one]
  refine ⟨fromBlocks 1 0 (-Xᵀ) 1 * (fromBlocks C 0 0 (-skew) * fromBlocks 1 (-X) 0 1),?_⟩
  rw [eq,mul_assoc (L * D),← mul_assoc U,ui,one_mul,mul_assoc L,← mul_assoc D,di,one_mul,li]

end

def localAlt (T : Tile m R) : Matrix (Label m × Binary m) (Label m × Binary m) R :=
  Matrix.of fun x y => ∑ a, ∑ b, kernel x.1 y.1 a b * T a b x.2 y.2

set_option maxHeartbeats 600000 in
theorem local_inv (A B : Fin m → Matrix (Binary m) (Binary m) R)
    (comm : ∀ i j, i ≠ j → Commute (A i) (B j)) (sqC : ∀ i, (A i * B i - B i * A i)^2 = -1) :
    ∃ D, localAlt (join A B) * D = 1 := by
  obtain ⟨D,inv⟩ := schur_inv A B comm sqC
  have eq : localAlt (join A B) = expand (schur A B) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    rcases x with i|(_|_) <;> rcases y with j|(_|_) <;>
      simp [localAlt,Fintype.sum_option,kernel,pick,tag,join,expand,schur,sub_mul,ite_mul,
        sum_sub_distrib,skew]
  exact ⟨expand D,by rw [eq,expand_mul,inv,expand_one]⟩

end Anchor.Multi
end
