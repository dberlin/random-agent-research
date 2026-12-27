module

public import MultiAnchorModel

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

abbrev Label (m : ℕ) := Fin m ⊕ Bool
abbrev Row {I : Type*} (n : I → ℕ) := ∀ i, Label (n i)

variable {I W R : Type*} {n : I → ℕ} {m : ℕ} [CommRing R]

def tag (b : Bool) : Option (Fin m) → Label m
  | none => .inr b
  | some j => .inl j

def pick (x y : Label m) : R := if x = y then 1 else 0

def kernel (x y : Label m) (a b : Option (Fin m)) : R :=
  pick x (tag false a) * pick y (tag true b) - pick y (tag false a) * pick x (tag true b)

variable [Fintype I]

def weight (x y : Row n) (p : Cell n) : R := ∏ i, kernel (x i) (y i) (p.1 i) (p.2 i)

def alt (z : Coord n W → R) (x y : Row n) (u v : W) :=
  ∑ p : {p : Cell n // clear p}, weight x y p.val * z (p,u,v)

theorem alt_full (z : Cell n → R) (x y : Row n) :
    ∑ p : {p : Cell n // clear p}, weight x y p.val * z p.val = ∑ p, weight x y p * z p := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Cell n => clear p) (fun p => weight x y p * z p)]
  symm; apply add_eq_left.mpr
  apply sum_eq_zero
  rintro ⟨p,hp⟩ _
  obtain ⟨i,hi⟩ := not_forall.mp hp
  unfold weight
  have e : kernel (x i) (y i) (p.1 i) (p.2 i) = (0:R) := by
    cases ha : p.1 i <;> cases hb : p.2 i <;> simp [ha,hb,Spec] at hi
    simp [kernel,tag,hi,mul_comm]
  rw [prod_eq_zero (mem_univ i) e,zero_mul]

theorem distribute (z : ∀ i, Option (Fin (n i)) → Option (Fin (n i)) → R) (x y : Row n) :
    (∑ p : Cell n, weight x y p * ∏ i, z i (p.1 i) (p.2 i)) =
      ∏ i, ∑ a, ∑ b, kernel (x i) (y i) a b * z i a b := by
  simp only [Fintype.sum_prod_type,weight,Fintype.prod_sum,prod_mul_distrib]

def plug (b : Bool) (x : Label m) (a : Option (Fin m) → R) := ∑ i, pick x (tag b i) * a i

omit [Fintype I] in
theorem wedge (x y : Label m) (a b : Option (Fin m) → R) :
    (∑ i, ∑ j, kernel x y i j * (a i * b j)) =
      plug false x a * plug true y b - plug false y a * plug true x b := by
  simp only [plug,kernel,sum_mul,mul_sum,← sum_sub_distrib,sub_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  congr 1 <;> ac_rfl

variable {F : Type*} [Field F] {t : ℕ}

def left (w : Term n W F) (x : Row n) (u : W) (z : I → Bool) :=
  (∏ i, if z i then -plug true (x i) (w.b i) else plug false (x i) (w.a i)) * w.c u

def right (w : Term n W F) (y : Row n) (v : W) (z : I → Bool) :=
  (∏ i, if z i then plug false (y i) (w.a i) else plug true (y i) (w.b i)) * w.d v

theorem alt_words (w : Fin t → Term n W F) (x y : Row n) (u v : W) :
    alt (words w) x y u v = ∑ l : Fin t × (I → Bool), left (w l.1) x u l.2 * right (w l.1) y v l.2 := by
  simp only [alt,words,mul_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl; intro l _
  let f (i) (a b : Option (Fin (n i))) := (w l).a i a * (w l).b i b
  rw [alt_full (fun p => (w l).eval univ p u v)]
  simp only [Term.eval,← mul_assoc,← sum_mul]
  rw [distribute f]
  let A := fun (i : I) (z : Bool) => if z then -plug true (x i) ((w l).b i) else plug false (x i) ((w l).a i)
  let B := fun (i : I) (z : Bool) => if z then plug false (y i) ((w l).a i) else plug true (y i) ((w l).b i)
  have h (i) : (∑ a, ∑ b, kernel (x i) (y i) a b * f i a b) = ∑ z, A i z * B i z := by
    rw [wedge (x i) (y i) ((w l).a i) ((w l).b i)]
    simp [A,B,sub_eq_add_neg,mul_comm,add_comm]
  simp only [h,Fintype.prod_sum,prod_mul_distrib,sum_mul,A,B,left,right]
  apply sum_congr rfl; intro z _; ac_rfl

end Anchor.Multi
end
