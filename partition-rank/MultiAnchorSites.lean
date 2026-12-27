module

public import MultiAnchorModel
public import Mathlib.Algebra.QuadraticAlgebra.Defs

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {I R : Type*} {m : ℕ} [CommRing R]

abbrev Binary (m : ℕ) := Fin m → Fin 2

def tensor {D : I → Type*} [Fintype I] (M : ∀ i, Matrix (D i) (D i) R) :
    Matrix (∀ i, D i) (∀ i, D i) R := Matrix.of fun u v => ∏ i, M i (u i) (v i)

section
variable [Fintype I] {D : I → Type*}

theorem tensor_mul [DecidableEq I] [∀ i, Fintype (D i)] (M N : ∀ i, Matrix (D i) (D i) R) :
    tensor M * tensor N = tensor (fun i => M i * N i) := by
  ext u v
  simp only [Matrix.mul_apply,tensor,of_apply,Fintype.prod_sum,prod_mul_distrib]

theorem tensor_one [∀ i, DecidableEq (D i)] :
    tensor (fun i => (1 : Matrix (D i) (D i) R)) = 1 := by
  ext u v
  simp [tensor,Matrix.one_apply,Fintype.prod_boole,funext_iff]

end

def site (i : Fin m) (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Binary m) (Binary m) R :=
  tensor fun k => if k = i then M else 1

theorem site_apply (i : Fin m) (M : Matrix (Fin 2) (Fin 2) R) (u v : Binary m) :
    site i M u v = M (u i) (v i) * ∏ k ∈ univ.erase i, (1 : Matrix (Fin 2) (Fin 2) R) (u k) (v k) := by
  unfold site tensor
  rw [of_apply,← mul_prod_erase _ _ (mem_univ i)]
  simp only [↓reduceIte]
  congr 1; apply prod_congr rfl; intro k hk
  simp [(mem_erase.mp hk).1]

theorem site_mul (i : Fin m) (M N : Matrix (Fin 2) (Fin 2) R) :
    site i M * site i N = site i (M * N) := by
  unfold site; rw [tensor_mul]; congr 1; funext k; by_cases h : k = i <;> simp [h]

theorem site_sub (i : Fin m) (M N : Matrix (Fin 2) (Fin 2) R) :
    site i M - site i N = site i (M - N) := by
  ext u v; simp only [Matrix.sub_apply,site_apply,sub_mul]

theorem site_neg (i : Fin m) : site i (-1 : Matrix (Fin 2) (Fin 2) R) = -1 := by
  have h : site i (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
    simpa only [site,ite_self] using (tensor_one (R := R) (D := fun _ : Fin m => Fin 2))
  rw [← h]; ext u v; simp only [site_apply,Matrix.neg_apply,neg_mul]

theorem site_comm (i j : Fin m) (ne : i ≠ j) (M N : Matrix (Fin 2) (Fin 2) R) :
    Commute (site i M) (site j N) := by
  rw [commute_iff_eq]; unfold site; rw [tensor_mul,tensor_mul]
  congr 1; funext k; by_cases h : k = i <;> simp [h,ne]

def bit (b : Fin 2) : R := if b = 0 then 1 else 0

theorem site_eigen (i : Fin m) (M : Matrix (Fin 2) (Fin 2) R)
    (U : Fin m → Matrix (Fin 2) (Fin 2) R) (h : M * U i = U i * diagonal bit) :
    site i M * tensor U = tensor U * diagonal (fun l => bit (l i)) := by
  unfold site; rw [tensor_mul]; ext u l; rw [Matrix.mul_diagonal]
  have entry (k : Fin m) : ((if k = i then M else 1) * U k) (u k) (l k) =
      U k (u k) (l k) * (if k = i then bit (l k) else 1) := by
    by_cases hk : k = i <;> simp [hk,h]
  simp only [tensor,of_apply,entry,prod_mul_distrib,Fintype.prod_ite_eq']

abbrev Tile (m : ℕ) (R : Type*) := Option (Fin m) → Option (Fin m) → Matrix (Binary m) (Binary m) R

def mark (l : Binary m) (x : Option (Fin m)) : R := x.elim 1 (fun j => bit (l j))

def join (A B : Fin m → Matrix (Binary m) (Binary m) R) : Tile m R :=
  fun x y => x.elim 1 A * y.elim 1 B

/-- The commutator squares to minus the identity even though a binary
site has only two eigenlines over the coefficient ring. -/
theorem binary_sites (c : R) (hc : c * c = c - 1) (m : ℕ) :
    ∃ A B : Fin m → Matrix (Binary m) (Binary m) R,
      (∀ i j, i ≠ j → Commute (A i) (B j)) ∧
      (∀ i, (A i * B i - B i * A i)^2 = -1) ∧
      ∀ z : Fin m → Bool, ∃ U V : Matrix (Binary m) (Binary m) R,
        ∀ x y, Side z true x → Side z false y → ∀ u v,
          join A B x y u v = ∑ l, mark l x * mark l y * U u l * V l v := by
  let P := diagonal (bit (R := R))
  let Q := !![c,1;1,1-c]
  let L := !![c,1;1,-c]
  let D := !![1,1-c;1-c,-1]
  have dual : L * D = 1 := by
    ext i j; rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [L,D,mul_sub,hc]; ring
  have eigen : Q * L = L * P := by
    ext i j; rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [L,Q,P,bit,sub_mul,hc]
  have sqr : (P * Q - Q * P)^2 = -1 := by
    rw [sq]; ext i j; rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp only [P,Matrix.sub_apply,diagonal_mul,mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [Q,bit]
  refine ⟨fun i => site i P,fun i => site i Q,fun i j h => site_comm i j h _ _,?_,?_⟩
  · intro i; rw [site_mul,site_mul,site_sub,sq,site_mul,← sq,sqr,site_neg]
  intro z
  let U (i) := if z i then (1 : Matrix (Fin 2) (Fin 2) R) else L
  let V (i) := if z i then (1 : Matrix (Fin 2) (Fin 2) R) else D
  have inv : tensor U * tensor V = 1 := by
    rw [tensor_mul,← tensor_one (R := R) (D := fun _ : Fin m => Fin 2)]
    congr 1; funext i; cases h : z i <;> simp [U,V,h,dual]
  refine ⟨tensor U,tensor V,?_⟩
  intro x y hx hy u v
  have a : x.elim 1 (fun i => site i P) * tensor U = tensor U * diagonal (fun l => mark l x) := by
    cases x with
    | none => simp [mark]
    | some i => exact site_eigen i _ U (by simp [U,show z i = true from hx,P])
  have b : y.elim 1 (fun i => site i Q) * tensor U = tensor U * diagonal (fun l => mark l y) := by
    cases y with
    | none => simp [mark]
    | some i => exact site_eigen i _ U (by simp [U,show z i = false from hy,eigen,P])
  have e : join (fun i => site i P) (fun i => site i Q) x y =
      tensor U * diagonal (fun l => mark l x * mark l y) * tensor V := by
    unfold join
    rw [← diagonal_mul_diagonal,← mul_assoc,← a,mul_assoc _ (tensor U),← b,mul_assoc,mul_assoc,inv,mul_one]
  rw [e,Matrix.mul_apply]; apply sum_congr rfl; intro l _; rw [mul_diagonal,mul_comm (tensor U u l)]

end Anchor.Multi
end
