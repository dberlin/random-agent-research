module

public import MultiAnchorTile
public import MultiAnchorBorder

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset QuadraticAlgebra

abbrev Coeff (F : Type*) [Field F] := QuadraticAlgebra F (-1) 1

variable {F : Type*} [Field F]

def rho : Coeff F →+* Matrix (Fin 2) (Fin 2) F where
  toFun z := !![z.re,-z.im;z.im,z.re+z.im]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' := by
    intros; ext i j; rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring

def embed (F : Type*) [Field F] : F →+* Coeff F := algebraMap F _

theorem scalar (a : F) : rho (embed F a) = a • (1 : Matrix (Fin 2) (Fin 2) F) := by
  change !![a,-(0:F);0,a+0] = _
  ext i j; fin_cases i <;> fin_cases j <;> simp

variable {I : Type} [Fintype I] {n : I → ℕ}

abbrev Bits (n : I → ℕ) := ∀ i, Binary (n i)
abbrev Space (n : I → ℕ) := Bits n × Fin 2
abbrev Test (n : I → ℕ) := ∀ i, Label (n i) × Binary (n i)

def assemble (A : ∀ i, Tile (n i) (Coeff F)) : Tensor n (Space n) F :=
  fun p => Matrix.of fun u v => rho (∏ i, A i (p.1 i) (p.2 i) (u.1 i) (v.1 i)) u.2 v.2

theorem assemble_one (A : ∀ i, Tile (n i) (Coeff F)) (one : ∀ i, A i none none = 1) :
    assemble A (base n) = 1 := by
  ext ⟨u,a⟩ ⟨v,b⟩
  have h := congrArg (fun M : Matrix (Bits n) (Bits n) (Coeff F) => M u v)
    (tensor_one (D := fun i => Binary (n i)) (R := Coeff F))
  simp only [tensor,of_apply] at h
  simp only [assemble,base,one,of_apply,h]
  by_cases e : u = v <;> simp [Matrix.one_apply,e]

theorem assemble_price (A : ∀ i, Tile (n i) (Coeff F))
    (P : ∀ i, Option (Fin (n i)) → Option (Fin (n i)) → Prop) (t : I → ℕ)
    (h : ∀ i, LocalWords (embed F) (A i) (P i) (t i)) :
    Presents (assemble A) (fun p => ∀ i, P i (p.1 i) (p.2 i)) (2 * ∏ i, t i) := by
  choose a b c d eq using h
  let J := Fin 2 × (∀ i, Fin (t i))
  have size : Fintype.card J = 2 * ∏ i, t i := by simp [J,Fintype.card_pi]
  rw [← size]
  apply Presents.of_index (fun l : J => ⟨fun i => a i (l.2 i),fun i => b i (l.2 i),
    fun u => rho (∏ i, c i (l.2 i) (u.1 i)) u.2 l.1,fun v => rho (∏ i, d i (l.2 i) (v.1 i)) l.1 v.2⟩)
  intro p hp u v
  simp only [assemble,of_apply,fun i => eq i _ _ (hp i),Fintype.prod_sum,prod_mul_distrib,
    ← map_prod,map_sum,Matrix.sum_apply,J,Fintype.sum_prod_type,Term.eval]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [map_mul,map_mul,scalar,Matrix.smul_mul,one_mul,Matrix.smul_mul,Matrix.smul_apply,
    smul_eq_mul,Matrix.mul_apply,mul_sum]
  apply sum_congr rfl; intro j _; simp only [mul_assoc]

def select (j : Test n × Fin 2) : Row n × Space n := (fun i => (j.1 i).1,(fun i => (j.1 i).2,j.2))

theorem assemble_inv (A : ∀ i, Tile (n i) (Coeff F)) (inv : ∀ i, ∃ D, localAlt (A i) * D = 1) :
    ∃ D, minor select (assemble A) * D = 1 := by
  choose D hD using inv
  let M := tensor fun i => localAlt (A i)
  have invM : M * tensor D = 1 := by
    unfold M; rw [tensor_mul]; simp only [hD]; exact tensor_one
  have e : minor select (assemble A) = expand (M.map rho) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    rw [minor_entry]
    let z := fun (i : I) (a b : Option (Fin (n i))) => A i a b (x i).2 (y i).2
    have t := distribute z (fun i => (x i).1) (fun i => (y i).1)
    change _ = rho (∏ i, ∑ a, ∑ b, kernel (x i).1 (y i).1 a b * z i a b) u v
    rw [← t,map_sum,Matrix.sum_apply]
    apply sum_congr rfl; intro p _
    rw [map_mul,← map_weight (embed F),scalar,Matrix.smul_mul,one_mul,Matrix.smul_apply,smul_eq_mul]
    rfl
  refine ⟨expand ((tensor D).map rho),?_⟩
  rw [e,expand_mul]
  have prod : M.map rho * (tensor D).map rho = (1 : Matrix (Test n) (Test n) (Matrix (Fin 2) (Fin 2) F)) := by
    ext i j : 1
    have t := congrArg (fun B : Matrix (Test n) (Test n) (Coeff F) => rho (B i j)) invM
    simpa only [Matrix.mul_apply,Matrix.map_apply,map_sum,map_mul,Matrix.one_apply,apply_ite rho,map_one,map_zero] using t
  rw [prod,expand_one]

end Anchor.Multi
end
