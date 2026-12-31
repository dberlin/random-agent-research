module

public import EntangledWire

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open Finset
open scoped Matrix Classical
variable {A B C D E X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  {c : ℕ} {v : Matrix A B ℂ} {ψ : X → Y → Matrix C D ℂ}

/-- The common initial amplitudes stay between the two operators. In
    particular no bound on the Schmidt rank enters the transcript count. -/
def Expansion (v : Matrix A B ℂ) (c : ℕ) (ψ : X → Y → Matrix C D ℂ) :=
  ∃ (T : Type) (_ : Fintype T), Fintype.card T = 2^c ∧
    ∃ (U : T → X → Matrix C A ℂ) (V : T → Y → Matrix D B ℂ),
      (∀ i x, Short (U i x)) ∧ (∀ i y, Short (V i y)) ∧
      ∀ x y, ψ x y = ∑ i, U i x * v * (V i y)ᵀ

lemma initial (v : Matrix A B ℂ) : Expansion v 0 (fun (_ : X) (_ : Y) => v) := by
  refine ⟨Unit,inferInstance,by simp,fun _ _ => 1,fun _ _ => 1,
    fun _ _ => identity,fun _ _ => identity,fun _ _ => ?_⟩
  rw [Fintype.sum_unique,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]

lemma Expansion.swap (h : Expansion v c ψ) :
    Expansion vᵀ c (fun y x => (ψ x y)ᵀ) := by
  obtain ⟨T,inst,n,U,V,hu,hv,e⟩ := h
  refine ⟨T,inst,n,V,U,hv,hu,fun y x => ?_⟩
  dsimp only
  rw [e,Matrix.transpose_sum]
  exact sum_congr rfl fun _ _ => by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

lemma Expansion.left (h : Expansion v c ψ) (L : X → Matrix E C ℂ) (ok : ∀ x, Short (L x)) :
    Expansion v c (fun x y => L x * ψ x y) := by
  obtain ⟨T,inst,n,U,V,hu,hv,e⟩ := h
  refine ⟨T,inst,n,fun t x => L x * U t x,V,fun t x => Short.comp (ok x) (hu t x),hv,fun x y => ?_⟩
  dsimp only
  rw [e,Matrix.mul_sum]
  simp only [Matrix.mul_assoc]

lemma Expansion.right (h : Expansion v c ψ) (R : Y → Matrix E D ℂ) (ok : ∀ y, Short (R y)) :
    Expansion v c (fun x y => ψ x y * (R y)ᵀ) := by
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using (h.swap.left R ok).swap

lemma Expansion.transfer {φ : X → Y → Matrix (C × Bool) D ℂ} (h : Expansion v c φ) :
    Expansion v (c+1) (fun x y => wire (φ x y)) := by
  obtain ⟨T,inst,n,U,V,hu,hv,e⟩ := h
  refine ⟨Bool × T,inferInstance,?_,fun t x => cut C t.1 * U t.2 x,
    fun t y => (cut D t.1)ᴴ * V t.2 y,fun t x => Short.comp (cut_short C t.1) (hu t.2 x),
    fun t y => Short.comp (Short.adjoint (cut_short D t.1)) (hv t.2 y),?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,n,pow_succ,mul_comm]
  · intro x y
    dsimp only
    rw [wire_split,e,Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]

lemma Expansion.receive {φ : X → Y → Matrix C (D × Bool) ℂ} (h : Expansion v c φ) :
    Expansion v (c+1) (fun x y => (wire (φ x y)ᵀ)ᵀ) := by
  simpa only [Matrix.transpose_transpose] using h.swap.transfer.swap

end PartialComposition.Pattern.Entangled
