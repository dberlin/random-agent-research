module

public import CoherentBlocks

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled.Coherent
open Matrix Private
open scoped Classical
variable {X Y L R D E : Type} [Fintype L] [Fintype R] [Fintype D] [Fintype E]
    {v : Matrix L R ℂ} {c : ℕ}

private lemma change_basis (e : E ≃ D) : Gate ((1 : Matrix D D ℂ).submatrix e id) := by
  unfold Gate
  rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,Matrix.one_mul,submatrix_id_id]

private lemma rows {Z : Type} [Fintype Z] {ψ : X → Y → Matrix D Z ℂ}
    (h : Reach X Y v c ψ) (e : E ≃ D) :
    Reach X Y v c (fun x y => (ψ x y).submatrix e id) := by
  have g := h.alice (fun _ => (1 : Matrix D D ℂ).submatrix e id) (fun _ => change_basis e)
  have eq (M : Matrix D Z ℂ) : ((1 : Matrix D D ℂ).submatrix e id) * M = M.submatrix e id :=
    one_submatrix_mul e (Equiv.refl D) M
  simpa only [eq] using g

private lemma cols {Z : Type} [Fintype Z] {ψ : X → Y → Matrix Z D ℂ}
    (h : Reach X Y v c ψ) (e : E ≃ D) :
    Reach X Y v c (fun x y => (ψ x y).submatrix id e) := by
  have g := h.bob (fun _ => (1 : Matrix D D ℂ).submatrix e id) (fun _ => change_basis e)
  have eq (M : Matrix Z D ℂ) : M * ((1 : Matrix D D ℂ).submatrix e id)ᵀ = M.submatrix id e := by
    rw [transpose_submatrix,transpose_one]
    exact mul_submatrix_one (Equiv.refl D) e M
  simpa only [eq] using g

variable {T : Type} {A B : T → Type}

/-- Expose the transmitted factor, leaving the summand index local. -/
def outside (A : T → Type) : ((Σ i, A i) × Bool) ≃ (Σ i, A i × Bool) where
  toFun p := ⟨p.1.1,p.1.2,p.2⟩
  invFun p := (⟨p.1,p.2.1⟩,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype T] (μ : Coins T)

lemma transfer (u : ∀ i, Matrix (A i × Bool) (B i) ℂ) :
    (wire ((state μ u).submatrix (outside A) id)).submatrix id (outside B).symm =
      state μ (fun i => wire (u i)) := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b,t⟩
  change state μ u ⟨i,a,t⟩ ⟨j,b⟩ = state μ (fun i => wire (u i)) ⟨i,a⟩ ⟨j,b,t⟩
  unfold state
  by_cases e : i = j
  · subst j
    rw [blockDiagonal'_apply_eq,blockDiagonal'_apply_eq]
    rfl
  rw [blockDiagonal'_apply_ne _ _ _ e,blockDiagonal'_apply_ne _ _ _ e]

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

lemma send {ψ : ∀ i, X → Y → Matrix (A i × Bool) (B i) ℂ}
    (h : Reach X Y v c (fun x y => state μ (fun i => ψ i x y))) :
    Reach X Y v (c+1) (fun x y => state μ (fun i => wire (ψ i x y))) := by
  have g := cols (rows h (outside A)).toBob (outside B).symm
  simpa only [transfer] using g

lemma receive {ψ : ∀ i, X → Y → Matrix (A i) (B i × Bool) ℂ}
    (h : Reach X Y v c (fun x y => state μ (fun i => ψ i x y))) :
    Reach X Y v (c+1) (fun x y => state μ (fun i => (wire (ψ i x y)ᵀ)ᵀ)) := by
  have g := rows (cols h (outside B)).toAlice (outside A).symm
  have e (u : ∀ i, Matrix (A i) (B i × Bool) ℂ) :
      ((wire ((state μ u).submatrix id (outside B))ᵀ)ᵀ).submatrix (outside A).symm id =
        state μ (fun i => (wire (u i)ᵀ)ᵀ) := by
    have a := congrArg Matrix.transpose (transfer μ (fun i => (u i)ᵀ))
    rw [transpose_submatrix,flip] at a
    rw [transpose_submatrix,flip]
    exact a
  simpa only [e] using g

end PartialComposition.Pattern.Entangled.Coherent
