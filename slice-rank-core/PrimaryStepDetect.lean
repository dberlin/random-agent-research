module

public import PrimaryStepCopy

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.PrimaryBuild
open Classical Finset

variable {I F K L T : Type} {X Y Z : I → Type} {A : Finset I} {d : I}
  [Field F] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (Z i)]
  {e : ∀ i, Y i → X i} {a : ∀ i, Z i → X i}
  {φ : ((∀ i, Y i) → F) →ₗ[F] F} {ψ : ((∀ i, Z i) → F) →ₗ[F] F}
  {row : (∀ i, Y i) → F} {normal : (∀ i, Z i) → F}

def link (e : ∀ i, Y i → X i) (a : ∀ i, Z i → X i) (A : Finset I)
    (row : (∀ i, Y i) → F) (normal : (∀ i, Z i) → F) (x : ∀ i, X i) :=
  copy e A row x - copy a A normal x

/-- The old annihilator need not be normalized. Scale the auxiliary one instead. -/
def detect (e : ∀ i, Y i → X i) (a : ∀ i, Z i → X i) (z : X d)
    (φ : ((∀ i, Y i) → F) →ₗ[F] F) (ψ : ((∀ i, Z i) → F) →ₗ[F] F) (row : (∀ i, Y i) → F) :=
  φ.comp (restrictAt e z) + φ row • ψ.comp (restrictAt a z)

omit [∀ i, Nonempty (Y i)] [∀ i, Nonempty (Z i)] in
theorem detect_apply (z : X d) (f : (∀ i, X i) → F) :
    detect e a z φ ψ row f = φ (restrictAt e z f) + φ row * ψ (restrictAt a z f) := rfl

omit [∀ i, Nonempty (Z i)] in
theorem detects (hd : d ∉ A) (ie : ∀ i ∈ A, Function.Injective (e i))
    (sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w) (ne : A.Nonempty) (z : X d)
    (dr : Dep A row) (nz : φ row ≠ 0) (ψ : ((∀ i, Z i) → F) →ₗ[F] F) :
    detect e a z φ ψ row (fun x => copy e A row x * (if x d = z then 1 else 0)) ≠ 0 := by
  let f (x : ∀ i, X i) := copy e A row x * (if x d = z then 1 else 0)
  have old : restrictAt e z f = row := by
    funext y
    change copy e A row (viewAt e z y) * (if viewAt e z y d = z then 1 else 0) = row y
    rw [on_copy hd ie z dr]; simp [viewAt]
  have aux : restrictAt a z f = 0 := by
    funext y
    exact mul_eq_zero_of_left (off_copy hd sep z (Subset.refl A) ne row y) _
  rw [detect_apply z f,old,aux,map_zero,mul_zero,add_zero]
  exact nz

variable [Fintype I]

theorem kill_link (hd : d ∉ A) (ie : ∀ i ∈ A, Function.Injective (e i))
    (ia : ∀ i ∈ A, Function.Injective (a i)) (sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w)
    (same : ∀ i, i ∉ A → ∀ y w, e i y = a i w)
    (ne : A.Nonempty) (z : X d) (φ : ((∀ i, Y i) → F) →ₗ[F] F)
    (dr : Dep A row) (dn : Dep A normal) (hn : ψ normal = 1)
    {u : (∀ i, X i) → F} (du : Dep (univ \ A) u) :
    detect e a z φ ψ row (fun x => link e a A row normal x * u x) = 0 := by
  let f (x : ∀ i, X i) := link e a A row normal x * u x
  -- Freeze all dummy axes identically in the two sector views.
  let s := u (viewAt a z (Classical.arbitrary _))
  have eo (y : ∀ i, Y i) : u (viewAt e z y) = s := by
    apply du
    intro i hi
    by_cases h : i = d
    · subst i; simp [viewAt]
    · simp only [viewAt,Function.update_of_ne h]
      exact same i (mem_sdiff.mp hi).2 _ _
  have ea (y : ∀ i, Z i) : u (viewAt a z y) = s := by
    rw [← eo (Classical.arbitrary _)]
    apply du
    intro i hi
    by_cases h : i = d
    · subst i; simp [viewAt]
    · simp only [viewAt,Function.update_of_ne h]
      exact (same i (mem_sdiff.mp hi).2 _ _).symm
  have old : restrictAt e z f = s • row := by
    funext y
    change (copy e A row (viewAt e z y) - copy a A normal (viewAt e z y)) * u (viewAt e z y) = s * row y
    rw [on_copy hd ie z dr,off_copy hd (fun i h w v => (sep i h v w).symm) z (Subset.refl A) ne,
      eo,sub_zero,mul_comm]
  have aux : restrictAt a z f = -(s • normal) := by
    funext y
    change (copy e A row (viewAt a z y) - copy a A normal (viewAt a z y)) * u (viewAt a z y) = -(s * normal y)
    rw [off_copy hd sep z (Subset.refl A) ne,on_copy hd ia z dn,ea,zero_sub,neg_mul,mul_comm]
  rw [detect_apply z f,old,aux,map_neg,map_smul,map_smul,hn,smul_eq_mul,smul_eq_mul,mul_one,
    mul_neg,mul_comm,add_neg_cancel]

variable [Fintype K] [Fintype L] [Fintype T]
  {c : K → Cut I} {b : L → Cut I} {g : K → (∀ i, Y i) → F} {h : L → (∀ i, Z i) → F}

theorem kill_all (hd : d ∉ A) (ie : ∀ i ∈ A, Function.Injective (e i))
    (ia : ∀ i ∈ A, Function.Injective (a i)) (sep : ∀ i ∈ A, ∀ y w, e i y ≠ a i w)
    (same : ∀ i, i ∉ A → ∀ y w, e i y = a i w)
    (ne : A.Nonempty) (z : X d)
    (dr : Dep A row) (dn : Dep A normal) (hn : ψ normal = 1)
    (ec : ∀ k, (c k).fixed ⊆ A) (eb : ∀ k, (b k).fixed ⊆ A)
    (dg : Fixed c g) (dh : Fixed b h) (kg : ∀ u, Free c u → φ (eval g u) = 0)
    (kh : ∀ u, Free b u → ψ (eval h u) = 0)
    {B : T → (∀ i, X i) → F} (zero : ∀ j x, x d = z → B j x = 0)
    {C D : Cut I} (hc : C.fixed = A)
    (u : K ⊕ L ⊕ Unit ⊕ T → (∀ i, X i) → F)
    (du : Free (Sum.elim c (Sum.elim b (Sum.elim (fun _ => C) (fun _ => D)))) u) :
    detect e a z φ ψ row (eval (Sum.elim (copied e c g) (Sum.elim (copied a b h)
      (Sum.elim (fun _ => link e a A row normal) B))) u) = 0 := by
  let U := fun k => u (.inl k)
  let V := fun k => u (.inr (.inl k))
  let W := u (.inr (.inr (.inl ())))
  let R := fun k => u (.inr (.inr (.inr k)))
  have old : detect e a z φ ψ row (eval (copied e c g) U) = 0 := by
    rw [detect_apply,restrict_copied hd ie z ec dg,restrict_other hd sep z ec,
      kg _ (view_free e z (fun k => du (.inl k) : Free c U)),map_zero,mul_zero,add_zero]
  have aux : detect e a z φ ψ row (eval (copied a b h) V) = 0 := by
    rw [detect_apply,restrict_copied hd ia z eb dh,
      restrict_other hd (fun i hi y w => (sep i hi w y).symm) z eb,
      kh _ (view_free a z (fun k => du (.inr (.inl k)) : Free b V)),map_zero,mul_zero,add_zero]
  have dW : Dep (univ \ A) W := by
    rw [← hc]; exact du (.inr (.inr (.inl ())))
  have bridge := kill_link hd ie ia sep same ne z φ dr dn hn dW
  have tail : detect e a z φ ψ row (eval B R) = 0 := by
    have off {Q : I → Type} (m : ∀ i, Q i → X i) : restrictAt m z (eval B R) = 0 := by
      funext y
      refine sum_eq_zero fun i _ => ?_
      exact mul_eq_zero_of_left (zero i (viewAt m z y) (by simp [viewAt])) _
    rw [detect_apply,off,off,map_zero,map_zero,mul_zero,add_zero]
  rw [eval_split,eval_split,eval_split,map_add,map_add,map_add,old,aux,tail]
  have eq : eval (fun _ : Unit => link e a A row normal) (fun k => u (.inr (.inr (.inl k)))) =
      (fun x => link e a A row normal x * W x) := by
    funext x; simp [eval,W]
  rw [eq,bridge,add_zero,add_zero,add_zero]

end SliceCore.Block.Joint.TwoList.PrimaryBuild
