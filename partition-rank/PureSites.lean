module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace PureWords

abbrev SiteWord (n : ℕ) := Fin n → Fin 4

namespace Sites

variable {F : Type*} [CommRing F] {n : ℕ}

-- The local projections are P = diag(1,1,0,0) and Q.  The columns of R are
-- Q e₀, Q e₁, (1-Q) e₀, (1-Q) e₁, and the rows of S are their duals.
private def weight : Fin 4 → F := ![1, 1, 0, 0]

private def Q : Matrix (Fin 4) (Fin 4) F :=
  !![0, -1, 1, 0; 1, 1, 0, 1; 1, 0, 1, 1; 0, 1, -1, 0]

private def R : Matrix (Fin 4) (Fin 4) F :=
  !![0, -1, 1, 1; 1, 1, -1, 0; 1, 0, -1, 0; 0, 1, 0, -1]

private def S : Matrix (Fin 4) (Fin 4) F :=
  !![1, 0, 1, 1; 0, 1, -1, 0; 1, 0, 0, 1; 0, 1, -1, -1]

private theorem dual : (R (F := F)) * S = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [R, S]

private theorem eigen : (Q (F := F)) * R = R * Matrix.diagonal weight := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [Q, R, weight]

private theorem local_square :
    (Matrix.diagonal weight * (Q (F := F)) - Q * Matrix.diagonal weight) ^ 2 = -1 := by
  rw [sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [Q, weight]

private def tensor (M : Fin n → Matrix (Fin 4) (Fin 4) F) :
    Matrix (SiteWord n) (SiteWord n) F :=
  Matrix.of fun u v => ∏ k, M k (u k) (v k)

private theorem tensor_mul (M N : Fin n → Matrix (Fin 4) (Fin 4) F) :
    tensor M * tensor N = tensor (fun k => M k * N k) := by
  ext u v
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

private theorem tensor_one :
    tensor (fun _ : Fin n => (1 : Matrix (Fin 4) (Fin 4) F)) = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensor]
  · have h' : ¬ ∀ i, u i = v i := fun he => h (funext he)
    simp [tensor, Matrix.one_apply, Fintype.prod_boole, h, h']

private def site (i : Fin n) (M : Matrix (Fin 4) (Fin 4) F) :
    Matrix (SiteWord n) (SiteWord n) F :=
  tensor fun k => if k = i then M else 1

private theorem site_apply (i : Fin n) (M : Matrix (Fin 4) (Fin 4) F) (u v : SiteWord n) :
    site i M u v = M (u i) (v i) *
      ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin 4) (Fin 4) F) (u k) (v k) := by
  unfold site tensor
  rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp [(Finset.mem_erase.mp hk).1]

private theorem site_mul (i : Fin n) (M N : Matrix (Fin 4) (Fin 4) F) :
    site i M * site i N = site i (M * N) := by
  unfold site
  rw [tensor_mul]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h]

private theorem site_sub (i : Fin n) (M N : Matrix (Fin 4) (Fin 4) F) :
    site i M - site i N = site i (M - N) := by
  ext u v
  simp only [Matrix.sub_apply, site_apply, sub_mul]

private theorem site_neg_one (i : Fin n) :
    site i (-1 : Matrix (Fin 4) (Fin 4) F) = -1 := by
  have h : site i (1 : Matrix (Fin 4) (Fin 4) F) = 1 := by
    simpa only [site, ite_self] using (tensor_one (F := F) (n := n))
  rw [← h]
  ext u v
  simp only [site_apply, Matrix.neg_apply, neg_mul]

private theorem site_commute (i j : Fin n) (hij : i ≠ j)
    (M N : Matrix (Fin 4) (Fin 4) F) : Commute (site i M) (site j N) := by
  rw [commute_iff_eq]
  unfold site
  rw [tensor_mul, tensor_mul]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h, hij]

private theorem site_square (i : Fin n) :
    (site i (Matrix.diagonal weight) * site i (Q (F := F)) -
      site i Q * site i (Matrix.diagonal weight)) ^ 2 = -1 := by
  rw [site_mul, site_mul, site_sub, sq, site_mul, ← sq, local_square, site_neg_one]

-- Lifting a one-site eigenbasis multiplies each column by its local eigenvalue.
private theorem site_eigen (i : Fin n) (M : Matrix (Fin 4) (Fin 4) F)
    (U : Fin n → Matrix (Fin 4) (Fin 4) F) (h : M * U i = U i * Matrix.diagonal weight) :
    site i M * tensor U = tensor U * Matrix.diagonal (fun l => weight (l i)) := by
  unfold site
  rw [tensor_mul]
  ext u l
  rw [Matrix.mul_diagonal]
  have entry (k : Fin n) :
      ((if k = i then M else 1) * U k) (u k) (l k) =
        U k (u k) (l k) * (if k = i then weight (l k) else 1) := by
    by_cases hk : k = i <;> simp [hk, h]
  simp only [tensor, Matrix.of_apply, entry, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

private theorem factors {W : Type} [Fintype W] [DecidableEq W]
    (A B C D : Matrix W W F) (a b : W → F) (hCD : C * D = 1)
    (hA : A * C = C * Matrix.diagonal a) (hB : B * C = C * Matrix.diagonal b) (u v : W) :
    (A * B) u v = ∑ l, a l * b l * C u l * D l v := by
  have hab : A * B = C * Matrix.diagonal (fun l => a l * b l) * D := by
    calc
      A * B = A * (B * C) * D := by rw [mul_assoc, mul_assoc, hCD, mul_one]
      _ = _ := by rw [hB, ← mul_assoc, hA, mul_assoc C, Matrix.diagonal_mul_diagonal]
  rw [hab, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_diagonal, mul_comm (C u l)]

/-- The same weight works on both axes and for every cut.  The private factors
are columns and dual rows of a single product basis depending only on the cut. -/
theorem exists_cut_sites :
    ∃ (A B : Fin n → Matrix (SiteWord n) (SiteWord n) F) (a : SiteWord n → Fin n → F),
      (∀ i j, i ≠ j → Commute (A i) (B j)) ∧
      (∀ i, (A i * B i - B i * A i) ^ 2 = -1) ∧
      (∀ i j, i ≠ j → (A i * B j) (fun _ => 1) (fun _ => 1) = 1) ∧
      ∀ X : Set (Fin n), ∃ C D : Matrix (SiteWord n) (SiteWord n) F, C * D = 1 ∧
        ∀ i ∈ X, ∀ j ∉ X, ∀ u v,
          (A i * B j) u v = ∑ l, a l i * a l j * C u l * D l v := by
  classical
  refine ⟨fun i => site i (Matrix.diagonal weight), fun i => site i Q,
    fun l i => weight (l i), fun i j h => site_commute i j h _ _, site_square, ?_, ?_⟩
  · intro i j hij
    unfold site
    rw [tensor_mul, tensor, Matrix.of_apply]
    apply Finset.prod_eq_one
    intro k _
    by_cases h : k = i
    · simp [h, hij, weight]
    · by_cases h' : k = j
      · subst k
        simp [h, Q]
      · simp [h, h']
  · intro X
    let U : Fin n → Matrix (Fin 4) (Fin 4) F := fun k => if k ∈ X then 1 else R
    let V : Fin n → Matrix (Fin 4) (Fin 4) F := fun k => if k ∈ X then 1 else S
    have huv : tensor U * tensor V = 1 := by
      rw [tensor_mul, ← tensor_one (F := F) (n := n)]
      congr 1
      funext k
      by_cases h : k ∈ X <;> simp [U, V, h, dual]
    refine ⟨tensor U, tensor V, huv, ?_⟩
    intro i hi j hj u v
    apply factors _ _ _ _ (fun l => weight (l i)) (fun l => weight (l j)) huv
    · apply site_eigen
      simp [U, hi]
    · apply site_eigen
      simp [U, hj, eigen]

/-- Insert the two private identities, keeping the same product basis
and the same distinguished half of its columns at every ordinary site. -/
theorem exists_private_sites :
    ∃ (A B : Fin n → Matrix (SiteWord n) (SiteWord n) F)
      (a : SiteWord n → Option (Fin n) → F),
      (∀ i j, i ≠ j → Commute (A i) (B j)) ∧
      (∀ i, (A i * B i - B i * A i) ^ 2 = -1) ∧
      (∀ l i, 2 ≤ (l i).val → a l (some i) = 0) ∧
      ∀ X : Set (Fin n), ∃ C D : Matrix (SiteWord n) (SiteWord n) F,
        ∀ i j : Option (Fin n), (∀ s, i = some s → s ∈ X) →
          (∀ s, j = some s → s ∉ X) → ∀ u v,
          (i.elim 1 A * j.elim 1 B) u v = ∑ l, a l i * a l j * C u l * D l v := by
  classical
  let A (i : Fin n) := site i (Matrix.diagonal (weight (F := F)))
  let B (i : Fin n) := site i (Q (F := F))
  let a (l : SiteWord n) (i : Option (Fin n)) : F := i.elim 1 (fun j => weight (l j))
  refine ⟨A,B,a,fun i j h => site_commute i j h _ _,site_square,?_,?_⟩
  · intro l i hi
    change weight (l i) = (0:F)
    generalize l i = x at *
    fin_cases x <;> simp [weight] at hi ⊢
  intro X
  let U : Fin n → Matrix (Fin 4) (Fin 4) F := fun k => if k ∈ X then 1 else R
  let V : Fin n → Matrix (Fin 4) (Fin 4) F := fun k => if k ∈ X then 1 else S
  have huv : tensor U * tensor V = 1 := by
    rw [tensor_mul, ← tensor_one (F := F) (n := n)]
    congr 1
    funext k
    by_cases h : k ∈ X <;> simp [U,V,h,dual]
  refine ⟨tensor U,tensor V,?_⟩
  intro i j hi hj u v
  apply factors _ _ _ _ (fun l => a l i) (fun l => a l j) huv
  · cases i with
    | none => simp [a]
    | some k =>
      exact site_eigen k _ U (by simp [U,hi k rfl])
  · cases j with
    | none => simp [a]
    | some k =>
      exact site_eigen k _ U (by simp [U,hj k rfl,eigen])

end Sites

/-- Four-dimensional sites over an arbitrary field, with actual pure factors on
all disjoint boxes, even when both private sides are unrestricted. -/
theorem exists_pure_sites {F : Type*} [Field F] {n : ℕ} :
    ∃ A B : Fin n → Matrix (SiteWord n) (SiteWord n) F,
      (∀ i j, i ≠ j → Commute (A i) (B j)) ∧
      (∀ i, (A i * B i - B i * A i) ^ 2 = -1) ∧
      ∀ X Y : Set (Fin n), Disjoint X Y →
        ∃ (a b : SiteWord n → Fin n → F) (c d : SiteWord n → SiteWord n → F),
          ∀ i ∈ X, ∀ j ∈ Y, ∀ u v,
            (A i * B j) u v = ∑ l, a l i * b l j * c l u * d l v := by
  obtain ⟨A, B, a, hc, hs, _, hcut⟩ := Sites.exists_cut_sites (F := F) (n := n)
  refine ⟨A, B, hc, hs, ?_⟩
  intro X Y hXY
  obtain ⟨C, D, _, h⟩ := hcut X
  exact ⟨a, a, fun l u => C u l, fun l v => D l v,
    fun i hi j hj => h i hi j (hXY.notMem_of_mem_right hj)⟩

end PureWords

end
