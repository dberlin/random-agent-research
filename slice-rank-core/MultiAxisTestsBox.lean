module

public import MultiAxisTestsRank
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Module Finset

variable {F A L N I Y : Type} [Field F] [Fintype A] {X : A → Type} [∀ a, Fintype (X a)]
  {d m : ℕ}

abbrev Point {A : Type} (X : A → Type) := ∀ a, X a
abbrev Tail {A : Type} (X : A → Type) (a : A) := ∀ j : {j // j ≠ a}, X j.val
abbrev Param {A : Type} (X : A → Type) (L : Type) := Σ a, L × X a

def dropAxis (a : A) (z : Point X) : Tail X a := fun j => z j.val

def entry (x : Param X L → F) (p : A → L) (z : Point X) : F := ∏ a, x ⟨a,p a,z a⟩

def pair (g h : Point X → F) : F := ∑ z, g z * h z

/-- A fully fixed tensor, or a tensor on the complement of one axis. -/
inductive Generator {A : Type} (X : A → Type) (F : Type)
  | fixed (g : Point X → F)
  | free (a : A) (g : Tail X a → F)

abbrev Generator.Coeff : Generator X F → Type
  | .fixed _ => F
  | .free a _ => X a → F

def Generator.term : (G : Generator X F) → G.Coeff → Point X → F
  | .fixed g, c, z => c * g z
  | .free a g, u, z => u (z a) * g (dropAxis a z)

/-- Membership of a family in a common sum, with an optional extra line. -/
def Sparse (B : N → Point X → F) (d : ℕ) : Prop :=
  ∃ (G : Fin d → Generator X F) (extra : Point X → F),
    ∀ n, ∃ (u : ∀ j, (G j).Coeff) (c : F), ∀ z,
      B n z = c * extra z + ∑ j, (G j).term (u j) z

theorem prod_axis (a : A) (f : A → F) :
    ∏ j, f j = f a * ∏ j : {j // j ≠ a}, f j.val := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ a)]
  congr 1
  exact Finset.prod_subtype (p := fun j => j ≠ a) (univ.erase a) (fun j => by simp) f

theorem split_pair (x : Param X L → F) (p : A → L) (a : A)
    (u : X a → F) (g : Tail X a → F) :
    pair (entry x p) (fun z => u (z a) * g (dropAxis a z)) =
      (∑ v, x ⟨a,p a,v⟩ * u v) *
        ∑ w : Tail X a, (∏ j : {j // j ≠ a}, x ⟨j.val,p j.val,w j⟩) * g w := by
  let e := Equiv.piSplitAt a X
  let h := fun r : X a × Tail X a => (x ⟨a,p a,r.1⟩ * u r.1) *
    ((∏ j : {j // j ≠ a}, x ⟨j.val,p j.val,r.2 j⟩) * g r.2)
  trans ∑ r, h r
  · refine Fintype.sum_equiv e _ _ fun z => ?_
    unfold entry
    rw [prod_axis a]
    change _ = (x ⟨a,p a,z a⟩ * u (z a)) *
      ((∏ j : {j // j ≠ a}, x ⟨j.val,p j.val,z j.val⟩) * g (dropAxis a z))
    dsimp only
    ac_rfl
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [h, Finset.mul_sum]

private theorem block_factor (x : Param X L → F) (p : I → Y → A → L)
    (c : A → Option (Fin m) → L) (cover : ∀ i y a, ∃ t, c a t = p i y a)
    (G : Generator X F) :
    ∃ W : Option (Fin m) → I → Y → F, ∀ u : G.Coeff, ∃ b : Option (Fin m) → F, ∀ i y,
      pair (entry x (p i y)) (G.term u) = ∑ k, b k * W k i y := by
  cases G with
  | fixed g =>
    refine ⟨fun _ i y => pair (entry x (p i y)) g, fun u =>
      ⟨fun k => if k = none then u else 0, fun i y => ?_⟩⟩
    rw [sum_eq_single none]
    · simp only [Generator.term, pair, ite_true, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · intro k _ hk; simp [hk]
    · simp
  | free a g =>
    choose t ht using cover
    let H := fun i y => ∑ w : Tail X a,
      (∏ b : {b // b ≠ a}, x ⟨b.val,p i y b.val,w b⟩) * g w
    refine ⟨fun k i y => if k = t i y a then H i y else 0, fun u =>
      ⟨fun k => ∑ v, x ⟨a,c a k,v⟩ * u v, fun i y => ?_⟩⟩
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, ht]
    exact split_pair x (p i y) a u g

variable [Fintype N]

def rows (B : N → Point X → F) (x : Param X L → F) (p : A → L) : Dual F (N → F) :=
  ∑ n, pair (entry x p) (B n) • (LinearMap.proj n : Dual F (N → F))

theorem rows_apply (B : N → Point X → F) (x : Param X L → F) (p : A → L) (v : N → F) :
    rows B x p v = ∑ n, pair (entry x p) (B n) * v n := by
  simp [rows, LinearMap.sum_apply]

theorem exists_best_rows [Infinite F] [Fintype L] (B : N → Point X → F) :
    ∃ x : Param X L → F, Best (rows B) x := by
  open MvPolynomial in
    refine best_exists _ (Matrix.of fun p n => ∑ z : Point X,
      (∏ a, MvPolynomial.X ⟨a,p a,z a⟩) * C (B n z)) ?_
  intro x p v
  simp only [rows_apply, Matrix.of_apply, map_sum, map_mul, map_prod, MvPolynomial.eval_X,
    MvPolynomial.eval_C, pair, entry]

/-- A box using at most `m+1` rows per axis has rank at most `d*(m+1)+1`,
including arbitrary repetitions and arbitrary sublists of its entries. -/
theorem Sparse.box [Fintype I] [Fintype Y] {B : N → Point X → F} (sparse : Sparse B d)
    (x : Param X L → F)
    (p : I → Y → A → L) (c : A → Option (Fin m) → L)
    (cover : ∀ i y a, ∃ t, c a t = p i y a) :
    finrank F (LinearMap.range (LinearMap.pi (blocks (rows B x) p))) ≤ d * (m+1) + 1 := by
  obtain ⟨G,extra,h⟩ := sparse
  choose W₀ hW using fun j => block_factor x p c cover (G j)
  let W : Option (Fin d × Option (Fin m)) → I → Y → F
    | none => fun i y => pair (entry x (p i y)) extra
    | some (j,k) => W₀ j k
  let U := Submodule.span F (Set.range W)
  have col (n : N) : (fun i y => pair (entry x (p i y)) (B n)) ∈ U := by
    obtain ⟨u,r,e⟩ := h n
    choose b hb using fun j => hW j (u j)
    have mem (k) : W k ∈ U := Submodule.subset_span ⟨k,rfl⟩
    have hm : r • W none + ∑ j, ∑ k, b j k • W (some (j,k)) ∈ U :=
      U.add_mem (U.smul_mem r (mem none)) (U.sum_mem fun j _ =>
        U.sum_mem fun k _ => U.smul_mem (b j k) (mem (some (j,k))))
    convert hm using 1
    funext i y
    simp only [pair, e, mul_add, mul_sum, sum_add_distrib, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, W]
    rw [sum_comm (s := univ (α := Point X)) (t := univ (α := Fin d))]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · exact sum_congr rfl fun j _ => hb j i y
  have le : LinearMap.range (LinearMap.pi (blocks (rows B x) p)) ≤ U := by
    rintro _ ⟨v,rfl⟩
    have hm : (∑ n, v n • (fun i y => pair (entry x (p i y)) (B n))) ∈ U :=
      U.sum_mem fun n _ => U.smul_mem (v n) (col n)
    convert hm using 1
    funext i y
    change rows B x (p i y) v = _
    simp only [rows_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  apply (Submodule.finrank_mono le).trans
  have size : finrank F U ≤ Fintype.card (Option (Fin d × Option (Fin m))) :=
    finrank_range_le_card W
  simpa using size

#check Sparse.box
#print axioms Sparse.box
#check exists_best_rows
#print axioms exists_best_rows
end SliceCore.Block.MultiAxis
