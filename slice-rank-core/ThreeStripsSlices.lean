module

public import ThreeStripsGeneric

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module
variable {m n p r q : ℕ} {F : Type} [Field F]

private abbrev Square (r : ℕ) := Fin (r+1) × Fin (r+1)

/-- No square of side `r+1` in a slice admits arbitrary data. Allow any
parametrization whose projection to each axis occupies at most `r+1` levels. -/
def StripBound (r : ℕ) (U : Submodule F (Grid m n p → F)) : Prop :=
  ∀ (X : Fin (r+1) → Fin m) (Y : Fin (r+1) → Fin n) (Z : Fin (r+1) → Fin p)
    (a b c : Fin (r+1) × Fin (r+1) → Fin (r+1)),
    ¬ Function.Surjective (fun T : U => fun i => T.val (X (a i),Y (b i),Z (c i)))

/-- On each such square a pair generator has at most `r+1` coefficients
and a full generator has only one. Count them after singleton elimination. -/
theorem Presentation.stripBound {S U : Submodule F (Grid m n p → F)}
    (H : Presentation S U q) (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (size : H.d + (H.h₁ + H.h₂) + H.g ≤ r) :
    StripBound r (U.map (tripleMap A.out B.out C.out)) := by
  obtain ⟨P,Q,R,G,expand,_⟩ := H.projected A B C
  intro X Y Z a b c onto
  let L : ((Fin H.d → Fin (r+1) → F) × (Fin H.h₁ → Fin (r+1) → F) ×
      (Fin H.h₂ → Fin (r+1) → F) × (Fin H.g → F)) →ₗ[F] (Square r → F) :=
    { toFun := fun t i =>
        (∑ l, P l (X (a i)) (Y (b i)) * t.1 l (c i)) +
        (∑ l, Q l (X (a i)) (Z (c i)) * t.2.1 l (b i)) +
        (∑ l, R l (Y (b i)) (Z (c i)) * t.2.2.1 l (a i)) +
        ∑ l, G l (X (a i)) (Y (b i)) (Z (c i)) * t.2.2.2 l
      map_add' := by intros; funext i; simp [mul_add,Finset.sum_add_distrib]; ac_rfl
      map_smul' := by
        intro s t
        funext i
        simp [smul_eq_mul,mul_add,Finset.mul_sum,mul_left_comm s] }
  have sur : Function.Surjective L := by
    intro f
    obtain ⟨⟨_,T,ht,rfl⟩,rfl⟩ := onto f
    obtain ⟨u,v,w,d,eq⟩ := expand T ht
    exact ⟨(fun l i => u l (Z i),fun l i => v l (Y i),fun l i => w l (X i),d),
      funext fun i => (eq _ _ _).symm⟩
  have dim := LinearMap.finrank_le_finrank_of_surjective sur
  simp only [Square,finrank_prod,finrank_pi,finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at dim
  nlinarith [Nat.mul_le_mul_right (r+1) size]

variable {U : Submodule F (Grid m n p → F)}

/-- If the only nonzero entry on a square is its marked corner, the generic
rank jumps give a separate delta function at every point of the square. -/
private theorem corner_zero (gen : StripGeneric U) (bound : StripBound r U)
    {T : Grid m n p → F} (mem : T ∈ U) (z : Grid m n p)
    (X : Fin (r+1) → Fin m) (Y : Fin (r+1) → Fin n) (Z : Fin (r+1) → Fin p)
    (a b c : Square r → Fin (r+1))
    (zero : ∀ i j, i ≠ j → T (switch (X (a i),Y (b i),Z (c i)) z
      (X (a j),Y (b j),Z (c j))) = 0) : T z = 0 := by
  by_contra ne
  let d (i : Square r) : Grid m n p := (X (a i),Y (b i),Z (c i))
  choose W inU nz off using fun i => gen (d i) z T mem ne
  apply bound X Y Z a b c
  intro f
  let D := ∑ i, (f i / W i (d i)) • W i
  refine ⟨⟨D,U.sum_mem fun i _ => U.smul_mem _ (inU i)⟩,?_⟩
  funext j
  change D (d j) = f j
  rw [show D = ∑ i, (f i / W i (d i)) • W i from rfl,Finset.sum_apply,Finset.sum_eq_single j]
  · exact div_mul_cancel₀ _ (nz j)
  · intro i _ h
    rw [Pi.smul_apply,off i (d j) (zero i j h),smul_zero]
  simp

/-- The first `r` coordinates together with the proposed high coordinate. -/
private def line (x : Fin m) (hx : r ≤ x.val) (i : Fin (r+1)) : Fin m :=
  if h : i.val < r then ⟨i.val,lt_of_lt_of_le h (hx.trans x.isLt.le)⟩ else x

private theorem line_low (x : Fin m) (hx : r ≤ x.val) {i j : Fin (r+1)} (ne : i ≠ j) :
    (Equiv.swap (line x hx i) x (line x hx j)).val < r := by
  have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
  unfold line
  split_ifs with hi hj hj
  · rw [Equiv.swap_apply_of_ne_of_ne]
    · exact hj
    · exact fun e => diff (congrArg (@Fin.val m) e.symm)
    · exact fun e => (hj.trans_le hx).ne (congrArg Fin.val e)
  · rw [Equiv.swap_apply_right]; exact hi
  · simp only [Equiv.swap_self,Equiv.refl_apply]; exact hj
  omega

/-- The three slice tests use strips (a union), not a low rectangle. -/
structure StripTests (r : ℕ) (T : Grid m n p → F) : Prop where
  xy : ∀ k, (∀ i j, i.val < r ∨ j.val < r → T (i,j,k) = 0) → ∀ i j, T (i,j,k) = 0
  xz : ∀ j, (∀ i k, i.val < r ∨ k.val < r → T (i,j,k) = 0) → ∀ i k, T (i,j,k) = 0
  yz : ∀ i, (∀ j k, j.val < r ∨ k.val < r → T (i,j,k) = 0) → ∀ j k, T (i,j,k) = 0

theorem strip_tests (gen : StripGeneric U) (bound : StripBound r U)
    {T : Grid m n p → F} (mem : T ∈ U) : StripTests r T := by
  have diff (a b : Square r) (ne : a ≠ b) : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra! h; exact ne (Prod.ext h.1 h.2)
  constructor
  · intro k h i j
    by_cases hi : i.val < r
    · exact h i j (.inl hi)
    by_cases hj : j.val < r
    · exact h i j (.inr hj)
    apply corner_zero gen bound mem (i,j,k) (line i (le_of_not_gt hi))
      (line j (le_of_not_gt hj)) (fun _ => k) Prod.fst Prod.snd Prod.fst
    intro a b ne
    simp only [switch,Equiv.swap_apply_left]
    exact h _ _ ((diff a b ne).imp (line_low i _) (line_low j _))
  · intro j h i k
    by_cases hi : i.val < r
    · exact h i k (.inl hi)
    by_cases hk : k.val < r
    · exact h i k (.inr hk)
    apply corner_zero gen bound mem (i,j,k) (line i (le_of_not_gt hi))
      (fun _ => j) (line k (le_of_not_gt hk)) Prod.fst Prod.fst Prod.snd
    intro a b ne
    simp only [switch,Equiv.swap_apply_left]
    exact h _ _ ((diff a b ne).imp (line_low i _) (line_low k _))
  · intro i h j k
    by_cases hj : j.val < r
    · exact h j k (.inl hj)
    by_cases hk : k.val < r
    · exact h j k (.inr hk)
    apply corner_zero gen bound mem (i,j,k) (fun _ => i)
      (line j (le_of_not_gt hj)) (line k (le_of_not_gt hk)) Prod.fst Prod.fst Prod.snd
    intro a b ne
    simp only [switch,Equiv.swap_apply_left]
    exact h _ _ ((diff a b ne).imp (line_low j _) (line_low k _))

/-- The three sets of probes, in zero-based coordinates. -/
def TwoLow (q : ℕ) (i : Grid m n p) : Prop :=
  (i.1.val < q ∧ i.2.1.val < q) ∨ (i.1.val < q ∧ i.2.2.val < q) ∨
    (i.2.1.val < q ∧ i.2.2.val < q)

/-- First complete all the low slices, then complete arbitrary slices. -/
theorem StripTests.two_pass {T : Grid m n p → F} (tests : StripTests r T)
    (low : ∀ i, TwoLow r i → T i = 0) : T = 0 := by
  have one (i : Fin m) (j : Fin n) (k : Fin p)
      (h : i.val < r ∨ j.val < r ∨ k.val < r) : T (i,j,k) = 0 := by
    rcases h with hi | hj | hk
    · exact tests.yz i (fun y z h => low (i,y,z) (by simp only [TwoLow]; tauto)) j k
    · exact tests.xz j (fun x z h => low (x,j,z) (by simp only [TwoLow]; tauto)) i k
    exact tests.xy k (fun x y h => low (x,y,k) (by simp only [TwoLow]; tauto)) i j
  funext ⟨i,j,k⟩
  exact tests.xy k (fun x y h => one x y k (h.imp_right Or.inl)) i j

/-- Undo the singleton quotients after the two passes. The shifts in the
retained indices are paid for by the dimensions of the singleton spaces. -/
theorem Presentation.strips {S U : Submodule F (Grid m n p → F)}
    (H : Presentation S U q) (gen : StripGeneric U) (le : S ≤ U)
    {T : Grid m n p → F} (mem : T ∈ U) (low : ∀ i, TwoLow q i → T i = 0) : T ∈ S := by
  obtain ⟨A⟩ := axis_cut H.X
  obtain ⟨B⟩ := axis_cut H.Y
  obtain ⟨C⟩ := axis_cut H.Z
  let r := H.d + (H.h₁ + H.h₂) + H.g
  have tests := strip_tests (gen.quotient H le A B C) (H.stripBound A B C (r := r) le_rfl)
    (Submodule.mem_map_of_mem mem)
  have zero : tripleMap A.out B.out C.out T = 0 := by
    apply tests.two_pass
    intro i hi
    apply out_zero
    intro j hj
    apply low
    have budget : finrank F H.X + finrank F H.Y + finrank F H.Z + r ≤ q := by
      simpa only [r,add_assoc] using H.budget
    have a := (show j.1.val ≤ (A.keep i.1).val from hj.1).trans (A.bound _)
    have b := (show j.2.1.val ≤ (B.keep i.2.1).val from hj.2.1).trans (B.bound _)
    have c := (show j.2.2.val ≤ (C.keep i.2.2).val from hj.2.2).trans (C.bound _)
    unfold TwoLow at hi ⊢
    omega
  simpa only [zero,map_zero,sub_zero] using H.correction A B C T

#check Presentation.strips
#print axioms Presentation.strips
#check Presentation.stripBound
#print axioms Presentation.stripBound
#check strip_tests
#print axioms strip_tests
#check StripTests.two_pass
#print axioms StripTests.two_pass
end SliceCore.Block.TensorBasis
