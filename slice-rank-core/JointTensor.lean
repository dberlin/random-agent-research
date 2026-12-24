module

public import JointAdmits
public import JointFactors
public import JointExpand
public import JointDetection

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical Module Submodule JointKernel

variable {A F I Z : Type} [Field F] [Fintype A] {X : A → Type} {R : Set (Pattern A)}

def Allowed (R : Set (Pattern A)) (p : A) : Prop :=
  ∃ P ∈ R, P.parts = {{p}, Finset.univ.erase p}

private theorem slices (p : A) (m : ℕ) (ok : m = 0 ∨ Allowed R p)
    (a : Fin m → X p → F) (b : Fin m → (∀ i, X i) → F)
    (dep : ∀ i x y, (∀ j, j ≠ p → x j = y j) → b i x = b i y) :
    Admits R (fun x => ∑ i, a i (x p) * b i x) m := by
  have h := admits_sum (X := X) (R := R) (fun i x => a i (x p) * b i x)
    (fun i => admits_slice p (ok.resolve_left (by have := i.isLt; omega)) _ _ (dep i))
  rwa [Fintype.card_fin] at h

variable [∀ i, Fintype (X i)] [Fintype I] {p q : A}

/-- Assemble the shared coefficients into a *single* partition list, using
one factor per basis vector even when there are arbitrarily many fibres. -/
theorem admits_fibres (ne : p ≠ q) (g : I → X p → X q → F)
    (form : ∀ i, PairForm R p q (g i)) (U : Submodule F (X p → F)) (V : Submodule F (X q → F))
    (left : U = ⊥ ∨ Allowed R p) (right : V = ⊥ ∨ Allowed R q)
    (z : (∀ i, X i) → Z) (dep : ∀ x y, (∀ i, i ≠ p → i ≠ q → x i = y i) → z x = z y)
    (row : Z → X p → X q → F) (mem : ∀ t, row t ∈ span F (Set.range g) ⊔ cylinders U V) :
    Admits R (fun x => row (z x) (x p) (x q)) (Fintype.card I + finrank F U + finrank F V) := by
  obtain ⟨c,a,b,d,e,eq⟩ := expand_cylinders g U V row mem
  have pairs := admits_sum (X := X) (R := R) (fun i x => g i (x p) (x q) * c i (z x))
    (fun i => admits_pair p q ne _ (form i) (fun x => c i (z x))
      (fun x y h => congrArg (c i) (dep x y h)))
  have first := slices (X := X) (R := R) p (finrank F U) (left.imp_left (fun h => by rw [h, finrank_bot]))
    a (fun i x => b i (z x) (x q)) (by
      intro i x y h
      rw [dep x y (fun j hj _ => h j hj), h q ne.symm])
  have second := slices (X := X) (R := R) q (finrank F V) (right.imp_left (fun h => by rw [h, finrank_bot]))
    d (fun i x => e i (z x) (x p)) (by
      intro i x y h
      rw [dep x y (fun j _ hj => h j hj), h p ne])
  simp_rw [eq]
  exact (pairs.add first).add second

/-- The terms not fixed on this pair or its singleton axes stay in `rest`.
The map `z` retains the other coordinates, including the output. -/
structure PairPresentation (R : Set (Pattern A)) (p q : A) (T : (∀ i, X i) → F)
    (g : I → X p → X q → F) (Z : Type) where
  ne : p ≠ q
  form : ∀ i, PairForm R p q (g i)
  n : ℕ
  rest : (∀ i, X i) → F
  unchanged : Admits R rest n
  U : Submodule F (X p → F)
  V : Submodule F (X q → F)
  left : U = ⊥ ∨ Allowed R p
  right : V = ⊥ ∨ Allowed R q
  z : (∀ i, X i) → Z
  dep : ∀ x y, (∀ i, i ≠ p → i ≠ q → x i = y i) → z x = z y
  row : Z → X p → X q → F
  mem : ∀ t, row t ∈ span F (Set.range g) ⊔ cylinders U V
  eq : ∀ x, T x = rest x + row (z x) (x p) (x q)

namespace PairPresentation
variable {T : (∀ i, X i) → F} {g : I → X p → X q → F} (P : PairPresentation R p q T g Z)

def cost : ℕ := P.n + (Fintype.card I + finrank F P.U + finrank F P.V)

/-- The cost is realized by the original rank notion, not an auxiliary rank. -/
theorem admits : Admits R T P.cost := by
  have h := P.unchanged.add (admits_fibres P.ne g P.form P.U P.V P.left P.right P.z P.dep P.row P.mem)
  rwa [← funext P.eq] at h

omit [Fintype A] [∀ i, Fintype (X i)] [Fintype I] in
private theorem grow {U U' : Submodule F (X p → F)} {V V' : Submodule F (X q → F)}
    (hu : U ≤ U') (hv : V ≤ V') : cylinders U V ≤ cylinders U' V' :=
  sup_le_sup (iInf_mono fun _ => Submodule.comap_mono hu) (iInf_mono fun _ => Submodule.comap_mono hv)

omit [∀ i, Fintype (X i)] [Fintype I] in
private theorem replace {J : Type} (G : I → X p → X q → F)
    (lift : ∀ i, G i - g i ∈ cylinders P.U P.V) (u : J → I) :
    span F (Set.range (G ∘ u)) ≤ span F (Set.range (g ∘ u)) ⊔ cylinders P.U P.V := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact mem_sup.mpr ⟨g (u j), subset_span ⟨j,rfl⟩, _, lift (u j), by rw [add_comm, sub_add_cancel]; rfl⟩

omit [∀ i, Fintype (X i)] [Fintype I] in
theorem projected (G : I → X p → X q → F) (lift : ∀ i, G i - g i ∈ cylinders P.U P.V) :
    ∀ t, P.row t ∈ cylinders P.U P.V ⊔ span F (Set.range G) := by
  intro t
  suffices span F (Set.range g) ⊔ cylinders P.U P.V ≤ cylinders P.U P.V ⊔ span F (Set.range G)
    from this (P.mem t)
  refine sup_le (span_le.mpr ?_) le_sup_left
  rintro _ ⟨i,rfl⟩
  exact mem_sup.mpr ⟨_, (cylinders P.U P.V).neg_mem (lift i), G i, subset_span ⟨i,rfl⟩,
    by rw [neg_sub, sub_add_cancel]⟩

variable [Nonempty A]

/-- Any proposed replacement of the projected pair yields an actual competitor
on the original axes. Singleton spaces already present are paid only once. -/
theorem budget (hr : R.Nonempty) (e : ℕ) (near : P.cost ≤ rank hr T + e)
    (G : I → X p → X q → F) (lift : ∀ i, G i - g i ∈ cylinders P.U P.V)
    (U : Submodule F (X p → F)) (V : Submodule F (X q → F))
    (left : U = ⊥ ∨ Allowed R p) (right : V = ⊥ ∨ Allowed R q)
    (J : Type) [Fintype J] (u : J → I)
    (h : ∀ t, P.row t ∈ cylinders P.U P.V ⊔ (span F (Set.range (G ∘ u)) ⊔ cylinders U V)) :
    Fintype.card I ≤ Fintype.card J + (finrank F U + finrank F V) + e := by
  have l : P.U ⊔ U = ⊥ ∨ Allowed R p := by
    rcases P.left with a | a <;> rcases left with b | b <;> simp [*]
  have r : P.V ⊔ V = ⊥ ∨ Allowed R q := by
    rcases P.right with a | a <;> rcases right with b | b <;> simp [*]
  have cover (t : Z) : P.row t ∈ span F (Set.range (g ∘ u)) ⊔ cylinders (P.U ⊔ U) (P.V ⊔ V) := by
    have old : cylinders P.U P.V ≤ cylinders (P.U ⊔ U) (P.V ⊔ V) := grow le_sup_left le_sup_left
    have new : cylinders U V ≤ cylinders (P.U ⊔ U) (P.V ⊔ V) := grow le_sup_right le_sup_right
    exact (sup_le (old.trans le_sup_right) (sup_le ((P.replace G lift u).trans
      (sup_le_sup le_rfl old)) (new.trans le_sup_right))) (h t)
  have competitor := P.unchanged.add (admits_fibres P.ne (g ∘ u) (fun j => P.form (u j))
    _ _ l r P.z P.dep P.row cover)
  rw [← funext P.eq] at competitor
  have upper := rank_le hr competitor
  have hU := P.U.finrank_sup_add_finrank_inf_eq U
  have hV := P.V.finrank_sup_add_finrank_inf_eq V
  unfold cost at near
  omega

/-- Both singleton cuts are available. The physical rank comparison is
over `F`, including when the detecting matrices need a field extension. -/
theorem corrections (hr : R.Nonempty) (e : ℕ) (near : P.cost ≤ rank hr T + e)
    (G : I → X p → X q → F) (lift : ∀ i, G i - g i ∈ cylinders P.U P.V)
    (left : Allowed R p) (right : Allowed R q) :
    let K := JointField F (X p) (X q)
    let W := span K (Set.range (liftGenerators K G))
    ∃ C : X p × X q → Dual K (X p → X q → K), span K (Set.range C) = W.dualAnnihilator ∧
      ∀ t, ∃ D : Matrix (X p) (X q) K, D.rank ≤ 3 + 2 * e.sqrt ∧
        ∀ M, C t M = ∑ i, ∑ j, D i j * M i j := by
  apply ground_corrections G e _ P.row (P.projected G lift)
  exact fun U V J _ u _ h => P.budget hr e near G lift U V (.inr left) (.inr right) J u h

/-- When just the first cut is available there is no charge on the other
axis, including after lifting the selected generators. -/
theorem detect_columns (hr : R.Nonempty) (h e : ℕ) (pos : 0 < h)
    (near : P.cost ≤ rank hr T + e) (G : I → X p → X q → F)
    (lift : ∀ i, G i - g i ∈ cylinders P.U P.V) (left : Allowed R p) :
    let K := JointField F (Fin h × X q) Empty
    let W := span K (Set.range (liftGenerators K G))
    let y : Fin h → X q → K := fun t j => jointX F (t,j)
    ∃ c : Fin (Fintype.card I / h + e) → X q → K, ∀ M ∈ W,
      columnEvaluation y M = 0 → columnEvaluation c M = 0 → M = 0 := by
  apply ground_columns G h e pos _ P.row (P.projected G lift)
  intro U J _ u _ cover
  simpa only [finrank_bot, Nat.add_zero] using
    P.budget hr e near G lift U ⊥ (.inr left) (.inl rfl) J u cover

#check corrections
#print axioms corrections
#check detect_columns
#print axioms detect_columns
#check admits_fibres
#print axioms admits_fibres
#check admits
#print axioms admits
#check budget
#print axioms budget
end PairPresentation
end SliceCore.Block.Rectangular
