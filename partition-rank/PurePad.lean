module

public import PureBorder

@[expose] public section
noncomputable section
namespace PureWords
open Classical Matrix

variable {I W F : Type*} [Field F] {r t : ℕ}

/-- All disjoint boxes with the private sides unrestricted. -/
def CutBound (T : I → I → W → W → F) (t : ℕ) : Prop :=
  ∀ X Y : Set I, Disjoint X Y →
    ∃ (a b : Fin t → I → F) (c d : Fin t → W → F),
      ∀ i ∈ X, ∀ j ∈ Y, ∀ u v, T i j u v = ∑ l, a l i * b l j * c l u * d l v

def addIdentity (T : I → I → W → W → F) (i j : I) : Option W → Option W → F
  | none, none => 1
  | some u, some v => T i j u v
  | _, _ => 0

theorem CutBound.grow {T : I → I → W → W → F} (h : CutBound T t) :
    CutBound (addIdentity T) (t+1) := by
  intro X Y hd
  obtain ⟨a,b,c,d,e⟩ := h X Y hd
  let z : Option W → F := fun u => Option.elim u 1 (fun _ => 0)
  let extend (f : Fin t → W → F) : Fin t → Option W → F :=
    fun l u => Option.elim u 0 (f l)
  refine ⟨Fin.cons (fun _ => 1) a,Fin.cons (fun _ => 1) b,
    Fin.cons z (extend c),Fin.cons z (extend d),?_⟩
  intro i hi j hj u v
  rw [Fin.sum_univ_succ]
  cases u <;> cases v <;> simp [addIdentity,z,extend,e i hi j hj]

theorem CutBound.mono {T : I → I → W → W → F} (h : CutBound T t) (le : t ≤ r) :
    CutBound T r := by
  induction le with
  | refl => exact h
  | step _ ih =>
    intro X Y hd
    obtain ⟨a,b,c,d,e⟩ := ih X Y hd
    refine ⟨Fin.cons (fun _ => 0) a,Fin.cons (fun _ => 0) b,
      Fin.cons (fun _ => 0) c,Fin.cons (fun _ => 0) d,?_⟩
    intro i hi j hj u v
    rw [Fin.sum_univ_succ]
    simp [e i hi j hj]

theorem CutBound.restrict {T : I → I → W → W → F} (h : CutBound T t)
    {V : Type*} (f : V → W) : CutBound (fun i j u v => T i j (f u) (f v)) t := by
  intro X Y hd
  obtain ⟨a,b,c,d,e⟩ := h X Y hd
  exact ⟨a,b,fun l u => c l (f u),fun l v => d l (f v),fun i hi j hj u v => e i hi j hj _ _⟩

theorem CutBound.identity_le {T : I → I → W → W → F} (h : CutBound T t)
    {i j : I} (hne : i ≠ j) {V : Type*} [Fintype V] [DecidableEq V] (f : V → W)
    (e : ∀ u v, T i j (f u) (f v) = (1 : Matrix V V F) u v) : Fintype.card V ≤ t := by
  obtain ⟨a,b,c,d,eq⟩ := h {i} {j} (Set.disjoint_singleton.mpr hne)
  let A : Matrix V (Fin t) F := Matrix.of fun u l => a l i * b l j * c l (f u)
  let B : Matrix (Fin t) V F := Matrix.of fun l v => d l (f v)
  have prod : A * B = 1 := by
    ext u v
    rw [← e,eq i rfl j rfl]
    rfl
  have bound := (rank_mul_le_left A B).trans (rank_le_card_width A)
  rwa [prod,rank_one,Fintype.card_fin] at bound

/-- Exact intermediate value for disjoint rank. The identity minor, not
additivity of tensor rank, forces progress. Projection is taken before closure,
so no unspecified entries are needed in the restriction argument. -/
theorem exact_budget {I W : Type} [Fintype W] {T : I → I → W → W → F}
    {i j : I} (hne : i ≠ j) (h : CutBound T r) :
    ∃ (V : Type) (_ : Fintype V) (U : I → I → V → V → F),
      CutBound U r ∧ (∀ s, CutBound U s → r ≤ s) ∧ (∀ s, BorderAt U s → BorderAt T s) := by
  suffices aux : ∀ k : ℕ, ∀ (Y Z : Type) [Fintype Y] [Fintype Z] [DecidableEq Z]
      (D : I → I → Y → Y → F) (f : Z → Y),
      (∀ u v, D i j (f u) (f v) = (1 : Matrix Z Z F) u v) →
      r ≤ Fintype.card Z + k → CutBound D r → (∀ s, BorderAt D s → BorderAt T s) →
      ∃ (V : Type) (_ : Fintype V) (U : I → I → V → V → F),
        CutBound U r ∧ (∀ s, CutBound U s → r ≤ s) ∧ (∀ s, BorderAt U s → BorderAt T s) by
    exact aux r W Empty T Empty.elim (fun u => u.elim) (by simp) h (fun _ hs => hs)
  intro k
  induction k with
  | zero =>
    intro Y Z _ _ _ D f eq le hd keep
    exact ⟨Y,inferInstance,D,hd,fun _ hs => (show r ≤ Fintype.card Z by omega).trans
      (hs.identity_le hne f eq),keep⟩
  | succ k ih =>
    intro Y Z _ _ _ D f eq le hd keep
    by_cases done : ∀ s, CutBound D s → r ≤ s
    · exact ⟨Y,inferInstance,D,hd,done,keep⟩
    push Not at done
    obtain ⟨s,hs,lt⟩ := done
    have upper : CutBound (addIdentity D) r := hs.grow.mono lt
    refine ih (Option Y) (Option Z) (addIdentity D) (Option.map f) ?_ ?_ upper ?_
    · intro u v
      cases u <;> cases v <;> simp [addIdentity,eq,Matrix.one_apply]
    · rw [Fintype.card_option]; omega
    · exact fun s hu => keep s (hu.restrict some)

end PureWords
end
