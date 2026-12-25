module

public import SlackDecode
public import SlackCommon
public import SlackEndSlots

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Joint JointKernel SlackInterior Module

variable {q n m N e : ℕ} {K X Y H : Type} [Field K]

/-- A row transformation commutes with every complementary test, not
only the coordinate tests. The column axis has no singleton correction. -/
theorem recover_one [Fintype X] {r d : ℕ}
    (P : (X → K) →ₗ[K] (Y → K)) (D : (Y × H → K) →ₗ[K] (Fin d → K))
    (c : Fin r → Dual K (Y → K)) (F : X → Y ⊕ Fin q → H → K) (G : Y → Y → H → K)
    (eq : ∀ h, (fun x y => G x y h) = compressPair P firstBlock (fun x y => F x y h))
    (cols : ∀ x h i, c i (fun y => F x (.inl y) h) = 0)
    (rows : ∀ x, D (fun p => F x (.inl p.1) p.2) = 0) :
    (∀ h i, colOutput (c i) (fun x y => G x y h) = 0) ∧
      ∀ x, D (fun p => G x p.1 p.2) = 0 := by
  constructor
  · intro h i
    rw [eq,colOutput_compressPair]
    exact (congrArg P (show colOutput ((c i).comp firstBlock) (fun x y => F x y h) = 0 from
      funext fun x => cols x h i)).trans (map_zero _)
  · intro x
    have id (p : Y × H) : G x p.1 p.2 = P (fun w => F w (.inl p.1) p.2) x :=
      congrFun (congrFun (eq p.2) x) p.1
    simp_rw [id]
    exact rowwise_zero P D (fun x p => F x (.inl p.1) p.2) rows x

/-- Tests on the high tuples commute with both low corrections. -/
theorem recover_both [Fintype H] {d : ℕ}
    (P Q : (X → K) →ₗ[K] (Y → K)) (D : (H → K) →ₗ[K] (Fin d → K))
    (F : X → X → H → K) (G : Y → Y → H → K)
    (eq : ∀ h, (fun x y => G x y h) = compressPair P Q (fun x y => F x y h))
    (zero : ∀ x y, D (F x y) = 0) : ∀ x y, D (G x y) = 0 := by
  intro x y
  let C : Dual K (X → X → K) :=
    { toFun := fun M => compressPair P Q M x y
      map_add' := fun M N => by rw [map_add]; rfl
      map_smul' := fun a M => by rw [map_smul]; rfl }
  have same : G x y = fun h => C (fun u v => F u v h) :=
    funext fun h => congrFun (congrFun (eq h) x) y
  rw [same]
  exact high_zero D (fun h u v => F u v h) zero C

variable {J : Type} [Finite J]

/-- Two independent probe blocks suffice even when different members
of the family pay for different sets of axes. -/
theorem choose_low (B : Subfield K) [Infinite B]
    (W : J → Submodule K (Fin N → Fin N → K)) (left right : J → Prop)
    (dim : ∀ j, finrank K (W j) ≤ q)
    (both : ∀ j, left j → right j → HasTests (W j) (Widths.root q e) (Widths.root q e))
    (one : ∀ j, left j → HasTests (W j) 0 (Widths.columns q e))
    (A D : Scan N K (Fin (width q (n^n) 1))) :
    ∃ P Q : Scan N K (Fin q),
      (∀ u, (∀ k, u k ∈ B) → ∀ i, P u i ∈ B) ∧
      (∀ u, (∀ k, u k ∈ B) → ∀ i, Q u i ∈ B) ∧
      ∀ j, let U := (W j).map (compressPair (stack P A) (stack Q D))
           (left j → right j → Detects U (initialBlock _ q (Widths.root q e))
             (initialBlock _ q (Widths.root q e))) ∧
           (left j → ¬right j → Detects U (0 : Fin 0 → _) (initialBlock _ q (Widths.columns q e))) := by
  let s (j : {j // left j}) := if right j.val then Widths.root q e else 0
  let t (j : {j // left j}) := if right j.val then Widths.root q e else Widths.columns q e
  have test (j : {j // left j}) : HasTests (W j.val) (s j) (t j) := by
    unfold s t
    split
    · exact both _ j.property ‹_›
    · exact one _ j.property
  obtain ⟨P,Q,bp,bq,ok⟩ := common_stacked_tests B (fun j => W j.val) s t (fun j => dim _) test
  have use (j : J) (l : left j) (u v : ℕ) (hs : s ⟨j,l⟩ = u) (ht : t ⟨j,l⟩ = v) :
      Detects ((W j).map (compressPair (stack P A) (stack Q D)))
        (initialBlock _ q u) (initialBlock _ q v) := by
    subst u v
    exact (ok ⟨j,l⟩ _ _ A D).1
  refine ⟨P,Q,bp,bq,fun j => ⟨fun l r => ?_,fun l r => ?_⟩⟩
  · exact use j l _ _ (by simp [s,r]) (by simp [t,r])
  · have hz : (initialBlock (Fin (width q (n^n) 1)) q 0 : Fin 0 → Dual K (LowSlot q n → K)) = 0 :=
      funext fun i => Fin.elim0 i
    rw [← hz]
    exact use j l _ _ (by simp [s,r]) (by simp [t,r])

#check recover_one
#print axioms recover_one
#check recover_both
#print axioms recover_both
#check choose_low
#print axioms choose_low
end SliceCore.Block.Rectangular.Slack
