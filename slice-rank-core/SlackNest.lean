module

public import SlackNestGrid
public import SlackNestProject
public import TraceLift
public import PatternRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical
variable {I J F E : Type} [Field F] [Field E] {X : I → Type} [Fintype I]

theorem Box.project_extend (A : Box F X) (g : F →+* E) (T : (∀ i, X i) → F) :
    (A.toField g).project (fun x => g (T x)) = fun x => g (A.project T x) := by
  rw [← Box.decode_eq _ _ Finset.univ.toList (by simp)]
  apply Rect.reconstruct
  · intro x hx
    exact congrArg g (A.project_agree T x hx)
  · intro i x
    change (Box.extendDecoder g (A.decoder i)).lift
      (fun v => g (A.project T (Function.update x i v))) (x i) = _
    rw [Box.extend_lift]
    exact congrArg g (congrFun (A.project_fix T i) x)
  · simp

variable [Fintype J] (T : J → (∀ i, X i) → F)

/-- The extension-field projection decodes any mixture of the original tables
as the same mixture of the ground-field decoded tables. -/
theorem Box.project_mixture (A : Box F X) (g : F →+* E) (c : J → E) :
    (A.toField g).project (fun x => ∑ j, c j * g (T j x)) =
      fun x => ∑ j, c j * g (A.project (T j) x) := by
  have eq : (fun x => ∑ j, c j * g (T j x)) = ∑ j, c j • (fun x => g (T j x)) := by
    funext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq, map_sum]
  funext x
  simp only [map_smul, Box.project_extend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable [Nonempty I] [∀ i, Fintype (X i)]

/-- The local content of Theorem 24, without a side bound or any nesting.
`rank` is taken over the entire family R. `Rigid` fixes all singleton functions
and the retained traces simultaneously. The last clause is extension of the
supplied factors themselves, with the very same choice of singleton sections. -/
def Preserves (q e : ℕ) (A : Box F X) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (R : Set (Pattern I)) (hr : R.Nonempty),
    let U := fun x => ∑ j, c j * g (T j x)
    min q (rank hr (Rect.keep A.letters U)) = min q (rank hr U) ∧
    ∀ l : ℕ, l < q → l ≤ rank hr U + e → ∀ p : Fin l → Pattern I, (∀ j, p j ∈ R) →
      (∀ f trace, Rigid U p f A.letters trace ↔
        Rigid ((A.toField g).project U) p f A.letters trace) ∧
      ∀ a : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p a →
        (∀ x, (∀ i, x i ∈ A.letters i) → U x = ∑ j, ∏ B ∈ (p j).parts, a j B x) →
        ∃ u : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p u ∧
          (∀ x, U x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
          (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ A.letters i) → u j B x = a j B x) ∧
          ∀ j i, {i} ∈ (p j).parts → ∀ x, u j {i} x =
            ((A.toField g).decoder i).lift (fun z => a j {i} (Function.update x i z)) (x i)

theorem Preserves.weaken (q e r f : ℕ) (A : Box F X) (hq : q ≤ r)
    (he : ∀ l ρ : ℕ, l < q → l ≤ ρ+e → l ≤ ρ+f) (h : Preserves T r f A) :
    Preserves T q e A := by
  intro E _ g c R hr
  obtain ⟨ranks, lists⟩ := h E g c R hr
  refine ⟨?_, fun l hl price => lists l (hl.trans_le hq) (he l _ hl price)⟩
  simpa only [← min_assoc, min_eq_left hq] using congrArg (min q) ranks

/-- Both types of projection commute: on an individual alphabet and on the
whole tensor. This condition is stable under every scalar extension. -/
structure Compatible (A B : Box F X) : Prop extends A.Inside B where
  axes : ∀ i, (A.decoder i).lift.comp (B.decoder i).lift = (A.decoder i).lift ∧
    (B.decoder i).lift.comp (A.decoder i).lift = (A.decoder i).lift
  tables : A.project.comp B.project = A.project ∧ B.project.comp A.project = A.project

omit [Nonempty I] [∀ i, Fintype (X i)] in
theorem Box.Inside.compatible {A B : Box F X} (h : A.Inside B) : Compatible A B :=
  ⟨h, h.absorb, h.commute⟩

/-- The last paragraph of Theorem 24, conditional only on the protected
one-box construction. This includes `q = 0` with empty sides. The squared
estimate is `16^(2pₙ+1) (C s)² q^(2pₙ-1) (1+min(e,q))`. -/
theorem joint_nesting {C : ℕ} (hn : 3 ≤ Fintype.card I - 1)
    (localStep : Protected (Preserves T) (Fintype.card I - 1) (Fintype.card J) C) :
    ∃ D : ℕ → ℕ → Box F X,
      (∀ q e, Preserves T q e (D q e) ∧ ∀ i,
        ((D q e).letters i).card ^ 2 ≤ budget (Fintype.card I - 1) (Fintype.card J) C q e) ∧
      ∀ q e r f, q ≤ r → e ≤ f → Compatible (D q e) (D r f) ∧
        ∀ (E : Type) [Field E] (g : F →+* E), Compatible ((D q e).toField g) ((D r f).toField g) := by
  obtain ⟨D, good, inside, empty⟩ := localStep.rounded hn (Preserves.weaken T)
  refine ⟨D, ?_, fun q e r f hq he => ?_⟩
  · intro q e
    by_cases pos : 0 < q
    · obtain ⟨pres,size⟩ := good q e pos
      exact ⟨pres, fun i => (Nat.pow_le_pow_left ((D q e).card_le_side i) 2).trans size⟩
    · rw [Nat.eq_zero_of_not_pos pos, empty]
      refine ⟨?_, fun i => by simp [Box.empty]⟩
      intro E _ g c R hr
      exact ⟨rfl, fun l hl => (Nat.not_lt_zero l hl).elim⟩
  · have h := inside q e r f hq he
    exact ⟨h.compatible, fun _ _ g => (h.toField g).compatible⟩

#check Box.project_mixture
#print axioms Box.project_mixture
#check Preserves.weaken
#print axioms Preserves.weaken
#check joint_nesting
#print axioms joint_nesting
end SliceCore.Block.Rectangular.Slack
