module
public import GuardCertifiedLoop

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset Counted Guard7 ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open scoped Classical
noncomputable section

variable {F J : Type} [Fintype F] [Fintype J] [DecidableEq F] [DecidableEq J] [Nonempty F]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
  [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ) {d : ℕ}
  (hd : ∀ f i, (rowSupport (realRows (E f)) i).card ≤ d) (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)

include he in
omit [DecidableEq F] [DecidableEq J] [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)] in
lemma rounds_bound :
    familyLen K ε ≤ (Fintype.card F * largest L E θ β τ M U N V μ ε)^10 := by
  let X := largest L E θ β τ M U N V μ ε
  let H := Fintype.card F
  obtain ⟨i⟩ := ‹Nonempty F›
  have big : 2 ≤ X := (member_paid L E θ β τ M U N V μ ε i).big
  have hh : 1 ≤ H := Fintype.card_pos
  have xx : X ≤ H*X := Nat.le_mul_of_pos_left _ hh
  have pat : Families.patterns K ≤ X := by
    refine Finset.sup_le fun f _ => ?_
    have b : 2^Fintype.card (K f) ≤ certifiedStar (L f) (U f) (V f) := outputs_le_star ..
    exact b.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      (member L E θ β τ M U N V μ ε f)))
  have prec : ⌈1/ε⌉₊ ≤ X := by
    have pos : 1 ≤ termsA (L i) := term_pos _
    have le := Nat.ceil_mono (div_le_div_of_nonneg_right
      (show (1 : ℚ) ≤ termsA (L i) by exact_mod_cast pos) he.le)
    exact le.trans ((Nat.le_add_left _ _).trans (member L E θ β τ M U N V μ ε i))
  exact family_length (big.trans xx) (pat.trans xx) (Nat.le_mul_of_pos_right _ (by omega))
    he (prec.trans xx)

include he in
omit [DecidableEq J] [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)] in
lemma lookup_price {m : ℕ} (len : m = familyLen K ε) :
    (bank L E θ β τ M N).cost + outer (Fintype.card F) (Fintype.card J) m ≤
      (Fintype.card F * largest L E θ β τ M U N V μ ε)^30 := by
  let X := largest L E θ β τ M U N V μ ε
  let H := Fintype.card F
  obtain ⟨i⟩ := ‹Nonempty F›
  have data := member_paid L E θ β τ M U N V μ ε i
  have hh : 1 ≤ H := Fintype.card_pos
  have big : 2 ≤ X := data.big
  have xx : X ≤ H*X := Nat.le_mul_of_pos_left _ hh
  refine (Nat.add_le_add (bank_cost L E θ β τ M U N V μ ε) (le_refl _)).trans ?_
  exact outer_cost (big.trans xx) (Nat.le_mul_of_pos_right _ (by omega)) xx (data.cols.trans xx)
    (len.le.trans (rounds_bound L E θ β τ M U N V μ he))
/-- Theorem 7, separate guarded families, with each width certificate
    applying only to its own input. The degree exponent never acts on H. -/
theorem guarded_families (hb : ∀ f, Valid (L f+E f) (θ f) (M f) (U f))
    (ht : ∀ f, Valid (β f) (τ f) (N f) (V f)) (hw : ∀ i b, 0 ≤ μ i b)
    (total : ∀ i, ∑ b, μ i b = 1) (h1 : ε ≤ 1) :
    let r := together L E θ β τ M N hd μ he
    let m := familyLen K ε
    0 < m ∧ r.val.length = m ∧
    (∃ xs : Fin m → J → Bool, r.val = List.ofFn xs ∧
      (∀ j, 0 < wordMass (A:=fun _ : J => Bool) μ (xs j)) ∧
      ∀ f (event : (K f → Bool) → Bool),
        let p := event ∘ GuardList.answer (L f) (E f) (θ f) (β f) (τ f)
        |eventFrequency (A:=fun _ : J => Bool) xs p - eventMass (A:=fun _ : J => Bool) μ p| ≤ ε) ∧
    r.cost ≤ Fintype.card F^650 * largest L E θ β τ M U N V μ ε ^ ((15*familyExponent)*2^d) := by
  have alg := families_list_clock (fun f => scale (L f) (M f)) (fun f => scale (E f) (M f))
    (fun f => offset (θ f) (M f)) (fun f => scale (β f) (N f)) (fun f => offset (τ f) (N f))
    (fun f => sparse (E f) (M f) (hd f)) μ hw total he h1
  obtain ⟨eq,len,pos,supp,acc,cost⟩ := alg
  rw [together_eq]
  refine ⟨pos.trans_le len.le,len,⟨_,eq,supp,?_⟩,?_⟩
  · intro f event
    have a := acc f event
    unfold outputs at a
    rw [answer_eq (L f) (E f) (θ f) (β f) (τ f) (M f) (N f) (hb f).pos (ht f).pos] at a
    exact a
  · obtain ⟨i⟩ := ‹Nonempty F›
    exact total_cost (member_paid L E θ β τ M U N V μ ε i).big Fintype.card_pos
      (joint_le L E θ β τ M U N V μ ε hb ht)
      (lookup_price L E θ β τ M U N V μ he len) cost

end
end ThresholdCounting.Gcost.CertifiedRows
