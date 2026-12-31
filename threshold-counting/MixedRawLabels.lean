module
public import MixedRawSketch
public import MixedRawDecoder

@[expose] public section
namespace ThresholdCounting.Mixed.Raw.Labels
open Counted MixedInput ProductPanel Sketch LabelTape Finset

variable {n d R : ℕ} {J : Type} [Fintype J]
  (P : MixedInput (Fin n) Unit (fun _ => J) d) (O : MeanOracle (2*R))
  (q : ℕ) (jo : Order J) {τ : ℚ} (ht : 0 < τ)

/-- Print exactly the reduced rows of the raw prefix search, in search
    order. No new elimination, clearing data or approximation is supplied. -/
noncomputable def output : Counted (List Record) := publish (basis P O q jo ht)

private lemma measured (rows : List (Row n)) (x : Fin n → Bool)
    (preserved : fR P (place rows fun v => dotZ v x) = fR P x) :
    (answer P q jo (rows.map encode) (replies (rows.map encode) x)).val = P.answer x () := by
  rw [answer_val]
  unfold fR at preserved
  cases e : P.answer (place rows fun v => dotZ v x) () <;> cases h : P.answer x () <;>
    first | rfl | norm_num [e,h] at preserved

/-- Paper §6, parity recovery under the canonical read promise. Only the
    prefix search needs the doubled mean oracle. Its publication cost is
    paid once; each later decoder call gets its own raw-input charge. -/
theorem optimal (read : P.ReadBound ordUnit q R) (X Y : Finset (Fin n → Bool))
    (δ : ℝ) (r : ℕ) (promise : MPromise P τ X Y δ r) :
    let z := output P O q jo ht
    z.val = (mSketch P O q τ ht).map encode ∧
    z.cost ≤ msize P q τ ^ (mSketchExpo O d q + 401 + 16) ∧
    z.val.length ≤ n ∧ (∀ row ∈ z.val, row.1 < n ∧ row.2.length = n) ∧
    (∀ x : Fin n → Bool, (answer P q jo z.val (replies z.val x)).val = P.answer x ()) ∧
    (∀ bits, (answer P q jo z.val bits).cost ≤ P.normSize q ^ 319) ∧
    (∀ (M : Type) [Fintype M] (Q : M → Fin n → Bool),
      (∀ x y, (∀ m, dotZ (Q m) x = dotZ (Q m) y) → fR P x = fR P y) →
      z.val.length ≤ Fintype.card M ∧ 2^z.val.length ≤
        (univ.image fun x : Fin n → Bool => fun m => dotZ (Q m) x).card) := by
  intro z
  obtain ⟨red,_,_,pin,lower,_⟩ := mParity_sketch P O q read τ ht X Y δ r promise
  obtain ⟨eq,cost⟩ := raw_sketch P O q jo ht read (promise.tau_le_one ht)
  have printed : z.val = (mSketch P O q τ ht).map encode :=
    (publish_val (basis P O q jo ht)).trans (congrArg (List.map encode) eq)
  have len : z.val.length = (mSketch P O q τ ht).length := by rw [printed,List.length_map]
  have valid : Reduced (basis P O q jo ht).val := by rw [eq]; exact red
  have hn := P.nL_card_I (le_refl (P.normSize q))
  rw [Fintype.card_fin] at hn
  have size : n ≤ msize P q τ := hn.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have fee := publish_cost (basis P O q jo ht) (msize_two P q τ) size valid
    (show 1 ≤ mSketchExpo O d q + 401 from (by decide : 1 ≤ 401).trans (Nat.le_add_left _ _)) cost
  have short := len.trans_le red.length_le
  refine ⟨printed,fee,short,?_,?_,fun bits => answer_cost P q jo z.val bits short,?_⟩
  · intro row mem
    rw [printed] at mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨u.1.isLt,List.length_ofFn⟩
  · intro x
    rw [printed]
    exact measured P q jo _ x (pin x)
  · rw [len]
    exact lower

end ThresholdCounting.Mixed.Raw.Labels
