module

public import RankCutJoint
public import SlackTheorem

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.RankCut
open Classical Rect.Phase Joint

/-- The two converse constants in the finite-field corollary to Theorem 24. -/
def generalFactor (d : ℕ) : ℝ := (2*(d:ℝ))^(2*d)

def largeFactor (d : ℕ) : ℝ := (d:ℝ)*2^(d+1)

private theorem factors {d : ℕ} (hd : 4 ≤ d) : 1 ≤ generalFactor d ∧ 1 ≤ largeFactor d := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  unfold generalFactor largeFactor
  exact ⟨one_le_pow₀ (by linarith : (1:ℝ) ≤ 2*d),
    one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))⟩

variable {I F : Type} [Fintype I] [Nontrivial I] [Field F] {V : I → Type}
    [∀ i, Fintype (V i)] {s : ℕ}

/-- Keep the squared side bound to display the exact saving in the
exponent at zero slack. The rank cut is on the smaller alphabets. -/
theorem higher_boxes (T : Fin s → (∀ i, V i) → F) (hd : 4 ≤ Fintype.card I) :
    let n := Fintype.card I - 1
    ∃ S : ℕ → ∀ i, Finset (V i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card^2 ≤ 16^(twicePower n + 1) * (Slack.slackConstant n*s)^2 * q^(twicePower n-1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (a : Fin s → E),
        let U := combination (fun j x => g (T j x)) a
        min q (ordinaryRank (small U (S q))) = min q (ordinaryRank U) := by
  obtain ⟨D,good,nest⟩ := Slack.near_minimum T (by omega)
  refine ⟨fun q => (D q 0).letters,fun i j hij => (nest i 0 j 0 hij le_rfl).1.coords,?_⟩
  intro q
  refine ⟨fun i => ?_,fun E _ g a => (good q 0).1.partition_cut g a⟩
  simpa [Slack.budget] using (good q 0).2 i

/-- Corollary to Theorem 24 in orders at least four. One sequence of
boxes precedes the choice of field extension, coefficients, threshold and
comparison theorem. Neither converse is used to select the letters. -/
theorem higher_joint (T : Fin s → (∀ i, V i) → F) (hd : 4 ≤ Fintype.card I) :
    let d := Fintype.card I
    let n := d-1
    ∃ S : ℕ → ∀ i, Finset (V i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card^2 ≤ 16^(twicePower n + 1) * (Slack.slackConstant n*s)^2 * q^(twicePower n-1)) ∧
      ∀ (E : Type) [Field E] [Fintype E] (g : F →+* E),
        let B := fun j x => g (T j x)
        (Converse I E (generalFactor d) → Guarantees B (S q) q (generalFactor d)) ∧
        (4^(d^2) ≤ Fintype.card E → Converse I E (largeFactor d) →
          Guarantees B (S q) q (largeFactor d)) := by
  obtain ⟨S,mono,hs⟩ := higher_boxes T hd
  refine ⟨S,mono,fun q => ⟨(hs q).1,?_⟩⟩
  intro E _ _ g B
  have cut := (hs q).2 E g
  exact ⟨guarantees B (S q) cut (factors hd).1,fun _ => guarantees B (S q) cut (factors hd).2⟩

end SliceCore.Block.Rectangular.RankCut
