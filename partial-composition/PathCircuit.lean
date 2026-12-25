module
public import PathTests

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead
open scoped Classical

/-- Only patterns realized by failing inputs feed the history AND. Thus even
    on an empty input, padding needs no constant literal. -/
theorem Traces.circuit {K h : ℕ} {P : Tape → Prop} (t : Traces K h P) (n : ℕ) :
    ∃ f : Cube (Fin n × Bool) → Bool → Prop, Circuit (2^h * (h+1) * 2^K) 3 f ∧
      ∀ b : Fin n → Bool, ∀ s, f (literals b) s ↔ P (extend b) := by
  obtain ⟨F, small, spec, _⟩ := t
  choose S size localize using (show ∀ a j, ∃ S : Finset ℕ, S.card ≤ K ∧
      ∀ x y : Tape, (∀ i ∈ S, x i = y i) → (F a j x ↔ F a j y) from small)
  let Test := History h × Fin (h+1)
  let Clause := Σ p : Test, (↥(S p.1 p.2) → Bool)
  let wire : Clause → Fin n × Bool → Prop := fun z l =>
    ∃ m : l.1.val ∈ S z.1.1 z.1.2, l.2 ≠ z.2 ⟨l.1.val,m⟩
  let check : History h → Clause → Prop := fun a z => z.1.1 = a ∧
    ∃ c : Fin n → Bool, ¬ F z.1.1 z.1.2 (extend c) ∧ ∀ i, z.2 i = extend c i.val
  let output : Unit → History h → Prop := fun _ _ => True
  have first : Fintype.card Clause ≤ 2^h * (h+1) * 2^K := by
    unfold Clause
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Test, 2^K := by
        apply Finset.sum_le_sum
        intro p _
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        exact Nat.pow_le_pow_right (by decide) (size p.1 p.2)
      _ = _ := by simp [Test]
  have middle : Fintype.card (History h) ≤ 2^h * (h+1) * 2^K := by
    rw [history_card]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos h)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have last : Fintype.card Unit ≤ 2^h * (h+1) * 2^K := by
    rw [Fintype.card_unit]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨_, Circuit.disj wire first (Circuit.conj check middle
    (Circuit.disj output last (Circuit.ports (fun _ => ())))), ?_⟩
  intro b s
  simp only [anyGate, allGate, decide_eq_true_eq, output, true_and, spec]
  apply exists_congr
  intro a
  constructor
  · intro pass j
    by_contra fail
    let z : Clause := ⟨(a,j), fun i => extend b i.val⟩
    obtain ⟨l, ⟨m, ne⟩, hit⟩ := pass z ⟨rfl, b, fail, fun _ => rfl⟩
    apply ne
    change l.2 = extend b l.1.val
    simpa [literals, extend] using (show b l.1 = l.2 by simpa [literals] using hit).symm
  · rintro pass ⟨⟨d,j⟩, u⟩ ⟨rfl, c, fail, pat⟩
    by_contra miss
    apply fail
    apply (localize d j (extend b) (extend c) _).mp (pass j)
    intro i hi
    by_cases valid : i < n
    · rw [← pat ⟨i,hi⟩]
      by_contra ne
      apply miss
      exact ⟨(⟨i,valid⟩, b ⟨i,valid⟩), ⟨hi, by simpa [extend, valid] using ne⟩,
        by simp [literals]⟩
    · simp [extend, valid]

#check Traces.circuit
#print axioms Traces.circuit
end PartialComposition.Secret.Linear.LocalRead
