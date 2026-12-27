module

public import TapeConsumerVerify

@[expose] public section

namespace ThresholdCounting.TapeConsumer
open AnsweringTape Finset ProductPanel

/-- The coefficient in the solver/printer/verifier budget before list handling. -/
def coefficient (C q R u : ℕ) :=
  1 + 2*C + q + (2*q+1)*u + 1 + ((2+2*C)*60 + (q+3)*198201*R) +
    (6 + 2*C + 3*R + q) + 2

private lemma overhead {A H S T B M N E : ℕ} (hb : B ≤ A + H + S)
    (h : A + S + T ≤ E) (hh : H ≤ E) (hm : N * M ≤ E) (hn : 0 < N) (hp : 0 < M) :
    B + T + 2 * M + 3 * (N * M) + N ≤ 8 * E := by
  have := Nat.le_mul_of_pos_left M hn
  have := Nat.le_mul_of_pos_right N hp
  omega

variable {n C v q p R : ℕ} (V : Verifier n v q) (P : Printer n C v q)
  (c : Caps v p) (d u : ℕ)

/-- The `60, 198201` solver budget includes the measured setup. A unit per
input/round pair is bounded separately, so no positive lower bound on the
external verifier's clock is assumed. -/
theorem exponential (s : Schedule n q d R c) :
    (run V P c d u).cost ≤ 2 ^ ((coefficient C q R u + 3) * n) := by
  have h := AnsweringTape.exponential P c s V u 60 198201
  let E := 2 ^ (coefficient C q R u * n)
  have hn := s.large
  have hh : Fintype.card (Index n C) ≤ E := by
    refine (index_bound n C).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n ?_))
    unfold coefficient
    omega
  let unit : Verifier n v q := ⟨V.run, fun _ _ => 1, fun _ _ => Nat.one_le_pow _ _ (by omega)⟩
  have hm : 2 ^ n * m P c d ≤ E := by
    have hu : verification P c d unit = 2 ^ n * m P c d := by simp [verification, unit, Bits]
    rw [← hu]
    refine (verify_bound P c s unit).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n ?_))
    unfold coefficient
    omega
  obtain ⟨hp, _, _, _, hb⟩ := build_spec P c d u
  rw [run_cost]
  refine (overhead hb h hh hm (by positivity) hp).trans ?_
  change 2 ^ 3 * 2 ^ (coefficient C q R u * n) ≤ _
  rw [← pow_add, add_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Read a stored flag, not a new invocation of the verifier. -/
def Output.flag (r : Output n v) (x : Bits n) (j : ℕ) : Bool :=
  (r.rows x).flags[j]?.getD false

theorem flag_eq (x : Bits n) (j : Fin (m P c d)) :
    (run V P c d u).val.flag x j.val = verify P c d V.run x j := by
  rw [Output.flag, run_val]
  simp [j.isLt]

/-- A single input with a score suffices for its own output, without a
promise on the other inputs. -/
theorem found (x : Bits n) (hx : HasScore P c d x V.run) :
    let r := (run V P c d u).val
    ∃ y ∈ r.words, (r.rows x).first = some y ∧ V.run x y = true := by
  obtain ⟨y, hy, hok⟩ := findTape_spec P c d V.run x hx
  have hfirst : ((run V P c d u).val.rows x).first = some y := by rw [run_val]; exact hy
  refine ⟨y, ?_, hfirst, hok⟩
  rw [run_rows] at hfirst
  exact List.mem_of_find?_eq_some hfirst

/-- All inputs share the same list. Both conclusions refer to the measured
Boolean matrix, including multiplicities of equal tapes. -/
theorem simultaneous (h : ∀ x, HasScore P c d x V.run) :
    let r := (run V P c d u).val
    (∀ x, ∃ j : Fin (m P c d), r.flag x j.val = true) ∧
    ∃ j : Fin (m P c d), 2 ^ n ≤ m P c d * (univ.filter fun x => r.flag x j.val = true).card := by
  simpa only [flag_eq] using AnsweringTape.simultaneous P c d V.run h

private lemma reverse_freq (xs : List (Bits v)) (test : Bits v → Bool) :
    eventFrequency (A := Alphabet v) xs.reverse.get test = eventFrequency xs.get test := by
  have h := FamilyStored.frequency_reverse (A := Alphabet v) xs.get test
  rw [List.ofFn_get] at h
  exact h

/-- The dimensions do not require a successful print or a score. In
particular the empty extra string is present at every input, and even if
every slot is rejected there is a positive number of rounds. -/
theorem dimensions :
    0 < Fintype.card (Index n C) ∧
    Nat.clog 2 (Fintype.card (Index n C)) ≤ n + Nat.clog 2 (Fintype.card (Witness n C)) ∧
    0 < (run V P c d u).val.words.length ∧
    (run V P c d u).val.words.length =
      Families.listLength (Families.patterns (K P c d)) (Fintype.card (Index n C)) (eps p) ∧
    (run V P c d u).val.words.length ≤ 8 * (c.B + Fintype.card (Index n C)) * (2 ^ p) ^ 2 := by
  rw [run_words, List.length_ofFn]
  exact ⟨Fintype.card_pos_iff.mpr ⟨(fun _ => false, ⟨0, fun _ => false⟩)⟩, log_count n C,
    (build_spec P c d u).1, rfl, length_bound P c d⟩

/-- **Finding an answering tape.** For the printer/validation tariff and
external Boolean trial specified above, a single measured construction returns
the entire nonempty list and all trial results. The rate condition is needed
only for the cost, not for the event approximation or verification results. -/
theorem answering_tapes (s : Schedule n q d R c) :
    let r := run V P c d u
    v ≤ n ^ q ∧ 0 < m P c d ∧ r.val.words.length = m P c d ∧
    r.val.words = List.ofFn (tapes P c d) ∧
    (∀ y ∈ r.val.words, 0 < wordMass (fair v) y) ∧
    (∀ (i : Index n C) (event : (K P c d i → Bool) → Bool),
      |eventFrequency r.val.words.get (event ∘ Families.answers (tablesOf P c d) (thresholds P c d) i) -
        eventMass (fair v) (event ∘ Families.answers (tablesOf P c d) (thresholds P c d) i)| ≤ eps p) ∧
    (∀ x, r.val.rows x = ⟨List.ofFn (verify P c d V.run x), findTape P c d V.run x⟩) ∧
    (∀ x, HasScore P c d x V.run →
      ∃ y ∈ r.val.words, (r.val.rows x).first = some y ∧ V.run x y = true) ∧
    ((∀ x, HasScore P c d x V.run) →
      ∃ j : Fin (m P c d), 2 ^ n ≤ m P c d * (univ.filter fun x => r.val.flag x j.val = true).card) ∧
    r.cost ≤ 2 ^ ((coefficient C q R u + 3) * n) := by
  obtain ⟨hp, hl, hs, he, _⟩ := build_spec P c d u
  have hr : (run V P c d u).val.words = (build P c d u).val.reverse := rfl
  refine ⟨tape_bits c s, hp, ?_, run_words V P c d u, ?_, ?_, run_val V P c d u,
    found V P c d u, fun h => (simultaneous V P c d u h).2, exponential V P c d u s⟩
  · rw [hr, List.length_reverse, hl]
  · rw [hr]; exact fun y hy => hs y (List.mem_reverse.mp hy)
  · intro i event
    rw [hr, reverse_freq]
    exact he i event

#check dimensions
#check exponential
set_option pp.funBinderTypes true in
#check answering_tapes
#print axioms dimensions
#print axioms exponential
#print axioms found
#print axioms simultaneous
#print axioms answering_tapes

end ThresholdCounting.TapeConsumer
