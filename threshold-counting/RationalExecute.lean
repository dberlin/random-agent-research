module

public import RationalRoster

@[expose] public section

namespace ThresholdCounting.ProductPanel
open Finset

variable {I K : Type} {A : I → Type} {J : K → Type} {b : K → ℕ} {d : ℕ} {ε : ℚ}

lemma ordered_product {T : Type} [Fintype T] (order : Order T) (t : T → RationalFactor A)
    (x : Word A) : value (order.items.map t) x = ∏ r, phaseValue ((t r).eval x) := by
  have e (l : List T) : value (l.map t) x = (l.map fun r => phaseValue ((t r).eval x)).prod := by
    induction l <;> simp_all
  classical
  rw [e,← List.prod_toFinset _ order.unique,order.complete]

variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]

def compile (ko : Order K) (terms : Order (Σ i, J i)) (ε : ℚ)
    (f : ∀ i, J i → LocalScore A d) (u : Tests b ε) : Test A :=
  let δ := localAccuracy ε (Fintype.card (Box b)) terms.items.length
  let precision := phasePrecision δ
  terms.items.map fun r => ⟨(f r.1 r.2).scope,
    rationalLocalPhase ko.items precision f u.1 u.2.val.val r⟩

omit [∀ i, Fintype (J i)] in
lemma compile_valid (ko : Order K) (terms : Order (Σ i, J i)) (ε : ℚ)
    (f : ∀ i, J i → LocalScore A d) (u : Tests b ε) : Valid (compile ko terms ε f u) d := by
  intro t ht
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
  refine ⟨(f r.1 r.2).size, fun _ => (rationalTurn_spec _ _).1, fun x y h => ?_⟩
  simp only [rationalLocalPhase,(f r.1 r.2).localValue x y h]

lemma compile_value (ko : Order K) (terms : Order (Σ i, J i)) (ε : ℚ)
    (f : ∀ i, J i → LocalScore A d) (u : Tests b ε) :
    value (compile ko terms ε f u) = rationalTest ko.items ε f u := by
  classical
  funext x
  unfold compile
  dsimp only
  rw [ordered_product,terms.length]; rfl

def precision (b : K → ℕ) (ε : ℚ) : ℚ := ε / (4 * Fintype.card (Box b))

lemma precision_pos (b : K → ℕ) (he : 0 < ε) : 0 < precision b ε := by
  unfold precision; positivity

lemma precision_cast (b : K → ℕ) (ε : ℚ) : (precision b ε : ℝ) = tolerance b ε := by
  unfold precision tolerance; push_cast; rfl

variable [DecidableEq I] [∀ i, DecidableEq (A i)]

/-- Build the panel once and return the supported list together with the number
of compressor invocations. The event to be queried is not an input. -/
def execute (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) (b : K → ℕ) (he : 0 < ε)
    (f : ∀ i, J i → LocalScore A d) :=
  supported w letters io d (precision b ε) (precision_pos b he)
    (panelRoster ko b he) (compile ko terms ε f)

variable [Fintype I] [∀ i, Fintype (A i)]

/-- All probability statements concern original (unrepaired) words and comparisons. -/
theorem execute_spec (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) (b : K → ℕ) (he : 0 < ε)
    (f : ∀ i, J i → LocalScore A d) (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1)
    (hs : ∀ x i, |scores f x i| < half (b i)) :
    let D := (execute w letters io ko terms b he f).1
    let out := fun x => answers (scores f x)
    (∀ j, 0 < wordMass w (D j)) ∧ ∀ event : (K → Bool) → Bool,
      eventFrequency D (event ∘ out) ∈ Set.Icc (0 : ℚ) 1 ∧
      |eventFrequency D (event ∘ out) - eventMass w (event ∘ out)| ≤ 3 * ε / 4 := by
  intro D out
  have hpos : 0 < (ε : ℝ) := by exact_mod_cast he
  have : Nonempty (Tests b ε) := panel_nonempty b hpos
  have : ∀ i, Nonempty (A i) := fun i => ⟨(letters i).head⟩
  have h (i) (a) : (0 : ℝ) ≤ w i a := by exact_mod_cast hw i a
  have mass (i) : ∑ a, (w i a : ℝ) = 1 := by exact_mod_cast total i
  let us := panelRoster ko b he
  have hm := count_pos (n := io.items.length) (roster_pos us) (precision_pos b he)
  obtain ⟨support,good⟩ := supported_compression w letters io h mass d _ (precision_pos b he)
    us (compile ko terms ε f) (compile_valid ko terms ε f)
  refine ⟨fun j => ?_,fun event => ⟨eventFrequency_mem hm D _,?_⟩⟩
  · rw [← Rat.cast_pos (K := ℝ),wordMass_cast]; exact support j
  · simp only [compile_value,precision_cast] at good
    have bound := joint_for_list h mass hpos (by positivity : 0 < (Fintype.card (Box b) : ℝ))
      (rationalTest (b := b) ko.items ε f) hm D good out (rational_panel ko.perm he f hs) event
    rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_sub, ← Real.norm_eq_abs,
      ← Complex.norm_real, Complex.ofReal_sub, eventFrequency_cast, eventMass_cast]
    push_cast
    exact bound

omit [∀ i, Fintype (J i)] in
theorem execute_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) (b : K → ℕ) (he : 0 < ε) (hr : ε ≤ 1)
    (f : ∀ i, J i → LocalScore A d) {M : ℝ} (hm : 1 ≤ M)
    (ha : ∀ i, (Fintype.card (A i) : ℝ) ≤ M) :
    ((execute w letters io ko terms b he f).2 : ℝ) ≤
      (64 * Fintype.card (Tests b ε) * (max 1 (Fintype.card I : ℝ)) ^ 2 * M *
        Fintype.card (Box b) / ε) ^ (9 * (2 ^ d - 1)) := by
  have : ∀ i, Nonempty (A i) := fun i => ⟨(letters i).head⟩
  unfold execute supported
  dsimp only
  rw [compress_cost,precision_cast]
  exact panel_calls d b (by exact_mod_cast he) (by exact_mod_cast hr) M hm ha

end ThresholdCounting.ProductPanel
