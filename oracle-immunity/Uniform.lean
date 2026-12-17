module
public import OracleImmunity

@[expose] public section

/-! Instantiation by fresh seed completions. Depth-dependent polynomial
thresholds appear only in the proofs, not as parameters of the martingale. -/
namespace Oracle
open Word

abbrev Tests := ℕ → ℕ → Test
/-- Stage, seed, and position in the lexicographic sequence. -/
abbrev Source := ℕ → ℕ → ℕ → Bool

def extend (x : Tape) (w : Word) : ℕ → Word
  | 0 => w
  | n+1 => push (extend x w n) (x (len w+n))

theorem extend_len (x : Tape) (w : Word) (n : ℕ) : len (extend x w n) = len w + n := by
  induction n <;> simp_all [extend,len, Nat.add_assoc]

def sample (G : Source) (j : ℕ) (w : Word) (seed : ℕ) : Word :=
  extend (G j seed) w (calendar.atTime (j+1) - len w)

theorem sample_len (G : Source) (j seed : ℕ) (w : Word) (hw : len w ≤ calendar.atTime (j+1)) :
    len (sample G j w seed) = calendar.atTime (j+1) := by
  rw [sample,extend_len,Nat.add_sub_of_le hw]

/-- Counts in an initial segment of the seed space, including partial counters. -/
def count (event : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => count event n + if event n then 1 else 0

theorem count_bound (event : ℕ → Bool) (n : ℕ) : count event n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [count]; split <;> omega

def seeds (G : Source) (T : Tests) : Table := fun i j =>
  let test := T i j
  let total := 2^seedBits j
  { test := test, bits := seedBits j,
    plusCount := fun w => count (fun seed => let v := sample G j w seed
                                             test.select v && test.target v) total,
    minusCount := fun w => count (fun seed => let v := sample G j w seed
                                              test.select v && !test.target v) total }

theorem cube_power (n : ℕ) (hn : 10 ≤ n) : n^3 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h : 10*n^2 ≤ n^3 := by
      rw [pow_succ n 2, mul_comm (n^2) n]
      exact Nat.mul_le_mul_right (n^2) hn
    nlinarith

/-- Every fixed power of the field degree eventually fits the independence. -/
theorem independence (c j : ℕ) (hc : c ≤ j) (hj : 6 ≤ j) :
    tally (j+1) ^ c ≤ 2 ^ tally j := by
  have he := expo_lower j
  have h : expo (j+1) * c ≤ tally j := by
    rw [expo]
    refine le_trans ?_ (cube_power (expo j) (by omega))
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  unfold tally at *
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem reserve_anti {m n : ℕ} (h : m ≤ n) : reserve n ≤ reserve m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [reserve_step]; linarith [reserve_pos n]

theorem budget_eq (j : ℕ) : budget j = reserve (j+5) := by
  unfold budget reserve; rw [pow_add]; ring

/-- Convert an exponential-in-tally-length hardness error to a stage budget. -/
theorem hardness_budget (c j : ℕ) (hc : 0 < c) (hj : c ≤ j) :
    reserve (tally j / c) ≤ budget j := by
  rw [budget_eq]
  apply reserve_anti
  rw [Nat.le_div_iff_mul_le hc]
  have he := expo_lower j
  refine le_trans ?_ (square_power (expo j) (by omega))
  have hsq := Nat.pow_le_pow_left he 2
  nlinarith

/-- Union of the per-step error budgets over a whole stage. -/
theorem fooling_budget (j : ℕ) :
    (calendar.atTime (j+1) : ℚ) * reserve (3*tally (j+1)) ≤ budget j := by
  let u := tally (j+1)
  have he := expo_lower (j+1)
  have hu : j+5 ≤ u := by
    apply le_trans _ (square_power (expo (j+1)) (by omega))
    nlinarith
  have hs : (calendar.atTime (j+1) : ℚ) ≤ 2^u := by
    exact_mod_cast (show calendar.atTime (j+1) ≤ 2^u from Nat.sub_le _ _)
  calc
    _ ≤ 2^u * reserve (3*u) := mul_le_mul_of_nonneg_right hs (reserve_pos _).le
    _ = reserve (2*u) := by
      unfold reserve
      rw [show 3*u = u+2*u by omega, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := by rw [budget_eq]; apply reserve_anti; omega

/-- Quantitative inputs in the form supplied by the circuit arguments. Neither
premise refers to capital, success, selection frequency or immunity. -/
structure CircuitInputs (R : Table) (i : ℕ) : Prop where
  hard : ∃ c : ℕ, 0 < c ∧ Later fun j => ∀ w, len w = calendar.atTime j →
    mean (R i j).test.agree (calendar.atTime (j+1)-calendar.atTime j) w ≤
      1/2 + reserve (tally j / c) ∧
    mean (R i j).test.yes (calendar.atTime (j+1)-calendar.atTime j) w ≤
      1/2 + reserve (tally j / c)
  fool : ∃ c : ℕ, Later fun j => tally (j+1)^c ≤ 2^tally j →
    ∀ w, calendar.atTime j < len w → len w ≤ calendar.atTime (j+1) →
      |(R i j).rate (R i j).plusCount w -
        mean (R i j).test.plus (calendar.atTime (j+1)-len w) w| ≤ reserve (3*tally (j+1)) ∧
      |(R i j).rate (R i j).minusCount w -
        mean (R i j).test.minus (calendar.atTime (j+1)-len w) w| ≤ reserve (3*tally (j+1))

theorem stages {R : Table} {i : ℕ} (h : CircuitInputs R i) : Later (SoundStage calendar R i) := by
  obtain ⟨c,hc,m,hard⟩ := h.hard
  obtain ⟨d,n,fool⟩ := h.fool
  refine ⟨m+n+c+d+6,fun j hj => ?_⟩
  have hh := hard j (by omega)
  have hb := hardness_budget c j hc (by omega)
  exact ⟨fun w hw => (hh w hw).1.trans (by linarith),
    fun w hw => (hh w hw).2.trans (by linarith),
    reserve (3*tally (j+1)), (reserve_pos _).le, fooling_budget j,
    fool j (by omega) (independence d j (by omega) (by omega))⟩

theorem uniform_transfer (G : Source) (T : Tests) (bounds : ∀ i, CircuitInputs (seeds G T) i) :
    ∃ M : Price, M empty = 1 ∧ Fair M ∧
      (∀ w, 0 < M w ∧ M w ≤ 2^len w ∧ Grid (len w * width (len w) + len w) (M w)) ∧
      ∀ A, ¬ Wins M A → ∀ X C B, Covers calendar (seeds G T) A X C →
        Covers calendar (seeds G T) A (fun j => ¬ X j) B →
        C (fun _ => True) → B (fun _ => True) →
        Immune X C ∧ Immune (fun j => ¬ X j) B := by
  exact transfer (seeds G T) (fun _ _ => le_rfl) (fun i => stages (bounds i))

#print axioms uniform_transfer
end Oracle
