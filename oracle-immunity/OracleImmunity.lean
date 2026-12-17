module
public import Precision

@[expose] public section

/-! The transfer theorem: one martingale for an entire table of binary tests.
The mathematical inputs are agreement, balance and two conditional fooling bounds. -/
namespace Oracle
open Word

/-- Infinite on the sparse sequence of unary lengths. -/
def Often (p : ℕ → Prop) := ∀ n, ∃ j, n ≤ j ∧ p j

def Later (p : ℕ → Prop) := ∃ n, ∀ j, n ≤ j → p j

def budget (j : ℕ) : ℚ := reserve j / 32

theorem budget_bounds (j : ℕ) : 0 < budget j ∧ budget j ≤ 1/32 := by
  have h : reserve j ≤ 1 := by
    induction j with
    | zero => simp [reserve]
    | succ j ih => rw [reserve_step]; linarith
  unfold budget; constructor <;> linarith [reserve_pos j]

theorem budget_step (j : ℕ) : budget (j+1) = budget j / 2 := by
  unfold budget; rw [reserve_step]; ring

/-- Rates are empirical fractions for separately counted positive and negative events. -/
structure Trial where
  test : Test
  bits : ℕ
  plusCount : Word → ℕ
  minusCount : Word → ℕ

def Trial.rate (U : Trial) (f : Word → ℕ) (w : Word) : ℚ := (f w : ℚ) / 2^U.bits

def Trial.forecast (U : Trial) (w : Word) :=
  (U.rate U.plusCount w - U.rate U.minusCount w) / 4

abbrev Table := ℕ → ℕ → Trial

def desk (R : Table) : Desk := fun i j => (R i j).forecast

variable (L : Calendar) (R : Table)

def finalWord (A : Tape) (j : ℕ) := view A (L.atTime (j+1))

def picks (i : ℕ) (A : Tape) (j : ℕ) := (R i j).test.select (finalWord L A j) = true

def hit (i : ℕ) (A : Tape) (j : ℕ) := (R i j).test.target (finalWord L A j) = true

/-- Primitive probabilistic hypotheses, uniform over the words of each specified length. -/
structure SoundStage (i j : ℕ) : Prop where
  agreement : ∀ w, len w = L.atTime j →
    mean (R i j).test.agree (L.atTime (j+1)-L.atTime j) w ≤ 1/2 + budget j
  balance : ∀ w, len w = L.atTime j →
    mean (R i j).test.yes (L.atTime (j+1)-L.atTime j) w ≤ 1/2 + budget j
  fooling : ∃ e : ℚ, 0 ≤ e ∧ (L.atTime (j+1) : ℚ)*e ≤ budget j ∧
    ∀ w, L.atTime j < len w → len w ≤ L.atTime (j+1) →
      |(R i j).rate (R i j).plusCount w - mean (R i j).test.plus (L.atTime (j+1)-len w) w| ≤ e ∧
      |(R i j).rate (R i j).minusCount w - mean (R i j).test.minus (L.atTime (j+1)-len w) w| ≤ e

theorem gain (i j : ℕ) (A : Tape) (hij : i ≤ j) (s : SoundStage L R i j) :
    1 + (R i j).test.reward (finalWord L A j) - 2*budget j ≤
      (market L (delay (desk R) i) j).factor (finalWord L A j) := by
  obtain ⟨e,he,hs,hf⟩ := s.fooling
  let S := market L (delay (desk R) i) j
  have err : Accurate S (R i j).test e := by
    intro w h₀ h₁
    obtain ⟨hp,hm⟩ := hf w h₀ h₁
    rw [abs_le] at hp hm ⊢
    simp only [S, market, delay, ite_eq_left hij, desk, Trial.forecast, mean_diff]
    constructor <;> linarith [hp.1,hp.2,hm.1,hm.2]
  have sm : (S.stop : ℚ)*e ≤ 1/4 := hs.trans ((budget_bounds j).2.trans (by norm_num))
  have tr := track S _ A he err sm (L.increasing.monotone (Nat.le_succ j)) le_rfl
  change |S.factor (finalWord L A j) - (1 + mean _ (L.atTime (j+1) - L.atTime (j+1)) _ -
      mean _ (L.atTime (j+1)-L.atTime j) (view A (L.atTime j)))| ≤
      ((L.atTime (j+1)-L.atTime j : ℕ) : ℚ)*e at tr
  rw [Nat.sub_self, mean, abs_le] at tr
  have hle : ((L.atTime (j+1)-L.atTime j : ℕ) : ℚ)*e ≤ budget j := by
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_right _ he
    exact_mod_cast Nat.sub_le _ _
  have ha := s.agreement _ (len_view A (L.atTime j))
  have hb := s.balance _ (len_view A (L.atTime j))
  have hc := mean_agreement (R i j).test (L.atTime (j+1)-L.atTime j) (view A (L.atTime j))
  change 1 + (R i j).test.reward (view A (L.atTime (j+1))) - 2*budget j ≤ S.factor (finalWord L A j)
  linarith [tr.1, (budget_bounds j).1]

/-- Compensating the entire future loss budget turns sparse multiplicative
wins into fixed-size increments, without any convergence hypothesis. -/
def adjusted (v : ℕ → ℚ) (j : ℕ) := v j * (1-4*budget j)

theorem grow (v : ℕ → ℚ) (pos : ∀ j, 0 < v j) (p : ℕ → Prop) [DecidablePred p] (freq : Often p)
    (N : ℕ) (step : ∀ j, N ≤ j → v j * (1 + (if p j then 1/4 else 0) - 2*budget j) ≤ v (j+1))
    (c : ℚ) : ∃ j, N ≤ j ∧ c < v j := by
  have apos (j) : 0 < adjusted v j :=
    mul_pos (pos j) (by linarith [(budget_bounds j).2])
  have inc (j) (hj : N ≤ j) : adjusted v j ≤ adjusted v (j+1) ∧
      (p j → adjusted v j + adjusted v j / 8 ≤ adjusted v (j+1)) := by
    have h := mul_le_mul_of_nonneg_right (step j hj)
      (show 0 ≤ 1-2*budget j by linarith [(budget_bounds j).2])
    unfold adjusted; rw [budget_step]
    have sq := mul_nonneg (pos j).le (sq_nonneg (budget j))
    have prod := mul_pos (pos j) (budget_bounds j).1
    split at h
    · have full : v j * (1 - 4*budget j) + v j * (1 - 4*budget j) / 8 ≤
          v (j+1) * (1 - 4 * (budget j / 2)) := by linarith [pos j]
      exact ⟨(le_add_of_nonneg_right (div_nonneg (apos j).le (by norm_num))).trans full,
        fun _ => full⟩
    · constructor
      · linarith
      · intro hp; contradiction
  have mono (i j) (hi : N ≤ i) (h : i ≤ j) : adjusted v i ≤ adjusted v j := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact ih.trans (inc j (hi.trans h)).1
  have many (n : ℕ) : ∃ j, N ≤ j ∧ n * (adjusted v N / 8) ≤ adjusted v j := by
    induction n with
    | zero => exact ⟨N,le_rfl, by simpa using (apos N).le⟩
    | succ n ih =>
      obtain ⟨i,hi,ha⟩ := ih
      obtain ⟨j,hj,hp⟩ := freq i
      have hn := hi.trans hj
      refine ⟨j+1,by omega, ?_⟩
      rw [Nat.cast_succ]
      linarith [mono i j hi hj, mono N j le_rfl hn, (inc j hn).2 hp]
  have hu : 0 < adjusted v N / 8 := div_pos (apos N) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (c / (adjusted v N / 8))
  obtain ⟨j,hj,hbig⟩ := many n
  refine ⟨j,hj, ((div_lt_iff₀ hu).mp hn).trans_le (hbig.trans ?_)⟩
  unfold adjusted
  linarith [mul_pos (pos j) (budget_bounds j).1]

/-- If selections occur infinitely often and eventually never err, the *same*
mixture succeeds, regardless of the account witnessing the violation. -/
theorem capture (i : ℕ) (A : Tape) (honest : Later (SoundStage L R i))
    (freq : Often (picks L R i A)) (correct : Later fun j => picks L R i A j → hit L R i A j) :
    Wins (mixture L (desk R)) A := by
  classical
  obtain ⟨n,hn⟩ := honest
  obtain ⟨m,hm⟩ := correct
  let N := n+m+i+1
  let v := equity L (delay (desk R) i) A
  have pos (j) : 0 < v j := book_pos ..
  have step (j) (hj : N ≤ j) :
      v j * (1 + (if picks L R i A j then 1/4 else 0) - 2*budget j) ≤ v (j+1) := by
    unfold N at hj
    have hg := gain L R i j A (by omega) (hn j (by omega))
    have hw : (R i j).test.reward (finalWord L A j) = if picks L R i A j then 1/4 else 0 := by
      split
      · next h =>
        have hh := hm j (by omega) h
        unfold picks at h; unfold hit at hh
        norm_num [Test.reward, Test.plus, Test.minus, h,hh,bit]
      · next h =>
        unfold picks at h
        simp [Test.reward, Test.plus, Test.minus, Bool.eq_false_iff.mpr h, bit]
    rw [hw] at hg
    unfold v; rw [compound]
    exact mul_le_mul_of_nonneg_left hg (pos j).le
  intro c
  obtain ⟨j,hj,hw⟩ := grow v pos _ freq N step (c / reserve (i+1))
  have hlen : i < len (view A (L.atTime j)) := by
    rw [len_view]; exact lt_of_lt_of_le (by unfold N at hj; omega : i < j) (L.increasing.id_le j)
  refine ⟨L.atTime j, ?_⟩
  rw [div_lt_iff₀ (reserve_pos _), mul_comm] at hw
  exact hw.trans_le (dominates L _ _ _ hlen)

def Immune (X : ℕ → Prop) (C : (ℕ → Prop) → Prop) :=
  Often X ∧ ∀ E, C E → Often E → ¬ (∀ j, E j → X j)

/-- A language and its relative complement on the tally support. The two cover
premises express enumeration only: each selector and the corresponding target
occur together (up to finite differences) in some account. -/
def Covers (A : Tape) (X : ℕ → Prop) (C : (ℕ → Prop) → Prop) :=
  ∀ E, C E → ∃ i, Later fun j => (picks L R i A j ↔ E j) ∧ (hit L R i A j ↔ X j)

theorem errors (A : Tape) (ok : ∀ i, Later (SoundStage L R i))
    (loses : ¬ Wins (mixture L (desk R)) A) {X C} (cov : Covers L R A X C)
    {E} (he : C E) (ho : Often E) : Often (fun j => E j ∧ ¬X j) := by
  obtain ⟨i,n,h⟩ := cov E he
  intro k
  by_contra bad
  apply loses
  apply capture L R i A (ok i)
  · intro m
    obtain ⟨j,hj,hp⟩ := ho (n+m)
    exact ⟨j,by omega,(h j (by omega)).1.mpr hp⟩
  · refine ⟨n+k, fun j hj hp => (h j (by omega)).2.mpr ?_⟩
    by_contra hx
    exact bad ⟨j,by omega,(h j (by omega)).1.mp hp,hx⟩

theorem simultaneous (A : Tape) (ok : ∀ i, Later (SoundStage L R i))
    (loses : ¬ Wins (mixture L (desk R)) A) (X : ℕ → Prop) (C B : (ℕ → Prop) → Prop)
    (hc : Covers L R A X C) (hb : Covers L R A (fun j => ¬X j) B)
    (oneC : C (fun _ => True)) (oneB : B (fun _ => True)) :
    Immune X C ∧ Immune (fun j => ¬X j) B := by
  have always : Often (fun _ => True) := fun n => ⟨n,le_rfl,trivial⟩
  have ce {E} (h : C E) := errors L R A ok loses hc h
  have be {E} (h : B E) := errors L R A ok loses hb h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro n; obtain ⟨j,hj,_,h⟩ := be oneB always n; exact ⟨j,hj,not_not.mp h⟩
  · intro E he heo hs; obtain ⟨j,_,h,hx⟩ := ce he heo 0; exact hx (hs j h)
  · intro n; obtain ⟨j,hj,_,h⟩ := ce oneC always n; exact ⟨j,hj,h⟩
  · intro E he heo hs; obtain ⟨j,_,h,hx⟩ := be he heo 0; exact hx (hs j h)

theorem desk_fits (h : ∀ i j, (R i j).bits ≤ seedBits j) : Fits calendar (desk R) := by
  intro i j w
  have h₀ := Grid.rate (R i j).bits ((R i j).plusCount w)
  have h₁ := Grid.rate (R i j).bits ((R i j).minusCount w)
  have hp := Grid.half (Grid.half (h₀.sub h₁))
  simp only [desk, Trial.forecast, Trial.rate]
  rw [show ∀ z : ℚ, z / 4 = z / 2 / 2 by intro z; ring]
  exact hp.pad (Nat.add_le_add_right ((h i j).trans (seed_cap j)) 2)

/-- Joint finite-output, resource and immunity transfer. The last quantifier
over classes is *inside* the choice of the single explicit martingale. -/
theorem transfer (space : ∀ i j, (R i j).bits ≤ seedBits j)
    (ok : ∀ i, Later (SoundStage calendar R i)) :
    ∃ M : Price, M empty = 1 ∧ Fair M ∧
      (∀ w, 0 < M w ∧ M w ≤ 2^len w ∧ Grid (len w * width (len w) + len w) (M w)) ∧
      ∀ A, ¬ Wins M A → ∀ X C B, Covers calendar R A X C →
        Covers calendar R A (fun j => ¬ X j) B →
        C (fun _ => True) → B (fun _ => True) →
        Immune X C ∧ Immune (fun j => ¬ X j) B := by
  exact ⟨mixture calendar (desk R), rfl, mixture_fair calendar (desk R),
    fun w => ⟨mixture_pos .., mixture_upper .., mixture_grid _ _ (desk_fits R space) w⟩,
    fun A => simultaneous calendar R A ok⟩

#print axioms transfer
end Oracle
