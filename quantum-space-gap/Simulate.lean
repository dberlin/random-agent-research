module
public import Compile

/-! Correctness of the simulation of a counter machine on one work tape. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine CappedInstrument

namespace TM
variable {α Q A : Type} (T : TM α Q A) (w : List α)

/-- `c'` is reached from `c` in some number of steps. -/
def Leads (c c' : TConf Q A) : Prop := ∃ n, T.Reaches w n c c'

variable {T w}

theorem Leads.refl (c : TConf Q A) : T.Leads w c c := ⟨0, rfl⟩

theorem Leads.trans {a b c : TConf Q A} (h1 : T.Leads w a b) (h2 : T.Leads w b c) :
    T.Leads w a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, hn.trans hm⟩

/-- Perform one step with a known instruction, then continue. -/
theorem Leads.step_then {q : Q} {inp x : ℕ} {τ : ℕ → A} {pk : ℕ} (i : TInstr Q A)
    (h : T.δ q (Tape.symbol w inp) (τ x) = i) {c' : TConf Q A}
    (rest : T.Leads w ⟨i.next, advance inp i.input, advance x i.work,
      Function.update τ x i.write, max pk (advance x i.work + 1)⟩ c') :
    T.Leads w ⟨.run q, inp, x, τ, pk⟩ c' := by
  subst h
  exact Leads.trans ⟨1, rfl⟩ rest

end TM

theorem update_same {A : Type} {τ : ℕ → A} {x : ℕ} {a : A} (h : τ x = a) :
    Function.update τ x a = τ := by
  subst h
  exact Function.update_eq_self _ _

namespace TM
variable {α Q A : Type} (T : TM α Q A) (w : List α)

theorem step_halted (c : TConf Q A) (h : ∀ q, c.ctl ≠ .run q) : T.step w c = c := by
  unfold step
  cases hc : c.ctl with
  | run q => exact absurd hc (h q)
  | accept => rfl
  | reject => rfl

theorem conf_stable {s : ℕ} (h : ∀ q, (T.conf w s).ctl ≠ .run q) (n : ℕ) :
    T.conf w (s + n) = T.conf w s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, conf_succ, ih, T.step_halted w _ h]

theorem peak_mono_step (c : TConf Q A) : c.peak ≤ (T.step w c).peak := by
  unfold step
  cases c.ctl with
  | run q => exact le_max_left _ _
  | accept => exact le_rfl
  | reject => exact le_rfl

theorem peak_mono {s t : ℕ} (le : s ≤ t) : (T.conf w s).peak ≤ (T.conf w t).peak := by
  induction t, le using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans (by rw [conf_succ]; exact T.peak_mono_step w _)

theorem conf_leads {t : ℕ} {c : TConf Q A} (h : T.Leads w (T.conf w t) c) :
    ∃ n, T.conf w n = c := by
  obtain ⟨n, hn⟩ := h
  exact ⟨t + n, T.conf_reaches w hn⟩

end TM

variable {α P : Type} {ι : Type}

/-- Work tape holding the digits `d i y` of register `i` at cell `y < ℓ`. -/
def encT (d : ι → ℕ → Bool) (ℓ : ℕ) : ℕ → WCell ι :=
  fun y => if y < ℓ then some (decide (y = 0), fun i => d i y) else none

/-- Tape during the update sweep: new digits below `x`, old digits from `x`. -/
def mixT (d s : ι → ℕ → Bool) (ℓ x : ℕ) : ℕ → WCell ι :=
  fun y => if y < ℓ then some (decide (y = 0), fun i => if y < x then s i y else d i y) else none

/-- Tests on the digits below `x`. -/
def accAt (d : ι → ℕ → Bool) (x : ℕ) : Tests ι :=
  (fun i => decide (val (d i) x = 0), fun i j => ord (val (d i) x) (val (d j) x))

theorem accAt_succ (d : ι → ℕ → Bool) (x : ℕ) :
    accStep (accAt d x) (fun i => d i x) = accAt d (x + 1) := by
  refine Prod.ext ?_ ?_
  · funext i
    exact (val_zero_succ (d i) x).symm
  · funext i j
    exact (ord_succ (d i) (d j) x).symm

theorem accAt_zero (d : ι → ℕ → Bool) : accAt d 0 = acc0 := by
  refine Prod.ext ?_ ?_
  · funext i
    simp [accAt, acc0, val]
  · funext i j
    simp [accAt, acc0, val, ord]

namespace CM
variable (M : CM α P ι) (w : List α)

theorem scan_sweep (p : P) (inp : ℕ) (d : ι → ℕ → Bool) (ℓ : ℕ) :
    ∀ (k x pk : ℕ), x + k = ℓ → x + 1 ≤ pk →
      M.compile.Leads w ⟨.run (some (.scan, p, accAt d x, nc)), inp, x, encT d ℓ, pk⟩
        ⟨.run (some (.scan, p, accAt d ℓ, nc)), inp, ℓ, encT d ℓ, max pk (ℓ + 1)⟩ := by
  intro k
  induction k with
  | zero =>
    intro x pk hx hpk
    obtain rfl : x = ℓ := by omega
    rw [max_eq_left hpk]
    exact TM.Leads.refl _
  | succ k ih =>
    intro x pk hx hpk
    have cell : encT d ℓ x = some (decide (x = 0), fun i => d i x) := by
      have : x < ℓ := by omega
      simp [encT, this]
    refine TM.Leads.step_then
      ⟨.run (some (.scan, p, accStep (accAt d x) (fun i => d i x), nc)),
        some (decide (x = 0), fun i => d i x), .stay, .right⟩ (by rw [cell]; rfl) ?_
    change M.compile.Leads w ⟨.run (some (.scan, p, accStep (accAt d x) (fun i => d i x), nc)), inp,
      x + 1, Function.update (encT d ℓ) x (some (decide (x = 0), fun i => d i x)),
      max pk (x + 2)⟩ _
    rw [← cell, Function.update_eq_self, accAt_succ,
      show max pk (ℓ + 1) = max (max pk (x + 2)) (ℓ + 1) by omega]
    exact ih (x + 1) (max pk (x + 2)) (by omega) (by omega)

theorem back_sweep (ph : Phase) (hph : ph = .back1 ∨ ph = .back2) (p : P) (t : Tests ι)
    (inp : ℕ) (τ : ℕ → WCell ι) :
    ∀ (x pk : ℕ), (∀ y, 1 ≤ y → y ≤ x → ∃ b, τ y = some (false, b)) → x + 1 ≤ pk →
      M.compile.Leads w ⟨.run (some (ph, p, t, nc)), inp, x, τ, pk⟩
        ⟨.run (some (ph, p, t, nc)), inp, 0, τ, pk⟩ := by
  intro x
  induction x with
  | zero =>
    intro pk _ _
    exact TM.Leads.refl _
  | succ x ih =>
    intro pk hτ hpk
    obtain ⟨b, hb⟩ := hτ (x + 1) (by omega) le_rfl
    refine TM.Leads.step_then ⟨.run (some (ph, p, t, nc)), some (false, b), .stay, .left⟩
      (by rw [hb]; rcases hph with rfl | rfl <;> rfl) ?_
    change M.compile.Leads w ⟨.run (some (ph, p, t, nc)), inp, x,
      Function.update τ (x + 1) (some (false, b)), max pk (x + 1)⟩ _
    rw [← hb, Function.update_eq_self, max_eq_left (by omega)]
    exact ih pk (fun y h1 h2 => hτ y h1 (by omega)) (by omega)

/-! Digits of the operands and of the result of one step. -/

def dA (p : P) (s : Cell α) (t : Tests ι) (d : ι → ℕ → Bool) (i : ι) : ℕ → Bool :=
  fun y => opA ((M.δ p s t).ops i) (fun k => d k y) i

def dB (p : P) (s : Cell α) (t : Tests ι) (d : ι → ℕ → Bool) (i : ι) : ℕ → Bool :=
  fun y => opB ((M.δ p s t).ops i) (t.1 i) (fun k => d k y)

def sD (p : P) (s : Cell α) (t : Tests ι) (d : ι → ℕ → Bool) (i : ι) : ℕ → Bool :=
  sumDigit (M.dA p s t d i) (M.dB p s t d i) (opC ((M.δ p s t).ops i))

def kD (p : P) (s : Cell α) (t : Tests ι) (d : ι → ℕ → Bool) (i : ι) : ℕ → Bool :=
  carryAt (M.dA p s t d i) (M.dB p s t d i) (opC ((M.δ p s t).ops i))

theorem app_sweep (p : P) (t : Tests ι) (inp : ℕ) (d : ι → ℕ → Bool) (ℓ : ℕ) :
    ∀ (k x pk : ℕ), x + k = ℓ → x + 1 ≤ pk →
      M.compile.Leads w
        ⟨.run (some (.app, p, t, fun i => M.kD p (Tape.symbol w inp) t d i x)), inp, x,
          mixT d (M.sD p (Tape.symbol w inp) t d) ℓ x, pk⟩
        ⟨.run (some (.app, p, t, fun i => M.kD p (Tape.symbol w inp) t d i ℓ)), inp, ℓ,
          mixT d (M.sD p (Tape.symbol w inp) t d) ℓ ℓ, max pk (ℓ + 1)⟩ := by
  intro k
  induction k with
  | zero =>
    intro x pk hx hpk
    obtain rfl : x = ℓ := by omega
    rw [max_eq_left hpk]
    exact TM.Leads.refl _
  | succ k ih =>
    intro x pk hx hpk
    have lt : x < ℓ := by omega
    have cell : mixT d (M.sD p (Tape.symbol w inp) t d) ℓ x x =
        some (decide (x = 0), fun i => d i x) := by
      simp [mixT, lt]
    have upd : Function.update (mixT d (M.sD p (Tape.symbol w inp) t d) ℓ x) x
        (some (decide (x = 0), fun i => M.sD p (Tape.symbol w inp) t d i x)) =
        mixT d (M.sD p (Tape.symbol w inp) t d) ℓ (x + 1) := by
      funext y
      by_cases e : y = x
      · subst e
        simp [mixT, lt]
      · rw [Function.update_of_ne e]
        unfold mixT
        by_cases h : y < ℓ
        · have : (y < x) ↔ (y < x + 1) := by omega
          simp [h, this]
        · simp [h]
    refine TM.Leads.step_then
      ⟨.run (some (.app, p, t, fun i => M.kD p (Tape.symbol w inp) t d i (x + 1))),
        some (decide (x = 0), fun i => M.sD p (Tape.symbol w inp) t d i x), .stay, .right⟩
      (by rw [cell]; rfl) ?_
    change M.compile.Leads w ⟨.run (some (.app, p, t, fun i => M.kD p (Tape.symbol w inp) t d i (x + 1))),
      inp, x + 1, Function.update (mixT d (M.sD p (Tape.symbol w inp) t d) ℓ x) x
        (some (decide (x = 0), fun i => M.sD p (Tape.symbol w inp) t d i x)), max pk (x + 2)⟩ _
    rw [upd, show max pk (ℓ + 1) = max (max pk (x + 2)) (ℓ + 1) by omega]
    exact ih (x + 1) (max pk (x + 2)) (by omega) (by omega)

theorem encT_cell (d : ι → ℕ → Bool) {ℓ y : ℕ} (h : y < ℓ) :
    encT d ℓ y = some (decide (y = 0), fun i => d i y) := by
  simp [encT, h]

theorem encT_blank (d : ι → ℕ → Bool) {ℓ y : ℕ} (h : ℓ ≤ y) : encT d ℓ y = none := by
  simp [encT, Nat.not_lt.mpr h]

theorem encT_back (d : ι → ℕ → Bool) (ℓ : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ ℓ - 1) :
    ∃ b, encT d ℓ y = some (false, b) := by
  refine ⟨fun i => d i y, ?_⟩
  rw [encT_cell d (by omega)]
  have : y ≠ 0 := by omega
  simp [this]

/-- Return to cell zero and perform the action of the counter machine. -/
theorem finish (p : P) (t : Tests ι) (inp : ℕ) (d : ι → ℕ → Bool) (ℓ pk : ℕ) (hℓ : 1 ≤ ℓ)
    (hpk : ℓ ≤ pk) :
    M.compile.Leads w ⟨.run (some (.back2, p, t, nc)), inp, ℓ - 1, encT d ℓ, pk⟩
      ⟨nextSt (M.δ p (Tape.symbol w inp) t).next, advance inp (M.δ p (Tape.symbol w inp) t).input,
        0, encT d ℓ, pk⟩ := by
  refine TM.Leads.trans (M.back_sweep w .back2 (Or.inr rfl) p t inp (encT d ℓ) (ℓ - 1) pk
    (encT_back d ℓ) (by omega)) ?_
  have cell : encT d ℓ 0 = some (true, fun i => d i 0) := by
    rw [encT_cell d (by omega)]
    simp
  refine TM.Leads.step_then ⟨nextSt (M.δ p (Tape.symbol w inp) t).next, some (true, fun i => d i 0),
    (M.δ p (Tape.symbol w inp) t).input, .stay⟩ (by rw [cell]; rfl) ?_
  change M.compile.Leads w ⟨_, _, 0, Function.update (encT d ℓ) 0 (some (true, fun i => d i 0)),
    max pk 1⟩ _
  rw [← cell, Function.update_eq_self, max_eq_left (by omega)]
  exact TM.Leads.refl _

/-- The digits written by the update sweep, with the extension digit, are
those of the new register value. -/
theorem sum_value (p : P) (s : Cell α) (d : ι → ℕ → Bool) (ℓ : ℕ) (i : ι) :
    val (M.sD p s (tests fun k => val (d k) ℓ) d i) ℓ +
      2 ^ ℓ * (M.extBits p s (tests fun k => val (d k) ℓ)
        (fun k => M.kD p s (tests fun k => val (d k) ℓ) d k ℓ) i).toNat =
      ((M.δ p s (tests fun k => val (d k) ℓ)).ops i).apply (fun k => val (d k) ℓ) i := by
  have ad := adder (M.dA p s (tests fun k => val (d k) ℓ) d i)
    (M.dB p s (tests fun k => val (d k) ℓ) d i)
    (opC ((M.δ p s (tests fun k => val (d k) ℓ)).ops i)) ℓ
  have hs := val_lt (M.sD p s (tests fun k => val (d k) ℓ) d i) ℓ
  have hvi := val_lt (d i) ℓ
  have vt := val_true ℓ
  change _ = val (M.sD p s (tests fun k => val (d k) ℓ) d i) ℓ +
    2 ^ ℓ * (M.kD p s (tests fun k => val (d k) ℓ) d i ℓ).toNat at ad
  change val (M.sD p s (tests fun k => val (d k) ℓ) d i) ℓ +
    2 ^ ℓ * (M.kD p s (tests fun k => val (d k) ℓ) d i ℓ &&
      !opDrop ((M.δ p s (tests fun k => val (d k) ℓ)).ops i) (decide (val (d i) ℓ = 0))).toNat = _
  unfold dA dB at ad
  change val (fun y => opA ((M.δ p s (tests fun k => val (d k) ℓ)).ops i) (fun k => d k y) i) ℓ +
    val (fun y => opB ((M.δ p s (tests fun k => val (d k) ℓ)).ops i) (decide (val (d i) ℓ = 0))
      (fun k => d k y)) ℓ + _ = _ at ad
  generalize M.kD p s (tests fun k => val (d k) ℓ) d i ℓ = κ at *
  generalize val (M.sD p s (tests fun k => val (d k) ℓ) d i) ℓ = S at *
  generalize (M.δ p s (tests fun k => val (d k) ℓ)).ops i = o at *
  have eta (j : ι) : val (fun y => d j y) ℓ = val (d j) ℓ := rfl
  cases o with
  | keep =>
    simp only [opA, opB, opC, opDrop, val_false, eta, Op.apply] at ad ⊢
    cases κ <;> simp at ad ⊢ <;> omega
  | zero =>
    simp only [opA, opB, opC, opDrop, val_false, Op.apply] at ad ⊢
    cases κ <;> simp at ad ⊢ <;> omega
  | inc =>
    simp only [opA, opB, opC, opDrop, val_false, eta, Op.apply] at ad ⊢
    cases κ <;> simp at ad ⊢ <;> omega
  | dec =>
    by_cases hz : val (d i) ℓ = 0
    · simp only [opA, opB, opC, opDrop, hz, decide_true, Bool.not_true, val_false,
        Op.apply] at ad ⊢
      cases κ <;> simp at ad ⊢ <;> omega
    · simp only [opA, opB, opC, opDrop, hz, decide_false, Bool.not_false, eta, Op.apply] at ad ⊢
      cases κ <;> simp at ad ⊢ <;> omega
  | copy j =>
    have hvj := val_lt (d j) ℓ
    simp only [opA, opB, opC, opDrop, val_false, eta, Op.apply] at ad ⊢
    cases κ <;> simp at ad ⊢ <;> omega
  | add j =>
    simp only [opA, opB, opC, opDrop, eta, Op.apply] at ad ⊢
    cases κ <;> simp at ad ⊢ <;> omega

theorem mixT_zero (d s : ι → ℕ → Bool) (ℓ : ℕ) : mixT d s ℓ 0 = encT d ℓ := by
  funext y
  simp [mixT, encT]

theorem mixT_full (d s : ι → ℕ → Bool) (ℓ : ℕ) : mixT d s ℓ ℓ = encT s ℓ := by
  funext y
  unfold mixT encT
  by_cases h : y < ℓ <;> simp [h]

/-- One step of the counter machine is simulated by the compiled machine. -/
theorem macro_step (p : P) (inp : ℕ) (d : ι → ℕ → Bool) (ℓ pk : ℕ) (hℓ : 1 ≤ ℓ) (hpk : 1 ≤ pk) :
    ∃ (d' : ι → ℕ → Bool) (ℓ' : ℕ),
      M.compile.Leads w ⟨.run (some (.scan, p, acc0, nc)), inp, 0, encT d ℓ, pk⟩
        ⟨nextSt (M.δ p (Tape.symbol w inp) (tests fun k => val (d k) ℓ)).next,
          advance inp (M.δ p (Tape.symbol w inp) (tests fun k => val (d k) ℓ)).input, 0,
          encT d' ℓ', max pk (ℓ' + 1)⟩ ∧
      (∀ i, val (d' i) ℓ' =
        ((M.δ p (Tape.symbol w inp) (tests fun k => val (d k) ℓ)).ops i).apply
          (fun k => val (d k) ℓ) i) ∧
      1 ≤ ℓ' ∧ (ℓ' = ℓ ∨ (ℓ' = ℓ + 1 ∧ ∃ i, 2 ^ ℓ ≤
        ((M.δ p (Tape.symbol w inp) (tests fun k => val (d k) ℓ)).ops i).apply
          (fun k => val (d k) ℓ) i)) := by
  have tdef : accAt d ℓ = tests fun k => val (d k) ℓ := rfl
  generalize hσ : Tape.symbol w inp = σ
  generalize ht : (tests fun k => val (d k) ℓ) = t at tdef
  have h1 := M.scan_sweep w p inp d ℓ ℓ 0 pk (by omega) (by omega)
  rw [accAt_zero, tdef] at h1
  have h2 : M.compile.Leads w ⟨.run (some (.scan, p, t, nc)), inp, ℓ, encT d ℓ, max pk (ℓ + 1)⟩
      ⟨.run (some (.back1, p, t, nc)), inp, ℓ - 1, encT d ℓ, max pk (ℓ + 1)⟩ := by
    have cell := encT_blank d (le_refl ℓ)
    refine TM.Leads.step_then ⟨.run (some (.back1, p, t, nc)), none, .stay, .left⟩
      (by rw [cell]; rfl) ?_
    change M.compile.Leads w ⟨_, _, ℓ - 1, Function.update (encT d ℓ) ℓ none,
      max (max pk (ℓ + 1)) (ℓ - 1 + 1)⟩ _
    rw [update_same cell, max_eq_left (by omega)]
    exact TM.Leads.refl _
  have h3 := M.back_sweep w .back1 (Or.inl rfl) p t inp (encT d ℓ) (ℓ - 1) (max pk (ℓ + 1))
    (encT_back d ℓ) (by omega)
  have h4 : M.compile.Leads w ⟨.run (some (.back1, p, t, nc)), inp, 0, encT d ℓ, max pk (ℓ + 1)⟩
      ⟨.run (some (.app, p, t, fun i => M.kD p (Tape.symbol w inp) t d i 0)), inp, 0,
        mixT d (M.sD p (Tape.symbol w inp) t d) ℓ 0, max pk (ℓ + 1)⟩ := by
    have cell : encT d ℓ 0 = some (true, fun i => d i 0) := by
      rw [encT_cell d (by omega)]
      simp
    refine TM.Leads.step_then
      ⟨.run (some (.app, p, t, fun i => opC ((M.δ p (Tape.symbol w inp) t).ops i))),
        some (true, fun i => d i 0), .stay, .stay⟩ (by rw [cell]; rfl) ?_
    change M.compile.Leads w ⟨.run (some (.app, p, t, fun i => M.kD p (Tape.symbol w inp) t d i 0)),
      inp, 0, Function.update (encT d ℓ) 0 (some (true, fun i => d i 0)),
      max (max pk (ℓ + 1)) 1⟩ _
    rw [update_same cell, max_eq_left (by omega), mixT_zero]
    exact TM.Leads.refl _
  have h5 := M.app_sweep w p t inp d ℓ ℓ 0 (max pk (ℓ + 1)) (by omega) (by omega)
  rw [max_eq_left (le_max_right pk (ℓ + 1)), mixT_full] at h5
  have pre := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  rw [hσ] at pre
  have sv := fun i => M.sum_value p σ d ℓ i
  rw [ht] at sv
  have cellℓ : encT (M.sD p σ t d) ℓ ℓ = none := encT_blank _ (le_refl ℓ)
  by_cases hE : ∃ i, M.extBits p σ t (fun k => M.kD p σ t d k ℓ) i = true
  · let d' : ι → ℕ → Bool := fun i y =>
      if y < ℓ then M.sD p σ t d i y else M.extBits p σ t (fun k => M.kD p σ t d k ℓ) i
    have tape : Function.update (encT (M.sD p σ t d) ℓ) ℓ
        (some (false, M.extBits p σ t (fun k => M.kD p σ t d k ℓ))) = encT d' (ℓ + 1) := by
      funext y
      by_cases e : y = ℓ
      · subst e
        have : y ≠ 0 := by omega
        simp [encT, d', this]
      · rw [Function.update_of_ne e]
        unfold encT
        by_cases h : y < ℓ
        · have : y < ℓ + 1 := by omega
          simp [h, this, d']
        · have : ¬y < ℓ + 1 := by omega
          simp [h, this]
    have cell' : encT d' (ℓ + 1) (ℓ + 1) = none := encT_blank _ (le_refl _)
    have h6 : M.compile.Leads w
        ⟨.run (some (.app, p, t, fun i => M.kD p σ t d i ℓ)), inp, ℓ, encT (M.sD p σ t d) ℓ,
          max pk (ℓ + 1)⟩
        ⟨.run (some (.back2, p, t, nc)), inp, ℓ + 1 - 1, encT d' (ℓ + 1), max pk (ℓ + 1 + 1)⟩ := by
      refine TM.Leads.step_then ⟨.run (some (.app, p, t, nc)),
        some (false, M.extBits p σ t (fun k => M.kD p σ t d k ℓ)), .stay, .right⟩
        (by rw [cellℓ, hσ]; simp [CM.compile, hE]) ?_
      change M.compile.Leads w ⟨.run (some (.app, p, t, nc)), inp, ℓ + 1, Function.update
        (encT (M.sD p σ t d) ℓ) ℓ (some (false, M.extBits p σ t (fun k => M.kD p σ t d k ℓ))),
        max (max pk (ℓ + 1)) (ℓ + 2)⟩ _
      rw [tape]
      refine TM.Leads.step_then ⟨.run (some (.back2, p, t, nc)), none, .stay, .left⟩
        (by rw [cell', hσ]; simp [CM.compile, extBits, nc]) ?_
      change M.compile.Leads w ⟨_, _, ℓ, Function.update (encT d' (ℓ + 1)) (ℓ + 1) none,
        max (max (max pk (ℓ + 1)) (ℓ + 2)) (ℓ + 1)⟩ _
      rw [update_same cell', show max (max (max pk (ℓ + 1)) (ℓ + 2)) (ℓ + 1) = max pk (ℓ + 1 + 1)
        by omega]
      exact TM.Leads.refl _
    have h7 := M.finish w p t inp d' (ℓ + 1) (max pk (ℓ + 1 + 1)) (by omega) (by omega)
    rw [hσ] at h7
    have value (i : ι) : val (d' i) (ℓ + 1) =
        val (M.sD p σ t d i) ℓ + 2 ^ ℓ * (M.extBits p σ t (fun k => M.kD p σ t d k ℓ) i).toNat := by
      have low : val (d' i) ℓ = val (M.sD p σ t d i) ℓ :=
        val_congr fun y hy => by simp [d', hy]
      have top : d' i ℓ = M.extBits p σ t (fun k => M.kD p σ t d k ℓ) i := by simp [d']
      rw [val, low, top]
    refine ⟨d', ℓ + 1, pre.trans (h6.trans h7), fun i => (value i).trans (sv i), by omega,
      Or.inr ⟨rfl, ?_⟩⟩
    obtain ⟨i, hi⟩ := hE
    refine ⟨i, ?_⟩
    rw [← sv i, hi]
    simp
  · have h6 : M.compile.Leads w
        ⟨.run (some (.app, p, t, fun i => M.kD p σ t d i ℓ)), inp, ℓ, encT (M.sD p σ t d) ℓ,
          max pk (ℓ + 1)⟩
        ⟨.run (some (.back2, p, t, nc)), inp, ℓ - 1, encT (M.sD p σ t d) ℓ, max pk (ℓ + 1)⟩ := by
      refine TM.Leads.step_then ⟨.run (some (.back2, p, t, nc)), none, .stay, .left⟩
        (by rw [cellℓ, hσ]; simp [CM.compile, hE]) ?_
      change M.compile.Leads w ⟨_, _, ℓ - 1, Function.update (encT (M.sD p σ t d) ℓ) ℓ none,
        max (max pk (ℓ + 1)) (ℓ - 1 + 1)⟩ _
      rw [update_same cellℓ, max_eq_left (by omega)]
      exact TM.Leads.refl _
    have h7 := M.finish w p t inp (M.sD p σ t d) ℓ (max pk (ℓ + 1)) hℓ (by omega)
    rw [hσ] at h7
    refine ⟨M.sD p σ t d, ℓ, pre.trans (h6.trans h7), fun i => ?_, hℓ, Or.inl rfl⟩
    have no : M.extBits p σ t (fun k => M.kD p σ t d k ℓ) i = false := by
      by_contra h
      exact hE ⟨i, by simpa using h⟩
    have := sv i
    rw [no] at this
    simpa using this

/-- Simulation invariant between a configuration of the counter machine and
one of the compiled machine. -/
def Sim (B : ℕ) (c : CConf P ι) (c' : TConf (St P ι) (WCell ι)) : Prop :=
  ∃ (d : ι → ℕ → Bool) (ℓ : ℕ), c'.ctl = nextSt c.ctl ∧ c'.input = c.input ∧ c'.work = 0 ∧
    c'.tape = encT d ℓ ∧ (∀ i, val (d i) ℓ = c.regs i) ∧ 1 ≤ ℓ ∧ ℓ ≤ max 1 B ∧
    c'.peak ≤ max 1 B + 1

theorem step_halted (c : CConf P ι) (h : ∀ p, c.ctl ≠ .run p) : M.step w c = c := by
  unfold step
  cases hc : c.ctl with
  | run q => exact absurd hc (h q)
  | accept => rfl
  | reject => rfl

theorem conf_stable {s : ℕ} (h : ∀ p, (M.conf w s).ctl ≠ .run p) (n : ℕ) :
    M.conf w (s + n) = M.conf w s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, conf_succ, ih, M.step_halted w _ h]

theorem simulate {B : ℕ} (bd : M.Bounded w B) (t : ℕ) :
    ∃ n, Sim B (M.conf w t) (M.compile.conf w n) := by
  induction t with
  | zero =>
    refine ⟨1, fun _ _ => false, 1, rfl, rfl, rfl, ?_, fun i => val_false 1, le_rfl,
      le_max_left _ _, ?_⟩
    · change Function.update (fun _ => (none : WCell ι)) 0 (some (true, nc)) = _
      funext y
      by_cases h : y = 0
      · subst h
        simp [encT]
        rfl
      · have : ¬y < 1 := by omega
        simp [encT, h, this]
    · change max 1 (0 + 1) ≤ _
      omega
  | succ t ih =>
    obtain ⟨n, d, ℓ, hctl, hin, hwork, htape, hval, hℓ, hB, hpk⟩ := ih
    cases hc : (M.conf w t).ctl with
    | run p =>
      have pk1 : 1 ≤ (M.compile.conf w n).peak := by
        have := M.compile.peak_mono w (Nat.zero_le n)
        exact this
      obtain ⟨d', ℓ', lead, hval', hℓ', grow⟩ :=
        M.macro_step w p (M.conf w t).input d ℓ (M.compile.conf w n).peak hℓ pk1
      have hfun : (fun k => val (d k) ℓ) = (M.conf w t).regs := funext hval
      rw [hfun] at lead hval' grow
      have start : M.compile.conf w n = ⟨.run (some (.scan, p, acc0, nc)), (M.conf w t).input, 0,
          encT d ℓ, (M.compile.conf w n).peak⟩ := by
        rw [← hin, ← hwork, ← htape]
        have : (M.compile.conf w n).ctl = .run (some (.scan, p, acc0, nc)) := by
          rw [hctl, hc]
          rfl
        rw [← this]
      rw [← start] at lead
      obtain ⟨n', hn'⟩ := M.compile.conf_leads w lead
      have next : M.conf w (t + 1) =
          ⟨(M.δ p (Tape.symbol w (M.conf w t).input) (tests (M.conf w t).regs)).next,
            advance (M.conf w t).input
              (M.δ p (Tape.symbol w (M.conf w t).input) (tests (M.conf w t).regs)).input,
            fun i => ((M.δ p (Tape.symbol w (M.conf w t).input) (tests (M.conf w t).regs)).ops
              i).apply (M.conf w t).regs i,
            (M.conf w (t + 1)).out⟩ := by
        rw [conf_succ]
        simp only [step, hc]
      have ℓB : ℓ' ≤ max 1 B := by
        rcases grow with rfl | ⟨rfl, i, hi⟩
        · exact hB
        · have b := bd (t + 1) i
          rw [next] at b
          have : 2 ^ ℓ < 2 ^ B := lt_of_le_of_lt hi b
          have : ℓ < B := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
          omega
      refine ⟨n', d', ℓ', ?_, ?_, ?_, ?_, ?_, hℓ', ℓB, ?_⟩
      · rw [hn', next]
      · rw [hn', next]
      · rw [hn']
      · rw [hn']
      · intro i
        rw [hval' i, next]
      · rw [hn']
        change max _ (ℓ' + 1) ≤ _
        omega
    | accept =>
      have : M.conf w (t + 1) = M.conf w t := by
        rw [conf_succ]
        exact M.step_halted w _ (by rw [hc]; simp)
      rw [this]
      exact ⟨n, d, ℓ, hctl, hin, hwork, htape, hval, hℓ, hB, hpk⟩
    | reject =>
      have : M.conf w (t + 1) = M.conf w t := by
        rw [conf_succ]
        exact M.step_halted w _ (by rw [hc]; simp)
      rw [this]
      exact ⟨n, d, ℓ, hctl, hin, hwork, htape, hval, hℓ, hB, hpk⟩

/-- A halting bounded run is simulated: same answer, and the work tape of
the compiled machine never has more than `max 1 B + 1` cells. -/
theorem compile_spec {B : ℕ} (bd : M.Bounded w B) {t : ℕ}
    (halt : ∀ p, (M.conf w t).ctl ≠ .run p) :
    ∃ n, (∀ q, (M.compile.conf w n).ctl ≠ .run q) ∧
      ((M.compile.conf w n).ctl = .accept ↔ (M.conf w t).ctl = .accept) ∧
      ∀ m, (M.compile.conf w m).peak ≤ max 1 B + 1 := by
  obtain ⟨n, d, ℓ, hctl, -, -, -, -, -, -, hpk⟩ := M.simulate w bd t
  have hq : ∀ q, (M.compile.conf w n).ctl ≠ .run q := by
    intro q
    rw [hctl]
    cases hc : (M.conf w t).ctl with
    | run p => exact absurd hc (halt p)
    | accept => simp [nextSt]
    | reject => simp [nextSt]
  refine ⟨n, hq, ?_, fun m => ?_⟩
  · rw [hctl]
    cases hc : (M.conf w t).ctl <;> simp [nextSt]
  · rcases Nat.le_total m n with h | h
    · exact (M.compile.peak_mono w h).trans hpk
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [M.compile.conf_stable w hq]
      exact hpk

end CM
end QuantumSpaceGap
