module
public import TypedTM
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log

/-! Configuration-counting time bounds for deterministic machines: a halting
machine using at most `B` work cells halts within `|Q| * (|w| + 2) * B * |A|^B`
steps, so logarithmic space implies polynomial expected running time. -/

@[expose] public section
namespace QuantumSpaceGap
open WorkMachine CappedInstrument
noncomputable section

namespace TM
variable {α Q A : Type} (T : TM α Q A) (w : List α)

theorem input_le (t : ℕ) : (T.conf w t).input ≤ w.length + 1 := by
  induction t with
  | zero => simp [conf, init]
  | succ t ih =>
    rw [conf_succ]
    unfold step
    cases hc : (T.conf w t).ctl with
    | run q =>
      dsimp only
      cases hm : (T.δ q (Tape.symbol w (T.conf w t).input)
          ((T.conf w t).tape (T.conf w t).work)).input with
      | left =>
        simp only [advance]
        omega
      | stay =>
        simp only [advance]
        exact ih
      | right =>
        simp only [advance]
        by_cases h : (T.conf w t).input = w.length + 1
        · exfalso
          have hsym : Tape.symbol w (T.conf w t).input = some none := by
            rw [h]
            simp [Tape.symbol]
          rw [hsym] at hm
          exact T.rightMarker q _ hm
        · omega
    | accept => exact ih
    | reject => exact ih

theorem work_lt_peak (t : ℕ) : (T.conf w t).work < (T.conf w t).peak := by
  induction t with
  | zero => simp [conf, init]
  | succ t ih =>
    rw [conf_succ]
    unfold step
    cases hc : (T.conf w t).ctl with
    | run q =>
      dsimp only
      exact Nat.lt_of_succ_le (le_max_right _ _)
    | accept => exact ih
    | reject => exact ih

theorem tape_blank_of_peak_le (t : ℕ) {i : ℕ} (hi : (T.conf w t).peak ≤ i) :
    (T.conf w t).tape i = T.blank := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [conf_succ] at hi ⊢
    unfold step at hi ⊢
    cases hc : (T.conf w t).ctl with
    | run q =>
      simp only [hc] at hi ⊢
      have hle : (T.conf w t).peak ≤ i := (le_max_left _ _).trans hi
      have hne : i ≠ (T.conf w t).work := by
        have := T.work_lt_peak w t
        omega
      rw [Function.update_of_ne hne]
      exact ih hle
    | accept =>
      simp only [hc] at hi ⊢
      exact ih hi
    | reject =>
      simp only [hc] at hi ⊢
      exact ih hi

private def SameState (c₁ c₂ : TConf Q A) : Prop :=
  c₁.ctl = c₂.ctl ∧ c₁.input = c₂.input ∧ c₁.work = c₂.work ∧ c₁.tape = c₂.tape

private theorem sameState_step {c₁ c₂ : TConf Q A} (h : SameState c₁ c₂) :
    SameState (T.step w c₁) (T.step w c₂) := by
  obtain ⟨hctl, hin, hwk, htp⟩ := h
  unfold step
  cases hc : c₁.ctl with
  | run q =>
    have hc2 : c₂.ctl = .run q := hctl.symm.trans hc
    simp only [hc2, hin, hwk, htp]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | accept =>
    have hc2 : c₂.ctl = .accept := hctl.symm.trans hc
    simp only [hc2]
    exact ⟨hctl, hin, hwk, htp⟩
  | reject =>
    have hc2 : c₂.ctl = .reject := hctl.symm.trans hc
    simp only [hc2]
    exact ⟨hctl, hin, hwk, htp⟩

private theorem sameState_iterate {c₁ c₂ : TConf Q A} (h : SameState c₁ c₂) (k : ℕ) :
    SameState ((T.step w)^[k] c₁) ((T.step w)^[k] c₂) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact T.sameState_step w ih

private theorem conf_halted_mono {s t : ℕ} (le : s ≤ t)
    (halt : ∀ q, (T.conf w s).ctl ≠ .run q) : ∀ q, (T.conf w t).ctl ≠ .run q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  have hst : (T.step w)^[k] (T.conf w s) = T.conf w s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold step
      cases hc : (T.conf w s).ctl with
      | run q => exact absurd hc (halt q)
      | accept => rfl
      | reject => rfl
  have : T.conf w (s + k) = T.conf w s := by
    unfold conf
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hst
  rw [this]
  exact halt

/-- **Pigeonhole halting time bound.** If a deterministic machine halts on `w`
and never exceeds `B` work cells, it halts within
`|Q| * (|w| + 2) * B * |A|^B` steps. -/
theorem halts_within_card [Fintype Q] [Fintype A] {B : ℕ}
    (halts : ∃ t, ∀ q, (T.conf w t).ctl ≠ .run q)
    (bound : ∀ t, (T.conf w t).peak ≤ B) :
    ∀ q, (T.conf w (Fintype.card Q * (w.length + 2) * B * Fintype.card A ^ B)).ctl ≠ .run q := by
  set M := Fintype.card Q * (w.length + 2) * B * Fintype.card A ^ B
  intro qM hM
  have alive : ∀ t ≤ M, ∃ q, (T.conf w t).ctl = .run q := by
    intro t ht
    cases hc : (T.conf w t).ctl with
    | run q => exact ⟨q, rfl⟩
    | accept =>
      exact absurd hM (T.conf_halted_mono w ht (by rw [hc]; simp) qM)
    | reject =>
      exact absurd hM (T.conf_halted_mono w ht (by rw [hc]; simp) qM)
  let S := Q × Fin (w.length + 2) × Fin B × (Fin B → A)
  have hcard : Fintype.card S = M := by
    simp [S, M, Fintype.card_prod, mul_assoc]
  let f : Fin (M + 1) → S := fun t =>
    (Classical.choose (alive t.val (Nat.le_of_lt_succ t.isLt)),
      ⟨(T.conf w t.val).input, Nat.lt_succ_of_le (T.input_le w t.val)⟩,
      ⟨(T.conf w t.val).work, lt_of_lt_of_le (T.work_lt_peak w t.val) (bound t.val)⟩,
      fun i => (T.conf w t.val).tape i.val)
  have hlt : Fintype.card S < Fintype.card (Fin (M + 1)) := by
    rw [hcard, Fintype.card_fin]
    exact Nat.lt_succ_self M
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hneq : u.val ≠ v.val := fun h => huv (Fin.ext h)
  wlog hlt_uv : u.val < v.val generalizing u v
  · exact this v u huv.symm heq.symm hneq.symm (by omega)
  have hsame : SameState (T.conf w u.val) (T.conf w v.val) := by
    have hq : Classical.choose (alive u.val (Nat.le_of_lt_succ u.isLt)) =
        Classical.choose (alive v.val (Nat.le_of_lt_succ v.isLt)) :=
      congrArg Prod.fst heq
    have hin : (T.conf w u.val).input = (T.conf w v.val).input :=
      congrArg (fun x : S => x.2.1.val) heq
    have hwk : (T.conf w u.val).work = (T.conf w v.val).work :=
      congrArg (fun x : S => x.2.2.1.val) heq
    have htp_fin : (fun i : Fin B => (T.conf w u.val).tape i.val) =
        (fun i : Fin B => (T.conf w v.val).tape i.val) :=
      congrArg (fun x : S => x.2.2.2) heq
    refine ⟨?_, hin, hwk, ?_⟩
    · rw [Classical.choose_spec (alive u.val (Nat.le_of_lt_succ u.isLt)),
          Classical.choose_spec (alive v.val (Nat.le_of_lt_succ v.isLt)), hq]
    · funext i
      by_cases hi : i < B
      · exact congrFun htp_fin ⟨i, hi⟩
      · have hge : B ≤ i := Nat.le_of_not_lt hi
        rw [T.tape_blank_of_peak_le w u.val ((bound u.val).trans hge),
            T.tape_blank_of_peak_le w v.val ((bound v.val).trans hge)]
  set d := v.val - u.val
  have hd : 0 < d := by omega
  have hper : ∀ k, SameState (T.conf w (u.val + k)) (T.conf w (u.val + d + k)) := by
    intro k
    have hv : u.val + d = v.val := by omega
    rw [hv]
    have h := T.sameState_iterate w hsame k
    unfold conf at h ⊢
    rw [Nat.add_comm u.val k, Nat.add_comm v.val k,
      Function.iterate_add_apply, Function.iterate_add_apply]
    exact h
  have hper_mul : ∀ m r, SameState (T.conf w (u.val + r)) (T.conf w (u.val + m * d + r)) := by
    intro m r
    induction m with
    | zero => simp [SameState]
    | succ m ih =>
      have h1 := hper (m * d + r)
      have h2 : u.val + d + (m * d + r) = u.val + (m + 1) * d + r := by ring
      rw [h2] at h1
      have h3 : u.val + (m * d + r) = u.val + m * d + r := by omega
      rw [h3] at h1
      exact ⟨ih.1.trans h1.1, ih.2.1.trans h1.2.1, ih.2.2.1.trans h1.2.2.1, ih.2.2.2.trans h1.2.2.2⟩
  obtain ⟨t, ht⟩ := halts
  by_cases htu : t ≤ u.val
  · obtain ⟨q, hq⟩ := alive t (htu.trans (Nat.le_of_lt_succ u.isLt))
    exact ht q hq
  · have hge : u.val ≤ t := by omega
    set k := t - u.val
    have htk : t = u.val + (k / d) * d + (k % d) := by
      have := Nat.div_add_mod k d
      rw [Nat.mul_comm] at this
      omega
    have hr : u.val + k % d ≤ M := by
      have hmod : k % d < d := Nat.mod_lt k hd
      have hv : v.val ≤ M := Nat.le_of_lt_succ v.isLt
      omega
    obtain ⟨q, hq⟩ := alive (u.val + k % d) hr
    have heq_ctl := (hper_mul (k / d) (k % d)).1
    rw [← htk] at heq_ctl
    exact ht q (heq_ctl.symm.trans hq)

/-- **Logarithmic space implies polynomial expected time.** If a deterministic
machine halts on every input and uses `O(log |w|)` work cells, then its
quantum-embedded `WorkMachine` has polynomial expected running time. -/
theorem machine_poly_time_of_log_space [Fintype α] [Fintype Q] [Fintype A]
    (A₀ B₀ : ℕ)
    (halts : ∀ w : List α, ∃ t, ∀ q, (T.conf w t).ctl ≠ .run q)
    (space : ∀ (w : List α) (t : ℕ), (T.conf w t).peak ≤ A₀ * (Nat.log 2 w.length + 1) + B₀) :
    ∃ k : ℕ, ∀ w : List α, T.machine.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k) := by
  set a := Fintype.card A
  set c := Nat.log 2 a + 1
  have ha : a ≤ 2 ^ c := le_of_lt (Nat.lt_pow_succ_log_self (by decide) a)
  set C₀ := Fintype.card Q * 3 * (2 * (A₀ + B₀ + 1)) * 2 ^ (c * (A₀ + B₀))
  set d := c * A₀ + 2
  set d₀ := Nat.log 2 C₀ + 1
  have hC₀ : C₀ ≤ 2 ^ d₀ := le_of_lt (Nat.lt_pow_succ_log_self (by decide) C₀)
  set M0 := Fintype.card Q * 2 * (A₀ + B₀) * a ^ (A₀ + B₀)
  set M1 := Fintype.card Q * 3 * (A₀ + B₀) * a ^ (A₀ + B₀)
  refine ⟨max (d + d₀) (max M0 M1), fun w => ?_⟩
  set k := max (d + d₀) (max M0 M1)
  set n := w.length
  set B := A₀ * (Nat.log 2 n + 1) + B₀
  have hhalt := T.halts_within_card w (halts w) (space w)
  have htime : T.machine.expectedTime w ≤
      ((Fintype.card Q * (n + 2) * B * a ^ B : ℕ) : ENNReal) :=
    T.machine_time_le w hhalt
  have hnat : Fintype.card Q * (n + 2) * B * a ^ B ≤ n ^ k + k := by
    by_cases hn0 : n = 0
    · have hB : B = A₀ + B₀ := by simp [B, hn0]
      have hle : Fintype.card Q * (n + 2) * B * a ^ B ≤ M0 := by
        rw [hn0, hB]
      have : M0 ≤ k := (le_max_left M0 M1).trans (le_max_right _ _)
      omega
    · by_cases hn1 : n = 1
      · have hB : B = A₀ + B₀ := by simp [B, hn1]
        have hle : Fintype.card Q * (n + 2) * B * a ^ B ≤ M1 := by
          rw [hn1, hB]
        have : M1 ≤ k := (le_max_right M0 M1).trans (le_max_right _ _)
        omega
      · have hn2 : 2 ≤ n := by omega
        have hpow_log : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
        have haB : a ^ B ≤ 2 ^ (c * (A₀ + B₀)) * n ^ (c * A₀) := by
          calc a ^ B ≤ (2 ^ c) ^ B := Nat.pow_le_pow_left ha B
            _ = 2 ^ (c * B) := by rw [← pow_mul]
            _ = 2 ^ (c * (A₀ + B₀) + Nat.log 2 n * (c * A₀)) := by
                congr 1; simp only [B]; ring
            _ = 2 ^ (c * (A₀ + B₀)) * (2 ^ Nat.log 2 n) ^ (c * A₀) := by
                rw [pow_add, pow_mul 2 (Nat.log 2 n)]
            _ ≤ 2 ^ (c * (A₀ + B₀)) * n ^ (c * A₀) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_log _)
        have hn2_le : n + 2 ≤ 3 * n := by omega
        have hlog_le : Nat.log 2 n + 1 ≤ 2 * n := by
          have : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
          omega
        have hB_le : B ≤ 2 * (A₀ + B₀ + 1) * n := by
          have : A₀ * (Nat.log 2 n + 1) ≤ A₀ * (2 * n) := Nat.mul_le_mul_left A₀ hlog_le
          have : B₀ ≤ B₀ * (2 * n) := Nat.le_mul_of_pos_right B₀ (by omega)
          calc B = A₀ * (Nat.log 2 n + 1) + B₀ := rfl
            _ ≤ A₀ * (2 * n) + B₀ * (2 * n) := Nat.add_le_add ‹_› ‹_›
            _ ≤ 2 * (A₀ + B₀ + 1) * n := by nlinarith
        have hstep1 : Fintype.card Q * (n + 2) * B * a ^ B ≤ C₀ * n ^ d := by
          calc Fintype.card Q * (n + 2) * B * a ^ B
              ≤ Fintype.card Q * (3 * n) * (2 * (A₀ + B₀ + 1) * n) *
                  (2 ^ (c * (A₀ + B₀)) * n ^ (c * A₀)) := by
                gcongr
            _ = C₀ * n ^ d := by
                simp only [C₀, d]
                ring
        have hC₀_n : C₀ ≤ n ^ d₀ := hC₀.trans (Nat.pow_le_pow_left hn2 d₀)
        have hstep2 : C₀ * n ^ d ≤ n ^ (d + d₀) := by
          calc C₀ * n ^ d ≤ n ^ d₀ * n ^ d := Nat.mul_le_mul_right _ hC₀_n
            _ = n ^ (d + d₀) := by rw [← pow_add, Nat.add_comm]
        have hstep3 : n ^ (d + d₀) ≤ n ^ k :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        exact (hstep1.trans (hstep2.trans hstep3)).trans (Nat.le_add_right _ _)
  calc T.machine.expectedTime w
      ≤ ((Fintype.card Q * (n + 2) * B * a ^ B : ℕ) : ENNReal) := htime
    _ ≤ ((n ^ k + k : ℕ) : ENNReal) := Nat.cast_le.mpr hnat
    _ = ENNReal.ofReal ((n : ℝ) ^ k + k) := by
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast
        rfl

end TM
end
end QuantumSpaceGap
