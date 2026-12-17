import TCBound

/-! The probability below is defined with a fresh, uniform draw at each
transition. We prove equivalence to independent per-cell stacks by exchanging
the current draw with the next unused entry of a finite table. -/
noncomputable section
namespace TapeCrossings
open Finset Filter
open scoped Classical

def average {α : Type} [Fintype α] (g : α → ℝ) := (∑ x, g x) / Fintype.card α

private theorem avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have h : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [average, sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ h.ne']

private theorem avg_comm {α β : Type} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    average (fun x => average (g x)) = average (fun y => average (fun x => g x y)) := by
  unfold average
  simp only [← sum_div]
  rw [sum_comm,div_right_comm]

namespace Machine
variable (M : Machine)

abbrev Draw := Fin M.bits → Bool
abbrev Result := Option (List (Action M.Q))

/-- The operational law of a finite-control randomized one-head machine:
only the state and scanned symbol are available at each fresh draw. -/
def expectation : ℕ → M.Config → (M.Result → ℝ) → ℝ
  | 0,c,F => F (if M.halt c.q then some [] else none)
  | t+1,c,F => if M.halt c.q then F (some []) else average fun b : M.Draw =>
      let s := M.advance (fun _ _ => b) c
      expectation t s.1 (fun y => F (y.map (s.2 :: ·)))

variable {M : Machine} {n T t : ℕ} {c : M.Config}

private def put (i : Fin (2*T+1)) (j : Fin T) (ω : M.Bank T) (b : M.Draw) : M.Bank T :=
  fun x y => if x = i ∧ y = j then b else ω x y

private theorem avg_draw (i : Fin (2*T+1)) (j : Fin T) (G : M.Draw → M.Bank T → ℝ)
    (h : ∀ b ω, G b (put i j ω b) = G b ω) :
    average (fun ω : M.Bank T => G (ω i j) ω) = average (fun b => average (G b)) := by
  let swap (p : M.Bank T × M.Draw) : M.Bank T × M.Draw := (put i j p.1 p.2, p.1 i j)
  have inv : Function.Involutive swap := by
    rintro ⟨ω,b⟩
    apply Prod.ext
    · funext x y
      by_cases e : x = i ∧ y = j
      · simp [swap,put,e.1,e.2]
      · simp [swap,put,e]
    · simp [swap,put]
  let e : Equiv.Perm (M.Bank T × M.Draw) := ⟨swap,swap,inv,inv⟩
  have he : (∑ p : M.Bank T × M.Draw, G (p.1 i j) p.1) = ∑ p : M.Bank T × M.Draw, G p.2 p.1 := by
    symm
    apply Fintype.sum_equiv e
    rintro ⟨ω,b⟩
    change G b ω = G (put i j ω b i j) (put i j ω b)
    rw [show put i j ω b i j = b by simp [put],h]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  rw [← avg_comm (fun ω b => G b ω)]
  calc
    _ = average (fun ω : M.Bank T => average (fun _ : M.Draw => G (ω i j) ω)) := by simp [avg_const]
    _ = _ := by unfold average; simp only [← sum_div,he]

/-- If two tables differ only below the current cursors they give the same run. -/
private theorem unread (t : ℕ) (c : M.Config) {ω ω' : M.Coins}
    (h : ∀ x j, (c.tape x).2 ≤ j → ω x j = ω' x j) : M.run ω t c = M.run ω' t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have he : M.advance ω c = M.advance ω' c := by
      simp only [advance,h c.pos _ le_rfl]
    rw [run,run]
    simp only [he]
    have hh : M.run ω t (M.advance ω' c).1 = M.run ω' t (M.advance ω' c).1 := by
      apply ih
      intro x j hj
      apply h
      by_cases hx : x = c.pos
      · subst x; simp [advance] at hj; omega
      · simpa [advance,hx] using hj
    rw [hh]

/-- In t remaining steps the head is within T−t of its origin, and each
cursor is at most T−t. In particular the out-of-range cases in `coins` are
never used, even at the last transition. -/
private def Reach (n T t : ℕ) (c : M.Config) :=
  (n:ℤ)-1-T+t ≤ c.pos ∧ c.pos+t ≤ (n:ℤ)-1+T ∧ ∀ x, (c.tape x).2 + t ≤ T

private theorem reach_next (ω : M.Coins) (h : Reach n T (t+1) c) :
    Reach n T t (M.advance ω c).1 := by
  obtain ⟨hl,hr,hc⟩ := h
  have hm := M.unitMove c.q (c.tape c.pos).1 (ω c.pos (c.tape c.pos).2)
  refine ⟨?_,?_,?_⟩
  · simp only [advance]; omega
  · simp only [advance]; omega
  · intro x
    have := hc x
    by_cases hx : x = c.pos
    · subst x; simp [advance]; omega
    · simp [advance,hx]; omega

private theorem fresh (h : Reach n T t c) (F : M.Result → ℝ) :
    average (fun ω : M.Bank T => F (M.run (M.coins n T ω) t c)) = M.expectation t c F := by
  induction t generalizing c F with
  | zero => simp [run,expectation,avg_const]
  | succ t ih =>
    rw [expectation]
    by_cases hhalt : M.halt c.q = true
    · simp [run,hhalt,avg_const]
    rw [ite_eq_right hhalt]
    obtain ⟨hl,hr,hc⟩ := h
    let x := c.pos - ((n:ℤ)-1) + T
    have hx : x.toNat < 2*T+1 := by unfold x; omega
    have hy : (c.tape c.pos).2 < T := by have := hc c.pos; omega
    let i : Fin (2*T+1) := ⟨x.toNat,hx⟩
    let j : Fin T := ⟨(c.tape c.pos).2,hy⟩
    let s (b : M.Draw) := M.advance (fun _ _ => b) c
    let G (b : M.Draw) (ω : M.Bank T) :=
      F ((M.run (M.coins n T ω) t (s b).1).map ((s b).2 :: ·))
    have step_eq (ω : M.Bank T) : M.advance (M.coins n T ω) c = s (ω i j) := by
      have e : M.coins n T ω c.pos (c.tape c.pos).2 = ω i j := by
        unfold coins; dsimp only; rw [dite_eq_left hx,dite_eq_left hy]
      simp only [s,advance,e]
    have independent (b : M.Draw) (ω : M.Bank T) : G b (put i j ω b) = G b ω := by
      have e : M.run (M.coins n T (put i j ω b)) t (s b).1 = M.run (M.coins n T ω) t (s b).1 := by
        apply unread
        intro y l hyl
        unfold coins
        dsimp only
        split
        · split
          · unfold put
            rw [ite_eq_right]
            rintro ⟨h₁,h₂⟩
            have e₁ := congrArg Fin.val h₁
            have e₂ := congrArg Fin.val h₂
            simp only [i,j,x] at e₁ e₂
            have hypos : y = c.pos := by omega
            subst y
            simp [s,advance] at hyl; omega
          · rfl
        · rfl
      unfold G; rw [e]
    calc
      _ = average (fun ω : M.Bank T => G (ω i j) ω) := by
        congr 1; funext ω; rw [run,ite_eq_right hhalt]; simp only [step_eq]; rfl
      _ = average (fun b => average (G b)) := avg_draw i j G independent
      _ = _ := by
        congr 1; funext b
        exact ih (reach_next (fun _ _ => b) ⟨hl,hr,hc⟩) (fun y => F (y.map ((s b).2 :: ·)))

theorem fresh_coins (n N t : ℕ) (F : M.Result → ℝ) :
    M.expectation t (M.start n N) F =
      average (fun ω : M.Bank t => F (M.run (M.coins n t ω) t (M.start n N))) := by
  symm
  apply fresh
  simp [Reach,start,input]

/-- The indicator is zero on timeout, including nontermination, and on any
malformed stream. Each distinct product has mass one over the promise size. -/
def fastProbability (M : Machine) (n t : ℕ) (f : Format (width n)) (δ : ℝ) : ℝ :=
  (∑ N ∈ promise n, M.expectation t (M.start n N) (fun y =>
    if ∃ A, y = some A ∧ Accurate n N f δ (A.flatMap Action.out) then 1 else 0)) / (promise n).card

theorem probability_eq (M : Machine) (n t : ℕ) (f : Format (width n)) (δ : ℝ) :
    M.fastProbability n t f δ =
      average (fun ω : M.Bank t => ((M.winners n t (M.coins n t ω) f δ).card:ℝ)) / (promise n).card := by
  unfold fastProbability
  simp_rw [fresh_coins]
  unfold average winners
  rw [← sum_div,sum_comm]
  simp_rw [sum_boole]

end Machine

/-- Theorem 1: randomized, one head, one unbounded tape, either factor, with
the prescribed-order and arbitrary framed-record conventions simultaneously. -/
theorem randomized_one_tape (M : Machine) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop, 0 < (promise n).card ∧
      ∀ f : Format (width n), M.fastProbability n ⌊c*n^2⌋₊ f δ ≤ (2:ℝ)^(-γ*n) := by
  obtain ⟨c,γ,hc,hγ,hs⟩ := M.deterministic_rate hδ hδ'
  refine ⟨c,γ,hc,hγ,?_⟩
  filter_upwards [hs] with n hn
  refine ⟨hn.1,fun f => ?_⟩
  rw [Machine.probability_eq,div_le_iff₀ (by exact_mod_cast hn.1)]
  let t := ⌊c*n^2⌋₊
  calc
    _ ≤ average (fun _ : M.Bank t => (2:ℝ)^(-γ*n) * (promise n).card) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun ω _ => hn.2 t (Nat.floor_le (by positivity)) (M.coins n t ω) f
    _ = _ := avg_const _

#print axioms Machine.fresh_coins
#print axioms randomized_one_tape
end TapeCrossings
