module
public import Walk
@[expose] public section

/-! One fixed mixture, one filter and one public success sequence. The
interface lists implementation obligations, not a lower bound on attack success.
`seed n x` means x encodes a valid instance-witness pair of size n+n. -/
namespace Public

def cap (c n : ℕ) : ℚ := 1 / (4 * (n : ℚ)^c)

def tapes (c n : ℕ) : ℕ := 20 * n^(c+1)

def orbit (q : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => q (orbit q m i)

/-- A mixture contains an experiment with weight ≥ 1/32. The actual public
competitor may also try additional strategies on the same input. -/
def Includes (mix part : Law Score) : Prop := ∀ f : Score → ℚ, (∀ z, 0 ≤ f z) →
  (∀ x y, x.s = y.s → x.h ≤ y.h → f x ≤ f y) → part.avg f ≤ 32 * mix.avg f

theorem Includes.bound {mix part : Law Score} (h : Includes mix part) (d : ℚ) :
    risk d part ≤ 32 * risk d mix := by
  apply h _ (exposed_nn d)
  intro x y hs hh; unfold exposed; rw [hs]; split <;> first | exact hh | exact le_rfl

/-- One seed's trial, conditional on the fresh public top circuit. Its first
moment at the next level keeps the exact correlation between h and s. -/
structure Route (T : ℕ → Stage) (q : ℕ → ℕ) (mix : ℕ → Law Score) (m : ℕ) (s : ℚ) where
  lane : ℕ → Law Score
  initial : (lane 0).avg Score.h = (1 - s)^(T m).k
  marginal : ∀ i, (lane i).avg Score.s = value ((T (orbit q m i)).reply [])
  next : ∀ i, (lane (i+1)).avg Score.h = (lane i).avg
    (fun z => z.h * (1 - z.s)^(T (orbit q m (i+1))).k)
  listed : ∃ I, ∀ i, I ≤ i → Includes (mix (orbit q m (i+1))) (lane i)

/-- Basic data and finite estimates for one choice of clocks and mixture. -/
structure Menu where
  c : ℕ
  q : ℕ → ℕ
  T : ℕ → Stage
  seed : ℕ → List Bool → Prop
  rate : ℕ → List Bool → ℚ
  mix : ℕ → Law Score
  η : ℕ → ℚ
  screen : ∀ n, Screen (cap c n) (η n)
  r : ℕ → ℕ
  tol : ℕ → ℚ
  start : ℕ
  grows : ∀ n, start ≤ n → 2*n ≤ q n
  parameters : ∀ n, start ≤ n → (T n).d = cap c n ∧ (T n).e = cap c (q n) ∧
    (T n).k = tapes c n
  filtration : ∀ n, start ≤ n → 0 ≤ η n ∧ 1 ≤ ((r n : ℚ)+1)*η n ∧
    4*η n ≤ cap c n * tol n
  budgets : ∀ n, start ≤ n → tol (q n) ≤ tol n ∧ 32*tol n < 1/4 ∧
    (T n).width * (T n).k * (32*tol n) ≤ (T n).γ/16 ∧
    (T (q n)).k * (T n).γ ≤ 1/(2*(n : ℚ))
  probes : ∀ n, start ≤ n → ∀ a,
    Includes (mix n) ((T n).pool ((T n).src a)) ∧
    Includes (mix (q n)) ((T n).pool ((T n).dst a))
  leaves : ∀ n, start ≤ n → Includes (mix n) (T n).output
  chains : ∀ n, start ≤ n → ∀ x, seed n x → rate n x ≤ 1 ∧
    Nonempty (Route T q mix n (rate n x))

namespace Menu
variable (P : Menu)

def joint (n : ℕ) := (P.screen n).boosted (P.mix n) (P.r n)

def quietAfter (N : ℕ) := ∀ n, N ≤ n → risk (cap P.c n) (P.mix n) < P.tol n

theorem cap_pos (c n : ℕ) (h : 0 < n) : 0 < cap c n := by unfold cap; positivity

theorem filtered {n : ℕ} (hs : P.start ≤ n) (hn : 1 ≤ n)
    (loud : P.tol n ≤ risk (cap P.c n) (P.mix n)) :
    1 - 1/(n : ℚ)^P.c ≤ P.joint n := by
  obtain ⟨e0,many,h⟩ := P.filtration n hs
  have h0 := cap_pos P.c n hn
  have h1 : cap P.c n ≤ 1/4 := by
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_pow₀ hn' (n := P.c)])
  have amp := (P.screen n).amplify (P.mix n) h0 h1 e0 many
    (h.trans (mul_le_mul_of_nonneg_left loud h0.le))
  have price : 4 * cap P.c n = 1/(n : ℚ)^P.c := by
    unfold cap; rw [div_mul_eq_div_div]; ring
  rw [price] at amp
  exact amp

theorem quiet_root {N : ℕ} (Q : P.quietAfter N) {n : ℕ} (hs : P.start ≤ n) (hn : N ≤ n) :
    value ((P.T n).reply []) < (P.T n).γ := by
  obtain ⟨d,e,_⟩ := P.parameters n hs
  obtain ⟨dec,small,budget,_⟩ := P.budgets n hs
  have hq := P.grows n hs
  have a := Q n hn
  have b := (Q (P.q n) (by omega)).le.trans dec
  have pos := mul_nonneg (P.T n).width0.le (Nat.cast_nonneg (α := ℚ) (P.T n).k)
  apply Stage.root
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · rw [d]
    apply le_trans _ budget
    apply mul_le_mul_of_nonneg_left _ pos
    linarith only [((P.probes n hs z).1.bound (cap P.c n)),a]
  · rw [e]
    apply le_trans _ budget
    apply mul_le_mul_of_nonneg_left _ pos
    linarith only [((P.probes n hs z).2.bound (cap P.c (P.q n))),b]
  · rw [d]
    linarith only [(P.leaves n hs).bound (cap P.c n),a,small]

/-- The next attempt can lose at most k times the previous mean s, even if
its conditional success and F's conditional success are strongly correlated. -/
theorem degrade {m : ℕ} {s : ℚ} (R : Route P.T P.q P.mix m s) (i : ℕ) :
    (R.lane i).avg Score.h ≤ (R.lane (i+1)).avg Score.h +
      (P.T (orbit P.q m (i+1))).k * (R.lane i).avg Score.s := by
  rw [R.next, ← Law.scale, ← Law.add]
  apply Law.mono
  intro z
  let k := (P.T (orbit P.q m (i+1))).k
  have a := mul_le_mul_of_nonneg_left (survive z.s1 k) z.h0
  have b := mul_le_mul_of_nonneg_left z.h1 (mul_nonneg (Nat.cast_nonneg (α := ℚ) k) z.s0)
  linarith only [a,b]

theorem orbit_grows {m : ℕ} (hs : P.start ≤ m) (hm : 8 ≤ m) (i : ℕ) :
    m + i ≤ orbit P.q m i := by
  induction i with
  | zero => simp [orbit]
  | succ i ih =>
    rw [orbit]; have h := P.grows (orbit P.q m i) (by omega); omega

theorem halve {n : ℕ} (hs : P.start ≤ n) (hn : 8 ≤ n) :
    1/(P.q n : ℚ) + 1/(2*(n : ℚ)) ≤ 1/(n : ℚ) := by
  have pos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : 2*(n : ℚ) ≤ P.q n := by exact_mod_cast P.grows n hs
  have b := one_div_le_one_div_of_le (by positivity) h
  apply le_trans (add_le_add_left b _)
  rw [div_mul_eq_div_div]; exact le_of_eq (by ring)

theorem bootstrap {N m : ℕ} (Q : P.quietAfter N) (hs : P.start ≤ m) (hm : 8 ≤ m)
    (hn : N ≤ m) {s : ℚ} (s1 : s ≤ 1) (bad : (P.T m).k*s ≤ 1/100)
    (R : Route P.T P.q P.mix m s) (i : ℕ) :
    3/4 + 1/(orbit P.q m i : ℚ) ≤ (R.lane i).avg Score.h := by
  induction i with
  | zero =>
    rw [R.initial, orbit]
    have h : (8 : ℚ) ≤ m := by exact_mod_cast hm
    linarith only [bad,survive s1 (P.T m).k,one_div_le_one_div_of_le (by norm_num) h]
  | succ i ih =>
    let n := orbit P.q m i
    have h : m+i ≤ n := P.orbit_grows hs hm i
    have st : P.start ≤ n := by omega
    have root : (R.lane i).avg Score.s ≤ (P.T n).γ := by
      rw [R.marginal]; exact (P.quiet_root Q st (by omega)).le
    have loss := (mul_le_mul_of_nonneg_left root
      (Nat.cast_nonneg (α := ℚ) (P.T (P.q n)).k)).trans (P.budgets n st).2.2.2
    have step := P.degrade R i
    rw [orbit] at step ⊢
    linarith only [step,ih,loss,P.halve st (by omega)]

theorem many_exposed {D : Law Score} {d : ℚ} (hd : 0 < d)
    (a : 3/4 ≤ D.avg Score.h) (b : D.avg Score.s ≤ d/4) : 1/2 ≤ risk d D := by
  have h : D.avg (fun z => d*z.h) ≤ D.avg (fun z => d*exposed d z + z.s) := by
    apply D.mono; intro z; unfold exposed; split
    · linarith only [z.s0]
    · linarith [mul_le_mul_of_nonneg_left z.h1 hd.le]
  rw [D.scale,D.add,D.scale] at h
  apply le_of_mul_le_mul_left _ hd
  unfold risk; linarith only [b,h,mul_le_mul_of_nonneg_left a hd.le]

/-- The second alternative concerns the same filtered mixture at all lengths,
not a filter chosen separately at each successful length. -/
theorem dichotomy :
    (∃ N, ∀ n, N ≤ n → ∀ x, P.seed n x → 1/100 < tapes P.c n * P.rate n x) ∨
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 - 1/(n : ℚ)^P.c ≤ P.joint n) := by
  by_cases ho : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 - 1/(n : ℚ)^P.c ≤ P.joint n
  · exact Or.inr ho
  left
  push Not at ho
  obtain ⟨M,hM⟩ := ho
  let N := M + P.start + 8
  have Q : P.quietAfter N := by
    intro n hn; unfold N at hn
    by_contra! loud
    exact (hM n (by omega)).not_ge (P.filtered (by omega) (by omega) loud)
  refine ⟨N,fun m hm x hx => ?_⟩
  have hs : P.start ≤ m := by unfold N at hm; omega
  have h8 : 8 ≤ m := by unfold N at hm; omega
  rw [← (P.parameters m hs).2.2]
  by_contra! bad
  obtain ⟨s1,⟨R⟩⟩ := P.chains m hs x hx
  obtain ⟨i,hi⟩ := R.listed
  let n := orbit P.q m i
  have hg : m + i ≤ n := P.orbit_grows hs h8 i
  have st : P.start ≤ n := by omega
  have grow := P.grows n st
  have win : 3/4 ≤ (R.lane i).avg Score.h := by
    linarith only [P.bootstrap Q hs h8 hm s1 bad R i, one_div_nonneg.mpr (Nat.cast_nonneg (α := ℚ) n)]
  have low : (R.lane i).avg Score.s ≤ cap P.c (P.q n)/4 := by
    rw [R.marginal, ← (P.parameters n st).2.1]
    exact (P.quiet_root Q st (by omega)).le.trans (P.T n).small
  have exposedLane := many_exposed (cap_pos P.c (P.q n) (by omega)) win low
  have listed : Includes (P.mix (P.q n)) (R.lane i) := hi i le_rfl
  linarith only [exposedLane,listed.bound (cap P.c (P.q n)),Q (P.q n) (by omega),
    (P.budgets (P.q n) (by omega)).2.1]
end Menu

#print axioms Menu.bootstrap
#print axioms Menu.dichotomy
end Public
