module
public import Advice
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Key-length tradeoff, with an explicit threshold on the polynomial probe
budgets. Squaring the estimate avoids conventions for fractional powers. -/
@[expose] public section
noncomputable section
namespace JointProbes
open Separate Finset Filter
open scoped Classical
variable {X Y K : Type} {n k R s t T : ℕ} {δ : ℝ}

def factorA (n R s t : ℕ) := (1+bBits n s t)^(R-1)
def budget (n k t : ℕ) := k+n*(t+1)

theorem u_pos (s t : ℕ) : 0 < U s t := by unfold U; omega

theorem b_pos (hn : 0 < n) (s t : ℕ) : 0 < bBits n s t := by
  have := u_pos s t; unfold bBits; positivity

theorem growth (hn : 0 < n) : 2^(R-1) ≤ factorA n R s t :=
  Nat.pow_le_pow_left (by have := b_pos hn s t; omega) _

theorem binomial {p : ℝ} (hp : 0 ≤ p) (h : ℕ) (hh : 0 < h) (size : 6*T*p ≤ h) :
    (T.choose h:ℝ)*p^h*2^h ≤ 1 := by
  by_cases ht : T < h
  · simp [Nat.choose_eq_zero_of_lt ht]
  have nz : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  let z := (h:ℝ)/T
  have zpos : 0 ≤ z := by unfold z; positivity
  have small : p*2 ≤ z/3 := by unfold z; rw [le_div_iff₀ (by norm_num),le_div_iff₀ nz]; linarith
  have a : (T.choose h:ℝ)*z^h ≤ (z+1)^T := by
    rw [add_pow]
    have u := single_le_sum (s := range (T+1)) (f := fun i => z^i*(1:ℝ)^(T-i)*(T.choose i:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (show h < T+1 by omega))
    rw [mul_comm]
    simpa only [one_pow,mul_one] using u
  have b : (z+1)^T ≤ (3:ℝ)^h := by
    apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp z) T).trans
    rw [← Real.exp_nat_mul,show (T:ℝ)*z = h by unfold z; field_simp]
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le h
  rw [mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small h)
    (Nat.cast_nonneg _)).trans (by rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]; exact a.trans b)

def quota (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => (1+b)*quota b c r + c

theorem cap_bound (b c R : ℕ) (hb : 0 < b) : quota b c R ≤ 2*c*(1+b)^(R-1) := by
  cases R with
  | zero => simp [quota]
  | succ r =>
    suffices a : quota b c (r+1)+c ≤ 2*c*(1+b)^r by exact (Nat.le_add_right ..).trans a
    induction r with
    | zero => simp [quota]; omega
    | succ r ih =>
      rw [quota,pow_succ,← mul_assoc,mul_comm _ (1+b)]
      nlinarith [Nat.mul_le_mul_left (1+b) ih,Nat.mul_le_mul_right c hb]

theorem rare (hn : 20 ≤ n) : (n:ℝ)*10000 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [pow_succ,Nat.cast_succ]
    have l : (20:ℝ) ≤ n := by exact_mod_cast h
    linarith

namespace Setup
variable [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] {P : Protocol X Y K R s t} (d : Setup P T δ)

include d in
theorem stage_bound (hn : 20 ≤ n) (hr : R ≤ n)
    (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1)) (keys : Fintype.card K ≤ 2^k)
    (sparse : (factorA n R s t:ℝ)*T*U s t*δ ≤ 0.0000001) :
    T+1 ≤ 5000*factorA n R s t*budget n k t := by
  let a := aBits n k t
  let b := bBits n s t
  let A := factorA n R s t
  let p := (T:ℝ)*s*(100*δ)
  let c := a+n+⌈6*T*p⌉₊
  let h := fun i => a+b*quota b c i+n+⌈6*T*p⌉₊
  have hp : 0 ≤ p := by unfold p; have := d.pos; positivity
  have grow (i : ℕ) (_ : i<R) : quota b c i + h i ≤ quota b c (i+1) := by
    unfold h; rw [quota,add_mul,one_mul]; unfold c; omega
  have small (i : ℕ) : (2:ℝ)^(a+b*quota b c i)*((T.choose (h i):ℝ)*p^(h i)) ≤ 1/2^n := by
    have pos : 0 < h i := by unfold h; omega
    have size : 6*T*p ≤ (h i:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
    have l := binomial hp _ pos size
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm (2^_),mul_assoc,← pow_add]
    apply le_trans _ l
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)) (by positivity)
  have tail := (d.tail (by omega) x y keys _ _ grow).trans (sum_le_sum fun i _ => small i)
  rw [sum_const,card_range,nsmul_eq_mul] at tail
  have fail : prob d.law (fun w => quota b c R < d.count R w) ≤ 0.0001 := by
    apply tail.trans
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have z : (R:ℝ) ≤ n := Nat.cast_le.mpr hr
    linarith [rare hn]
  have low := d.discovery_lower.trans (d.expectation (quota b c R))
  have cap_le : (quota b c R:ℝ) ≤ 2*c*A := by exact_mod_cast cap_bound b c R (b_pos (by omega) s t)
  have a₁ : (1:ℝ) ≤ A := by unfold A factorA; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have num : a+n+1 ≤ 5*budget n k t := by unfold a aBits budget; nlinarith
  have aux : t+1 ≤ budget n k t := by unfold budget; nlinarith
  have cc : (c:ℝ) ≤ 5*budget n k t+6*T*p := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 6*T*p by positivity)
    have z : (a:ℝ)+n+1 ≤ 5*budget n k t := by exact_mod_cast num
    unfold c; push_cast; linarith
  have q : (s:ℝ) ≤ U s t := by exact_mod_cast (show s ≤ U s t by unfold U; omega)
  have save : (A:ℝ)*p ≤ 0.00001 := by
    have z := mul_le_mul_of_nonneg_left q (show 0 ≤ (A:ℝ)*T*δ by have := d.pos; positivity)
    change (A:ℝ)*T*U s t*δ ≤ _ at sparse
    unfold p; linarith
  have next : (t:ℝ)+1 ≤ A*(budget n k t:ℝ) :=
    le_trans (by exact_mod_cast aux : (t:ℝ)+1 ≤ budget n k t) (le_mul_of_one_le_left (by positivity) a₁)
  have result : (T:ℝ)+1 ≤ 5000*A*(budget n k t:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left fail (Nat.cast_nonneg (α := ℝ) T),
      mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left save (Nat.cast_nonneg (α := ℝ) T)]
  exact_mod_cast result
end Setup

/-- Choose the largest integer T with 10^8 T² U² A ≤ N. -/
theorem schedule (N u A : ℕ) (hu : 0<u) (ha : 0<A) :
    ∃ T : ℕ, 100000000*T^2*u^2*A ≤ N ∧ N < 100000000*(T+1)^2*u^2*A := by
  let good := fun T : ℕ => 100000000*T^2*u^2*A ≤ N
  let T := Nat.findGreatest good N
  have ok : good T := Nat.findGreatest_spec (Nat.zero_le _) (by simp [good])
  refine ⟨T,ok,?_⟩
  by_contra! e
  have l : T+1 ≤ N := by
    apply le_trans _ e
    have z : 1 ≤ u^2*A := Nat.mul_pos (Nat.pow_pos hu) ha
    nlinarith [Nat.mul_le_mul_left (100000000*(T+1)^2) z]
  exact (Nat.not_succ_le_self T) (Nat.le_findGreatest (P := good) l e)

/-- Finite form of (1), squared. No constraints on the losing private runs. -/
theorem key_length [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
    (P : Protocol X Y K R s t) (hn : 20 ≤ n)
    (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1)) (keys : Fintype.card K ≤ 2^k)
    (poly : 1000000000*(pool s)^2*(U s t)^2 ≤ 2^n) :
    2^n ≤ 50000000^2 * (U s t)^2 * (budget n k t)^2 * (factorA n R s t)^3 := by
  let A := factorA n R s t
  let u := U s t
  have hu : 0 < u := u_pos ..
  have ha : 0 < A := by unfold A factorA; positivity
  have hb : 0 < budget n k t := by
    unfold budget
    have : 0 < n := by omega
    positivity
  by_cases h : n < R
  · have le : 2^n ≤ A := (Nat.pow_le_pow_right (by decide) (show n ≤ R-1 by omega)).trans (growth (by omega))
    apply le.trans
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) A).trans (Nat.le_mul_of_pos_left _ (by change 0 < 50000000^2*u^2*budget n k t^2; positivity))
  obtain ⟨T,lo,hi⟩ := schedule (2^n) u A hu ha
  have bound : T+1 ≤ 5000*A*budget n k t := by
    by_cases z : T = 0
    · subst T; change 0 < _; positivity
    have tp : 0 < T := by omega
    have pu : pool s ≤ T*A := by
      have aux : (T+1)^2 ≤ 4*T^2 := by nlinarith
      have a := Nat.mul_le_mul_right (100000000*u^2*A) aux
      have b := Nat.mul_le_mul_left (400000000*T^2*u^2) (Nat.le_self_pow (by decide : 2 ≠ 0) A)
      change 1000000000*(pool s)^2*u^2 ≤ _ at poly
      by_contra! bad
      have q := Nat.mul_le_mul_right (1000000000*u^2) (Nat.pow_le_pow_left bad.le 2)
      linarith [Nat.zero_le (T^2*A^2*u^2)]
    let N := (2:ℝ)^n
    let δ := 8*T*(u:ℝ)/N
    have Np : 0 < N := by unfold N; positivity
    have dp : 0 < δ := by unfold δ; positivity
    have st : (A:ℝ)*T*u*δ ≤ 0.0000001 := by
      have l : 100000000*(T:ℝ)^2*u^2*A ≤ N := by unfold N; exact_mod_cast lo
      unfold δ; rw [← mul_div_assoc,div_le_iff₀ Np]; linarith
    have a₁ : (1:ℝ) ≤ A := by exact_mod_cast ha
    have t₁ : (1:ℝ) ≤ T := by exact_mod_cast tp
    have small : (T:ℝ)*u*δ ≤ 0.000001 := by
      linarith [le_mul_of_one_le_left (show 0 ≤ (T:ℝ)*u*δ by positivity) a₁]
    have tiny : (u:ℝ)*δ ≤ 0.000001 := by
      linarith [le_mul_of_one_le_left (show 0 ≤ (u:ℝ)*δ by positivity) t₁]
    have many : (pool s:ℝ)*u*δ ≤ 0.000001 := by
      have a : (pool s:ℝ) ≤ T*(A:ℝ) := by exact_mod_cast pu
      linarith [mul_le_mul_of_nonneg_right a (show 0 ≤ (u:ℝ)*δ by positivity)]
    have room : (t:ℝ)*δ + 6*T*u < (Fintype.card X:ℝ)*δ := by
      have e : (Fintype.card X:ℝ)*δ = 8*T*u := by
        rw [x]; push_cast; exact mul_div_cancel₀ _ Np.ne'
      have c : (t:ℝ) ≤ u := by exact_mod_cast (show t ≤ U s t by unfold U; omega)
      have l : (1:ℝ) ≤ T*(u:ℝ) := by exact_mod_cast (show 1 ≤ T*u from Nat.mul_pos tp hu)
      linarith [mul_le_mul_of_nonneg_right c dp.le]
    let d : Setup P T δ := ⟨fun _ => Classical.arbitrary Y,dp,room,tiny,small,many⟩
    exact d.stage_bound hn (by omega) x y keys st
  apply hi.le.trans
  have b := Nat.mul_le_mul_right (100000000*u^2*A) (Nat.pow_le_pow_left bound 2)
  change 100000000*(T+1)^2*u^2*A ≤ 50000000^2*u^2*budget n k t^2*A^3
  linarith

/-- Even if empty batches are present, they cannot transmit information. -/
theorem no_joint [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
    (P : Protocol X Y K R 0 t) : Fintype.card X ≤ 202*t^3 := by
  let F : Table X Y := fun _ => Classical.arbitrary Y
  let beats := fun a b : Separate.Record X Y K =>
    let z := P.compare a.1 b.1 a.2 b.2
    z.output (z.hist F R) = true
  have correct (B : Table X Y) (i j : K) :
      beats (i,(P.tree i).run B) (j,(P.tree j).run B) ↔ P.rank B i < P.rank B j := by
    have empty : (P.plan B i j).seen B R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (P.joint_bound B i j))
    have eq := (P.plan B i j).replay B F R (by simp [empty])
    exact (congrArg (fun u => (P.plan B i j).output u = true) eq.symm).to_iff.trans (P.correct B i j)
  let C : Separate.Private (id : Table X Y → X → Y) K := {
    tree := P.tree
    beats := beats
    strict := fun B => {
      irrefl := fun i e => (lt_irrefl _ ((correct B i i).mp e))
      trans := fun i j l x y => (correct B i l).mpr
        (lt_trans ((correct B i j).mp x) ((correct B j l).mp y))
      trichotomous := fun i j x y => P.strict B (le_antisymm
        (le_of_not_gt fun e => y ((correct B j i).mpr e))
        (le_of_not_gt fun e => x ((correct B i j).mpr e))) } }
  have first (B : Table X Y) : ∀ j, P.rank B (C.least B) ≤ P.rank B j := fun j =>
    le_of_not_gt fun e => (C.first B j).not_gt ((C.rank_lt B j _).mp ((correct B _ _).mpr e))
  obtain ⟨B,l⟩ := C.worst_case (fun a => P.decode a.1 a.2) (by
    rintro B ⟨x,h⟩; exact P.avoids B _ (first B) x h)
  exact l.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((rows_size _).trans (P.limited B _ (first B))) 3))

private theorem dominates (c : ℕ) : ∀ᶠ n : ℕ in atTop, n^c ≤ 2^n := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one c (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
  change (n:ℝ)^c*(1/2:ℝ)^n < 1 at hn
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul] at hn
  exact_mod_cast hn.le

theorem poly_bounds {c : ℕ} (hn : 50000000 ≤ n) (ts : t ≤ n^c) (ss : s ≤ n^c) :
    pool s ≤ n^(c+1) ∧ U s t ≤ n^(2*c+1) ∧ 1+bBits n s t ≤ n^(2*c+3) := by
  have z : 0 < n := by omega
  have a : 1 ≤ n^c := Nat.one_le_pow _ _ z
  have l : pool s ≤ 64*n^c := by unfold pool; omega
  have q : pool s ≤ n^(c+1) := by rw [pow_succ]; nlinarith
  have u : U s t ≤ n^(2*c+1) := by
    rw [pow_succ,Nat.pow_mul']
    unfold U
    nlinarith [Nat.mul_le_mul l ss,Nat.mul_le_mul_left ((n^c)^2) hn]
  refine ⟨q,u,?_⟩
  rw [show 2*c+3 = (2*c+1)+2 by omega,pow_add]
  have h : 1 ≤ n^(2*c+1) := Nat.one_le_pow _ _ z
  unfold bBits
  have y : 6*n+1 ≤ n^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left (n^(2*c+1)) y,Nat.mul_le_mul_left (6*n) u]

theorem threshold (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s t : ℕ, s ≤ n^c → t ≤ n^c →
      1000000000*(pool s)^2*(U s t)^2 ≤ 2^n := by
  filter_upwards [eventually_ge_atTop 1000000000,dominates (6*c+5)] with n hn e
  intro s t ss ts
  obtain ⟨a,b,_⟩ := poly_bounds (by omega : 50000000 ≤ n) ts ss
  apply le_trans _ e
  apply (Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.pow_le_pow_left a 2)) (Nat.pow_le_pow_left b 2)).trans
  rw [← pow_mul,← pow_mul,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  omega

/-- k is allowed to be any upper bound on the key bits. -/
theorem asymptotic (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R k : ℕ}, Protocol X Y K R s t → Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      Fintype.card K ≤ 2^k → s ≤ n^c → t ≤ n^c →
      2^n ≤ 50000000^2*(U s t)^2*(budget n k t)^2*(factorA n R s t)^3 := by
  filter_upwards [eventually_ge_atTop 20,threshold c] with n hn e
  intro X Y K _ _ _ _ _ s t R k P x y keys ss ts
  exact key_length P hn x y keys (e s t ss ts)

def exponent (c R : ℕ) := 2 + (2*c+1)*2 + (c+2)*2 + ((2*c+3)*(R-1))*3

/-- At fixed R the number of key bits (plus one) is at least the square
root of 2^n divided by a polynomial. -/
theorem fixed_rounds (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R k : ℕ}, Protocol X Y K R s t → Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      Fintype.card K ≤ 2^k → s ≤ n^c → t ≤ n^c →
      2^n ≤ n^(exponent c R)*(k+1)^2 := by
  filter_upwards [eventually_ge_atTop 50000000,asymptotic c] with n hn e
  intro X Y K _ _ _ _ _ s t R k P x y keys ss ts
  apply (e P x y keys ss ts).trans
  obtain ⟨_,u,b⟩ := poly_bounds hn ts ss
  have a : factorA n R s t ≤ n^((2*c+3)*(R-1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left b _
  have z : 0 < n := by omega
  have h : 1 ≤ n^c := Nat.one_le_pow _ _ z
  have l : n*(t+1) ≤ n^(c+2) := by
    rw [pow_succ,pow_succ,mul_comm n]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have d : budget n k t ≤ n^(c+2)*(k+1) := by
    unfold budget; nlinarith [Nat.mul_le_mul_right k (Nat.one_le_pow (c+2) n z)]
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hn 2)
    (Nat.pow_le_pow_left u 2)) (Nat.pow_le_pow_left d 2)) (Nat.pow_le_pow_left a 3)).trans
  unfold exponent
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,pow_add n (_+_) _,pow_add n (_+_) _,pow_add n 2]
  exact le_of_eq (by ring)

/-- For polynomial probes and polynomial key bits, R ceil(log₂ n) is
bounded below by a positive constant times n. -/
theorem rounds (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t R : ℕ}, Protocol X Y K R s t → Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      Fintype.card K ≤ 2^(n^c) → s ≤ n^c → t ≤ n^c → 1 ≤ R →
      n ≤ (14*c+21)*R*Nat.clog 2 n := by
  filter_upwards [eventually_ge_atTop 2,fixed_rounds c] with n hn e
  intro X Y K _ _ _ _ _ s t R P x y keys ss ts hr
  have h := e P x y keys ss ts
  have l : n^c+1 ≤ n^(c+1) := by
    rw [pow_succ]; nlinarith [Nat.one_le_pow c n (by omega)]
  have m := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2))
  rw [← pow_mul,← pow_add] at m
  have p := m.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) n) _)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2),mul_comm] at p
  apply p.trans
  apply Nat.mul_le_mul_right
  unfold exponent
  nlinarith [Nat.sub_add_cancel hr,Nat.mul_le_mul_left c (Nat.sub_add_cancel hr).le]

theorem exponential_keys (c R : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] [Nonempty Y]
      {s t : ℕ}, Protocol X Y K R s t → Fintype.card X = 2^n → Fintype.card Y = 2^(n+1) →
      s ≤ n^c → t ≤ n^c →
      2^n ≤ n^(exponent c R+1)*(Nat.clog 2 (Fintype.card K))^2 := by
  filter_upwards [eventually_ge_atTop 4,fixed_rounds c,dominates (exponent c R+1)] with n hn e l
  intro X Y K _ _ _ _ _ s t P x y ss ts
  let k := Nat.clog 2 (Fintype.card K)
  have z : 2^n ≤ n^(exponent c R)*(k+1)^2 := e P x y (Nat.le_pow_clog (by decide) _) ss ts
  have pos : 0 < k := by
    by_contra! h
    have m : k = 0 := by omega
    rw [m] at z; simp only [zero_add,one_pow,mul_one] at z
    rw [pow_succ] at l
    nlinarith [Nat.one_le_pow (exponent c R) n (by omega)]
  rw [pow_succ,mul_assoc]
  apply z.trans
  exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right (k^2) hn])

/-- Start with just the strict total order produced by the adaptive comparison
program. The natural-valued ranks in `Protocol` are constructed, not advice. -/
def ofOrder [Fintype K] (tree : K → Tree X Y)
    (decode : K → Transcript X Y → Y)
    (compare : K → K → Transcript X Y → Transcript X Y → Program X Y)
    (bound : ∀ i j u v B, ((compare i j u v).seen B R).card ≤ s)
    (lt : Table X Y → K → K → Prop) (strict : ∀ B, IsStrictTotalOrder K (lt B))
    (actual : ∀ B i j, let z := compare i j ((tree i).run B) ((tree j).run B);
      z.output (z.hist B R) = true ↔ lt B i j)
    (short : ∀ B i, (∀ j, ¬ lt B j i) → ((tree i).run B).length ≤ t)
    (missing : ∀ B i, (∀ j, ¬ lt B j i) → ∀ x, B x ≠ decode i ((tree i).run B)) :
    Protocol X Y K R s t := by
  let pred := fun B i => univ.filter (fun j => lt B j i)
  have earlier (B : Table X Y) (i j : K) (h : lt B i j) : (pred B i).card < (pred B j).card := by
    apply card_lt_card
    refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,(strict B).trans _ _ _ (mem_filter.mp hk).2 h⟩,?_⟩
    intro sub
    exact (strict B).irrefl i (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,h⟩))).2
  have iff' (B : Table X Y) (i j : K) : lt B i j ↔ (pred B i).card < (pred B j).card := by
    refine ⟨earlier B i j,fun h => ?_⟩
    by_contra no
    have eq := (strict B).trichotomous i j no (fun v => h.not_gt (earlier B j i v))
    exact h.ne (by rw [eq])
  exact {
    tree := tree
    decode := decode
    compare := compare
    bounded := bound
    rank := fun B i => (pred B i).card
    strict := fun B i j e => (strict B).trichotomous i j
      (fun h => (earlier B i j h).ne e) (fun h => (earlier B j i h).ne e.symm)
    correct := fun B i j => (actual B i j).trans (iff' B i j)
    limited := fun B i h => short B i fun j e => (h j).not_gt (earlier B j i e)
    avoids := fun B i h => missing B i fun j e => (h j).not_gt (earlier B j i e) }

#print axioms exponential_keys
#print axioms ofOrder
#print axioms no_joint
#print axioms asymptotic
#print axioms fixed_rounds
#print axioms rounds
#print axioms Setup.stage_bound
#print axioms key_length
end JointProbes
