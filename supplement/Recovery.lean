import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Size
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!\nDeterministic recovery from cancellation in one unknown prime component.
Only `N`, the shifts and a sparsity bound enter the search. The component,
series, polynomials and precision occur only in its correctness proof.
-/

namespace Recovery

open Finset Polynomial

section Multiplicity

variable {p : ℕ} [hp : Fact p.Prime]

/-- Lucas at a single prime power. -/
private lemma choose_digit (r i : ℕ) :
    (r.choose (p ^ i) : ZMod p) = 0 ↔ r / p ^ i % p = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  induction i generalizing r with
  | zero => simp [Nat.dvd_iff_mod_eq_zero]
  | succ i ih =>
    rw [(Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := r) (k := p ^ (i + 1))
      (p := p)).dvd_iff (dvd_refl p), pow_succ, Nat.mul_mod_left, Nat.choose_zero_right,
      one_mul, Nat.mul_div_cancel _ hp.out.pos, ih, Nat.div_div_eq_div_mul, mul_comm p]

private lemma taylor_lead {P : (ZMod p)[X]} (hP : P ≠ 0) :
    (taylor 1 P).coeff (P.rootMultiplicity 1) ≠ 0 ∧
    ∀ n < P.rootMultiplicity 1, (taylor 1 P).coeff n = 0 := by
  obtain ⟨U, he, hu⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 1
  rw [dvd_iff_isRoot, IsRoot.def] at hu
  have ht : taylor 1 P = X ^ P.rootMultiplicity 1 * taylor 1 U := by
    conv_lhs => rw [he, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  rw [ht]
  constructor
  · simpa only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self, taylor_coeff_zero] using hu
  · intro n hn
    rw [coeff_X_pow_mul', ite_eq_right hn.not_ge]

private lemma translated_hasse (P : (ZMod p)[X]) (k n : ℕ) :
    (taylor 1 (hasseDeriv k P)).coeff n =
      ((n + k).choose k : ZMod p) * (taylor 1 P).coeff (n + k) := by
  rw [taylor_coeff, taylor_coeff, ← LinearMap.comp_apply, hasseDeriv_comp,
    LinearMap.smul_apply, Nat.choose_symm_add, eval_smul, nsmul_eq_mul]

/-- Differentiating at a nonzero digit decreases the multiplicity exactly. -/
private lemma drop_order {P : (ZMod p)[X]} (hP : P ≠ 0) {k : ℕ}
    (hc : ((P.rootMultiplicity 1).choose k : ZMod p) ≠ 0) :
    hasseDeriv k P ≠ 0 ∧ (hasseDeriv k P).rootMultiplicity 1 = P.rootMultiplicity 1 - k := by
  have hk : k ≤ P.rootMultiplicity 1 := by
    by_contra! h
    exact hc (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero])
  obtain ⟨hl, hz⟩ := taylor_lead hP
  have hne : (taylor 1 (hasseDeriv k P)).coeff (P.rootMultiplicity 1 - k) ≠ 0 := by
    rw [translated_hasse, Nat.sub_add_cancel hk]
    exact mul_ne_zero hc hl
  have hd : hasseDeriv k P ≠ 0 := by
    intro h
    exact hne (by rw [h, map_zero, coeff_zero])
  obtain ⟨hl', hz'⟩ := taylor_lead hd
  refine ⟨hd, le_antisymm (le_of_not_gt fun h => hne (hz' _ h)) ?_⟩
  by_contra! h
  exact hl' (by rw [translated_hasse, hz _ (by omega), mul_zero])

/-- A translate of the exponent set can force one term to disappear without
changing the multiplicity at 1. -/
private lemma thin (P : (ZMod p)[X]) (hP : P ≠ 0) (i : ℕ) :
    ∃ U : (ZMod p)[X], U ≠ 0 ∧ U.rootMultiplicity 1 = P.rootMultiplicity 1 ∧
      (hasseDeriv (p ^ i) U).support.card < P.support.card := by
  obtain ⟨e, he⟩ := support_nonempty.mpr hP
  let k := p ^ i
  have hk : 0 < k := pow_pos hp.out.pos i
  let b := e * p * k - e
  have hb : e + b = e * p * k := by
    have h := Nat.mul_le_mul_right e (show 1 ≤ p * k from Nat.mul_pos hp.out.pos hk)
    rw [one_mul, mul_comm (p * k), ← mul_assoc] at h
    exact Nat.add_sub_of_le h
  let U := P * X ^ b
  have hu : U ≠ 0 := mul_ne_zero hP (pow_ne_zero _ X_ne_zero)
  refine ⟨U, hu, ?_, ?_⟩
  · rw [rootMultiplicity_mul hu, rootMultiplicity_eq_zero (p := (X : (ZMod p)[X]) ^ b)
      (by simp [IsRoot.def]), add_zero]
  have hc : U.support.card ≤ P.support.card := by
    refine card_le_card_of_injOn (fun n => n - b) ?_ ?_
    · intro n hn
      rw [mem_coe, mem_support_iff, coeff_mul_X_pow'] at hn
      rw [mem_coe, mem_support_iff]
      split at hn
      · exact hn
      · exact (hn rfl).elim
    · intro n hn m hm heq
      rw [mem_coe, mem_support_iff, coeff_mul_X_pow'] at hn hm
      dsimp at heq
      split at hn <;> split at hm <;> first | contradiction | omega
  have hm : e + b ∈ U.support := by
    rw [mem_support_iff, coeff_mul_X_pow]
    exact mem_support_iff.mp he
  have hi : (hasseDeriv k U).support.card ≤ (U.support.erase (e + b)).card := by
    refine card_le_card_of_injOn (fun n => n + k) ?_
      (fun _ _ _ _ h => Nat.add_right_cancel h)
    intro n hn
    rw [mem_coe, mem_support_iff, hasseDeriv_coeff] at hn
    rw [mem_coe, mem_erase, mem_support_iff]
    refine ⟨?_, right_ne_zero_of_mul hn⟩
    intro heq
    apply left_ne_zero_of_mul hn
    change ((n + k).choose (p ^ i) : ZMod p) = 0
    dsimp at heq
    rw [choose_digit, heq, hb, Nat.mul_div_cancel _ hk, Nat.mul_mod_left]
  exact lt_of_le_of_lt hi ((card_erase_lt_of_mem hm).trans_le hc)

/-- Each base-`p` digit of the order at 1 is strictly below the support size.
The induction concerns one digit at a time, not the full digit product. -/
theorem multiplicity_digit {P : (ZMod p)[X]} (hP : P ≠ 0) (i : ℕ) :
    P.rootMultiplicity 1 / p ^ i % p < P.support.card := by
  induction P using WellFounded.induction (measure fun Q : (ZMod p)[X] => Q.support.card).wf with
  | h P ih =>
    by_cases hz : P.rootMultiplicity 1 / p ^ i % p = 0
    · rw [hz]; exact card_pos.mpr (support_nonempty.mpr hP)
    obtain ⟨U, hu, he, hs⟩ := thin P hP i
    have hc := mt (choose_digit (P.rootMultiplicity 1) i).mp hz
    rw [← he] at hc
    obtain ⟨hd, hr⟩ := drop_order hu hc
    have h := ih _ hs hd
    rw [hr, he, show P.rootMultiplicity 1 - p ^ i = P.rootMultiplicity 1 - p ^ i * 1 by
      rw [mul_one], Nat.sub_mul_div] at h
    let n := P.rootMultiplicity 1 / p ^ i
    have hm : (n - 1) % p + 1 = n % p := by
      have hn : n ≠ 0 := fun hn => hz (by change n % p = 0; rw [hn, Nat.zero_mod])
      have hle := Nat.mod_lt (n - 1) hp.out.pos
      have hmod : ((n - 1) % p + 1) % p = n % p := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
      rcases (show (n - 1) % p + 1 ≤ p by omega).eq_or_lt with eq | lt
      · rw [eq, Nat.mod_self] at hmod; exact (hz hmod.symm).elim
      · rwa [Nat.mod_eq_of_lt lt] at hmod
    change n % p < _
    rw [← hm]
    exact lt_of_le_of_lt h hs

end Multiplicity

section Series

variable {p N B : ℕ} [hp : Fact p.Prime]
  {S : Finset ℕ} {F : PowerSeries (ZMod p)} {Q : ℕ → (ZMod p)[X]}

/-- Substituting a series with a simple crossing at 1 preserves multiplicity. -/
lemma normalized_order (hF : (F - 1).order = 1) {P : (ZMod p)[X]} (hP : P ≠ 0) :
    (aeval F P).order = (P.rootMultiplicity 1 : ℕ∞) := by
  obtain ⟨U, he, hu⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 1
  rw [dvd_iff_isRoot, IsRoot.def] at hu
  have h₀ : PowerSeries.constantCoeff F = 1 := by
    have h := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp (hF ▸ one_ne_zero :
      (F - 1).order ≠ 0)
    rwa [map_sub, map_one, sub_eq_zero] at h
  have hU : (aeval F U).order = 0 := by
    by_contra h
    apply hu
    have heval := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h
    rw [aeval_def, hom_eval₂, h₀, eval₂_at_one, RingHom.comp_apply,
      PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] at heval
    exact heval
  conv_lhs => rw [he, map_mul, map_pow, map_sub, aeval_X, C_1, map_one,
    PowerSeries.order_mul, PowerSeries.order_pow, hF, hU, add_zero, nsmul_eq_mul, mul_one]

/-- The `a`-th nonlinear summand in the component of characteristic `p`. -/
noncomputable def term (N : ℕ) (F : PowerSeries (ZMod p)) (Q : ℕ → (ZMod p)[X]) (a : ℕ) :=
  PowerSeries.X ^ a * aeval (F ^ N) (Q a)

noncomputable def height (N : ℕ) (P : (ZMod p)[X]) :=
  (expand (ZMod p) N P).rootMultiplicity 1

lemma term_order (hN : 0 < N) (hF : (F - 1).order = 1) {a : ℕ} (ha : Q a ≠ 0) :
    (term N F Q a).order = ((a + height N (Q a) : ℕ) : ℕ∞) := by
  rw [term, PowerSeries.order_mul, PowerSeries.order_X_pow, ← expand_aeval,
    normalized_order hF ((expand_ne_zero hN).mpr ha), Nat.cast_add]
  rfl

lemma height_dvd (hd : p ∣ N) (P : (ZMod p)[X]) : p ∣ height N P := by
  obtain ⟨m, rfl⟩ := hd
  rw [height, expand_mul, rootMultiplicity_expand]
  exact dvd_mul_right _ _

lemma height_digit (hN : 0 < N) {P : (ZMod p)[X]} (hP : P ≠ 0) (i : ℕ) :
    height N P / p ^ i % p < P.support.card := by
  refine (multiplicity_digit ((expand_ne_zero hN).mpr hP) i).trans_le ?_
  apply le_trans _ (card_image_le (s := P.support) (f := fun e => e * N))
  apply card_le_card
  intro e he
  rw [mem_support_iff, coeff_expand hN] at he
  split at he
  next hd => exact mem_image.mpr ⟨e / N, mem_support_iff.mpr he, Nat.div_mul_cancel hd⟩
  next => exact (he rfl).elim

/-- Vanishing through exponent `B`, with at least one visible summand. -/
def Cancellation (N B : ℕ) (S : Finset ℕ) (F : PowerSeries (ZMod p))
    (Q : ℕ → (ZMod p)[X]) : Prop :=
  (∀ j ≤ B, PowerSeries.coeff j (∑ a ∈ S, term N F Q a) = 0) ∧
  ∃ a ∈ S, ∃ j ≤ B, PowerSeries.coeff j (term N F Q a) ≠ 0

theorem cancellation_tie (hN : 0 < N) (hF : (F - 1).order = 1)
    (h : Cancellation N B S F Q) :
    ∃ a ∈ S, ∃ b ∈ S, b < a ∧ a ≤ B ∧ Q a ≠ 0 ∧ Q b ≠ 0 ∧
      a + height N (Q a) = b + height N (Q b) := by
  classical
  obtain ⟨hvan, c, hc, j, hj, hsurv⟩ := h
  have hq : Q c ≠ 0 := by
    intro hz; exact hsurv (by simp [term, hz])
  let w := fun a => a + height N (Q a)
  have hcj : w c ≤ j := by
    have hc' := PowerSeries.order_le j hsurv
    rw [term_order hN hF hq] at hc'
    exact_mod_cast hc'
  obtain ⟨a, ha, hmin⟩ := exists_min_image (S.filter fun a => Q a ≠ 0) w
    ⟨c, mem_filter.mpr ⟨hc, hq⟩⟩
  have haB := (hmin c (mem_filter.mpr ⟨hc, hq⟩)).trans (hcj.trans hj)
  obtain ⟨haS, haQ⟩ := mem_filter.mp ha
  have hpair : ∃ b ∈ S, b ≠ a ∧ Q b ≠ 0 ∧ w b = w a := by
    by_contra! hn
    have hz := hvan (w a) haB
    rw [map_sum, sum_eq_single_of_mem a haS] at hz
    · exact (PowerSeries.order_eq_nat.mp (term_order hN hF haQ)).1 hz
    · intro b hb hba
      by_cases hq' : Q b = 0
      · simp [term, hq']
      have hlt := lt_of_le_of_ne (hmin b (mem_filter.mpr ⟨hb, hq'⟩)) (hn b hb hba hq').symm
      apply PowerSeries.coeff_of_lt_order
      rw [term_order hN hF hq']
      exact_mod_cast hlt
  obtain ⟨b, hb, hne, hbQ, he⟩ := hpair
  unfold w at he haB
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, haS, b, hb, hlt, by omega, haQ, hbQ, he.symm⟩
  · exact ⟨b, hb, a, haS, hgt, by omega, hbQ, haQ, he⟩

lemma exact_cancellation (hN : 0 < N) (hF : (F - 1).order = 1)
    (hsum : ∑ a ∈ S, term N F Q a = 0) (hne : ∃ a ∈ S, Q a ≠ 0) :
    ∃ B, Cancellation N B S F Q := by
  obtain ⟨a, ha, hq⟩ := hne
  exact ⟨a + height N (Q a), fun j _ => by rw [hsum, map_zero],
    a, ha, _, le_rfl, (PowerSeries.order_eq_nat.mp (term_order hN hF hq)).1⟩

end Series

/-! ## Root search on binary integers -/

/-- Start at `x`, determine exactly `n` bits, most significant first. -/
def bisect (A c k : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x =>
    let m := x + 2 ^ n
    bisect A c k n (if c * m ^ k ≤ A then m else x)

def root (A c k : ℕ) := bisect A c k A.size 0

variable {A c k T p x y : ℕ}

/-- Both branches stay in the specified half-open dyadic interval. -/
lemma bisect_range (A c k n x : ℕ) :
    x ≤ bisect A c k n x ∧ bisect A c k n x < x + 2 ^ n := by
  induction n generalizing x with
  | zero => simp [bisect]
  | succ n ih =>
    rw [bisect, pow_succ]
    split
    · have := ih (x + 2 ^ n); omega
    · have := ih x; omega

/-- The initial endpoint is `2 ^ A.size`. A midpoint is inside the current
interval, and the recursive call preserves its upper bound. -/
lemma bisect_step {n x u : ℕ} (h : x + 2 ^ (n + 1) ≤ u) (A c k : ℕ) :
    let m := x + 2 ^ n
    m < u ∧ (if c * m ^ k ≤ A then m else x) + 2 ^ n ≤ u := by
  rw [pow_succ] at h
  have : 0 < (2 : ℕ) ^ n := by positivity
  dsimp only
  split <;> omega

private lemma bisect_spec (n x : ℕ) (hl : c * x ^ k ≤ A) (hu : A < c * (x + 2 ^ n) ^ k) :
    c * bisect A c k n x ^ k ≤ A ∧ A < c * (bisect A c k n x + 1) ^ k := by
  induction n generalizing x with
  | zero => simpa [bisect] using And.intro hl hu
  | succ n ih =>
    rw [bisect]
    split
    next h =>
      apply ih _ h
      rw [pow_succ] at hu
      rwa [add_assoc, ← mul_two]
    next h => exact ih _ hl (lt_of_not_ge h)

theorem root_spec (A : ℕ) (hc : 0 < c) (hk : 0 < k) :
    c * root A c k ^ k ≤ A ∧ A < c * (root A c k + 1) ^ k := by
  apply bisect_spec
  · simp [Nat.zero_pow hk]
  · rw [zero_add]
    exact (Nat.lt_size_self A).trans_le ((Nat.le_self_pow hk.ne' _).trans
      (Nat.le_mul_of_pos_left _ hc))

/-- Bit size of any power comparison at a search point in the initial interval. -/
theorem comparison_size {m L : ℕ} (hc : c ≤ T) (hm : m ≤ 2 ^ L) (hk : k ≤ L) :
    (c * m ^ k).size ≤ T.size + L ^ 2 := by
  apply Nat.size_le.mpr
  rw [pow_add, sq, pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le (hc.trans_lt (Nat.lt_size_self T))
    ((Nat.pow_le_pow_left hm k).trans (Nat.pow_le_pow_right (by positivity) hk))
    (by positivity)

private lemma leading_position (hp : 1 < p) (hxy : y < x) (hx : p ∣ x) (hy : p ∣ y) :
    ∃ i : ℕ, y / p ^ (i + 1) < x / p ^ (i + 1) ∧
      x / p ^ (i + 2) = y / p ^ (i + 2) := by
  have ex : ∃ n : ℕ, x / p ^ (n + 1) = y / p ^ (n + 1) := by
    have h : x < p ^ (x + 1) := lt_trans (Nat.lt_succ_self x) (Nat.lt_pow_self hp)
    exact ⟨x, (Nat.div_eq_of_lt h).trans (Nat.div_eq_of_lt (hxy.trans h)).symm⟩
  have hs := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero =>
    rw [he, zero_add, pow_one] at hs
    have h := Nat.div_mul_cancel hx
    rw [hs, Nat.div_mul_cancel hy] at h
    omega
  | succ i =>
    rw [he] at hs
    exact ⟨i, lt_of_le_of_ne (Nat.div_le_div_right hxy.le)
      (Ne.symm (Nat.find_min ex (show i < Nat.find ex by omega))), hs⟩

private lemma remainder_bound (hp : 0 < p) (i : ℕ) (hx : x / p ^ i % p < T) :
    x % p ^ (i + 1) < T * p ^ i := by
  rw [pow_succ, ← Nat.div_lt_iff_lt_mul (pow_pos hp i), Nat.mod_mul_right_div_self]
  exact hx

/-- The top differing digit dominates. Even an arbitrarily long common prefix
has no effect on the search exponent. -/
lemma signed_digits (hp : 1 < p) (ht : T < p) (hxy : y < x)
    (hx : p ∣ x) (hy : p ∣ y)
    (dx : ∀ i, x / p ^ i % p < T) (dy : ∀ i, y / p ^ i % p < T) :
    ∃ c i : ℕ, 0 < c ∧ c ≤ T ∧ i < (x - y).size ∧
      c * (p - T) ^ (i + 1) ≤ x - y ∧ x - y ≤ c * (p + T) ^ (i + 1) := by
  obtain ⟨i, hlt, he⟩ := leading_position hp hxy hx hy
  let c := x / p ^ (i + 1) - y / p ^ (i + 1)
  have hc : 0 < c := Nat.sub_pos_of_lt hlt
  have hct : c ≤ T := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at he
    have hx' := Nat.div_add_mod (x / p ^ (i + 1)) p
    have hy' := Nat.div_add_mod (y / p ^ (i + 1)) p
    rw [he] at hx'
    have := dx (i + 1)
    unfold c; omega
  have hp' := Nat.lt_trans Nat.zero_lt_one hp
  have hrx := remainder_bound hp' i (dx i)
  have hry := remainder_bound hp' i (dy i)
  have hdiff : x - y + y % p ^ (i + 1) = c * p ^ (i + 1) + x % p ^ (i + 1) := by
    have h₁ := Nat.div_add_mod x (p ^ (i + 1))
    have h₂ := Nat.div_add_mod y (p ^ (i + 1))
    have hmul := Nat.mul_le_mul_left (p ^ (i + 1)) hlt.le
    unfold c
    rw [mul_comm _ (p ^ (i + 1)), Nat.mul_sub]
    apply Nat.add_right_cancel (m := p ^ (i + 1) * (y / p ^ (i + 1)))
    rw [add_assoc, add_comm (y % _), h₂, Nat.sub_add_cancel hxy.le,
      add_right_comm, Nat.sub_add_cancel hmul, h₁]
  have hm := Nat.le_mul_of_pos_left (T * p ^ i) hc
  have hlo : c * (p - T) * p ^ i ≤ x - y := by
    rw [Nat.mul_sub, Nat.sub_mul, mul_assoc, mul_assoc, ← pow_succ', Nat.sub_le_iff_le_add]
    exact (Nat.le_add_right _ _).trans (hdiff.symm.le.trans
      (Nat.add_le_add_left (hry.le.trans hm) _))
  refine ⟨c, i, hc, hct, Nat.lt_size.mpr ?_, ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hp i).trans
      ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hc (Nat.sub_pos_of_lt ht))).trans hlo)
  · rw [pow_succ', ← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le p T) i)).trans hlo
  · rw [pow_succ', ← mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left (c * (p + T))
      (Nat.pow_le_pow_left (Nat.le_add_right p T) i))
    rw [mul_add, add_mul, mul_assoc, mul_assoc c T, ← pow_succ']
    exact (Nat.le_add_right _ _).trans (hdiff.le.trans (Nat.add_le_add_left (hrx.le.trans hm) _))

/-- An integer interval around the floor root suffices; no real roots needed. -/
lemma near_root (hc : 0 < c) (hk : 0 < k)
    (hl : c * (p - T) ^ k ≤ A) (hu : A ≤ c * (p + T) ^ k) :
    p ≤ root A c k + T ∧ root A c k ≤ p + T := by
  obtain ⟨h₁, h₂⟩ := root_spec A hc hk
  constructor
  · have h : p - T < root A c k + 1 :=
      (Nat.pow_lt_pow_iff_left hk.ne').mp (Nat.lt_of_mul_lt_mul_left (hl.trans_lt h₂))
    omega
  · by_contra! h
    exact (h₁.trans hu).not_gt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h hk.ne') hc)

/-! ## Factor-blind candidates -/

def windows (A T : ℕ) : Finset ℕ :=
  (range T).biUnion fun d => (range A.size).biUnion fun i =>
    let r := root A (d + 1) (i + 1)
    (range (2 * T + 1)).image fun j => r + j - T

def gcds (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ S).image fun ab => Nat.gcd N (ab.1 - ab.2)

def candidates (N : ℕ) (S : Finset ℕ) (T : ℕ) : Finset ℕ :=
  gcds N S ∪ range (T + 1) ∪ ((S ×ˢ S).biUnion fun ab => windows (ab.1 - ab.2) T)

def proper (N : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter fun d => 1 < d ∧ d < N ∧ d ∣ N

def recover (N : ℕ) (S : Finset ℕ) (T : ℕ) := proper N (candidates N S T)

/-- Deterministically select a proper factor, returning zero on an empty set. -/
def factor (N : ℕ) (S : Finset ℕ) (T : ℕ) := (recover N S T).sup id

lemma windows_card (A T : ℕ) :
    (windows A T).card ≤ T * (A.size * (2 * T + 1)) := by
  unfold windows
  conv_rhs =>
    lhs; rw [← card_range T]
  conv_rhs => rw [← card_range A.size, ← card_range (2 * T + 1)]
  exact card_biUnion_le_card_mul _ _ _ fun _ _ =>
    card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le

theorem gcds_card (N : ℕ) (S : Finset ℕ) : (gcds N S).card ≤ S.card ^ 2 := by
  exact card_image_le.trans (by rw [card_product, sq])

/-- The bound counts the entire unfiltered search, including trivial divisors.
The inner `T * L` counts root calls per pair; each uses at most `L` bits. -/
theorem candidates_card (N : ℕ) (S : Finset ℕ) (T : ℕ) :
    (candidates N S T).card ≤
      S.card ^ 2 + (T + 1) + S.card ^ 2 * (T * (S.sup Nat.size * (2 * T + 1))) := by
  unfold candidates
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (gcds_card _ _) (card_range _).le)) ?_)
  rw [sq, ← card_product]
  apply card_biUnion_le_card_mul
  rintro ⟨a,b⟩ hab
  have ha : a ∈ S := (mem_product.mp hab).1
  refine (windows_card _ _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  exact (Nat.size_le_size (Nat.sub_le a b)).trans (le_sup (f := Nat.size) ha)

/-- The sum counts comparisons before any deduplication: `T` leading
coefficients, `size A` exponents, and `size A` bisection steps per root. -/
theorem comparison_count (S : Finset ℕ) (T : ℕ) :
    (∑ ab ∈ S ×ˢ S, T * (ab.1 - ab.2).size * (ab.1 - ab.2).size) ≤
      S.card ^ 2 * (T * S.sup Nat.size ^ 2) := by
  calc
    _ ≤ ∑ _ ∈ S ×ˢ S, T * S.sup Nat.size ^ 2 := by
      apply sum_le_sum
      rintro ⟨a, b⟩ hab
      have hle : (a - b).size ≤ S.sup Nat.size :=
        (Nat.size_le_size (Nat.sub_le a b)).trans (le_sup (mem_product.mp hab).1)
      rw [mul_assoc, sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hle hle)
    _ = _ := by simp [sq]

/-- A search for a particular pair never needs more than the maximum
shift bit length, even in the presence of cancellation of high digits. -/
theorem search_ranges {S : Finset ℕ} {a b d i : ℕ} (ha : a ∈ S)
    (hd : d ∈ range T) (hi : i ∈ range (a - b).size) :
    d + 1 ≤ T ∧ i + 1 ≤ (a - b).size ∧ (a - b).size ≤ S.sup Nat.size ∧
    root (a - b) (d + 1) (i + 1) < 2 ^ (a - b).size ∧
    ∀ m ≤ 2 ^ (a - b).size, ((d + 1) * m ^ (i + 1)).size ≤
      T.size + S.sup Nat.size ^ 2 := by
  have hle : (a - b).size ≤ S.sup Nat.size :=
    (Nat.size_le_size (Nat.sub_le a b)).trans (le_sup ha)
  refine ⟨mem_range.mp hd, mem_range.mp hi, hle, ?_, ?_⟩
  · simpa [root] using (bisect_range (a - b) (d + 1) (i + 1) (a - b).size 0).2
  · intro m hm
    exact comparison_size (mem_range.mp hd)
      (hm.trans (Nat.pow_le_pow_right (by decide) hle)) (le_trans (mem_range.mp hi) hle)

/-- All trial divisors, even before the proper-divisor filter, have at most
one more bit than the longest public integer. -/
theorem candidate_size {N z : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hz : z ∈ candidates N S T) :
    z.size ≤ max N.size (max (S.sup Nat.size) T.size) + 1 := by
  let M := max N.size (max (S.sup Nat.size) T.size)
  have hn : N < 2 ^ M := Nat.size_le.mp (le_max_left _ _)
  have ht : T < 2 ^ M := Nat.size_le.mp ((le_max_right _ _).trans (le_max_right _ _))
  apply Nat.size_le.mpr
  change z < 2 ^ (M + 1)
  rw [pow_succ]
  rcases mem_union.mp hz with hz | hz
  · rcases mem_union.mp hz with hz | hz
    · obtain ⟨ab, _, rfl⟩ := mem_image.mp hz
      have := Nat.le_of_dvd hN (Nat.gcd_dvd_left N (ab.1 - ab.2))
      omega
    · have := mem_range.mp hz; omega
  · obtain ⟨⟨a,b⟩, hab, hw⟩ := mem_biUnion.mp hz
    obtain ⟨d, hd, hinner⟩ := mem_biUnion.mp hw
    obtain ⟨i, hi, hwindow⟩ := mem_biUnion.mp hinner
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hwindow
    have ha : a ∈ S := (mem_product.mp hab).1
    obtain ⟨_, _, hle, hr, _⟩ := search_ranges (b := b) ha hd hi
    have hM : (a - b).size ≤ M :=
      hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hr' := hr.trans_le (Nat.pow_le_pow_right (by decide) hM)
    have := mem_range.mp hj
    change root (a - b) (d + 1) (i + 1) + j - T < 2 ^ M * 2
    omega

private lemma windows_mem (hp : 1 < p) (ht : T < p) (hxy : y < x)
    (hx : p ∣ x) (hy : p ∣ y)
    (dx : ∀ i, x / p ^ i % p < T) (dy : ∀ i, y / p ^ i % p < T) :
    p ∈ windows (x - y) T := by
  obtain ⟨c, i, hc, hct, hi, hl, hu⟩ := signed_digits hp ht hxy hx hy dx dy
  obtain ⟨h₁, h₂⟩ := near_root hc (show 0 < i + 1 by omega) hl hu
  cases c with
  | zero => omega
  | succ d =>
    refine mem_biUnion.mpr ⟨d, mem_range.mpr hct, mem_biUnion.mpr ⟨i, mem_range.mpr hi,
      mem_image.mpr ⟨p + T - root (x - y) (d + 1) (i + 1), mem_range.mpr ?_, ?_⟩⟩⟩
    · omega
    · omega

section Recovery

variable {N B : ℕ} {S : Finset ℕ} [hp : Fact p.Prime]
  {F : PowerSeries (ZMod p)} {Q : ℕ → (ZMod p)[X]}

/-- Short truncations need only gcds. There is no sparsity hypothesis. -/
theorem gcd_recovery (hd : p ∣ N) (hB : B < N) (hF : (F - 1).order = 1)
    (h : Cancellation N B S F Q) :
    (proper N (gcds N S)).Nonempty := by
  obtain ⟨a, ha, b, hb, hba, hab, _, _, he⟩ := cancellation_tie (by omega) hF h
  have hpos := Nat.sub_pos_of_lt hba
  have hda : p ∣ a - b := by
    rw [show a - b = height N (Q b) - height N (Q a) by omega]
    exact Nat.dvd_sub (height_dvd hd _) (height_dvd hd _)
  have hg := Nat.gcd_dvd_right N (a - b)
  have hle := Nat.le_of_dvd hpos hg
  have hlt := hp.out.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_right N hpos) (Nat.dvd_gcd hd hda))
  exact ⟨Nat.gcd N (a - b), mem_filter.mpr ⟨mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩,
    rfl⟩, hlt, by omega, Nat.gcd_dvd_left _ _⟩⟩

/-- The actual component prime is among the returned proper divisors, even
if the tied shifts are congruent modulo `N`. No oracle is an input to `recover`. -/
theorem recover_truncated (hd : p ∣ N) (hlt : p < N) (hF : (F - 1).order = 1)
    (h : Cancellation N B S F Q) (hs : ∀ a ∈ S, (Q a).support.card ≤ T) :
    p ∈ recover N S T := by
  have hn := hp.out.pos.trans hlt
  obtain ⟨a, ha, b, hb, hba, _, hqa, hqb, he⟩ := cancellation_tie hn hF h
  refine mem_filter.mpr ⟨?_, hp.out.one_lt, hlt, hd⟩
  apply mem_union.mpr
  by_cases ht : p ≤ T
  · exact Or.inl (mem_union.mpr (Or.inr (mem_range.mpr (Nat.lt_succ_of_le ht))))
  right
  refine mem_biUnion.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
  change p ∈ windows (a - b) T
  rw [show a - b = height N (Q b) - height N (Q a) by omega]
  exact windows_mem hp.out.one_lt (lt_of_not_ge ht) (by omega)
    (height_dvd hd _) (height_dvd hd _) (fun i => (height_digit hn hqb i).trans_le (hs b hb))
    (fun i => (height_digit hn hqa i).trans_le (hs a ha))

/-- Exact identities need only one nonzero polynomial, not a survival bound. -/
theorem recover_exact (hd : p ∣ N) (hlt : p < N) (hF : (F - 1).order = 1)
    (hsum : ∑ a ∈ S, term N F Q a = 0) (hne : ∃ a ∈ S, Q a ≠ 0)
    (hs : ∀ a ∈ S, (Q a).support.card ≤ T) :
    p ∈ recover N S T := by
  obtain ⟨_, h⟩ := exact_cancellation (hp.out.pos.trans hlt) hF hsum hne
  exact recover_truncated hd hlt hF h hs

omit hp in
theorem factor_spec (h : (recover N S T).Nonempty) :
    1 < factor N S T ∧ factor N S T < N ∧ factor N S T ∣ N := by
  have hm : factor N S T ∈ recover N S T := by
    simpa [factor] using (sup_mem_of_nonempty (f := id) h)
  exact (mem_filter.mp hm).2

end Recovery

/-- The premise hides *all* witness data except the shifts and sparsity cap.
A proper prime component suffices, in particular either factor of a semiprime.
The conclusion is about an executable function of the three public inputs. -/
theorem deterministic_recovery {N T : ℕ} {S : Finset ℕ}
    (h : ∃ (p : ℕ) (hp : p.Prime), let _ : Fact p.Prime := ⟨hp⟩
      p ∣ N ∧ p < N ∧
      ∃ (F : PowerSeries (ZMod p)) (Q : ℕ → (ZMod p)[X]),
        (F - 1).order = 1 ∧ (∀ a ∈ S, (Q a).support.card ≤ T) ∧
        ((∃ B, Cancellation N B S F Q) ∨
         ((∑ a ∈ S, term N F Q a) = 0 ∧ ∃ a ∈ S, Q a ≠ 0))) :
    1 < factor N S T ∧ factor N S T < N ∧ factor N S T ∣ N := by
  obtain ⟨p, hp, hd, hlt, F, Q, hf, hs, hc⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  apply factor_spec
  refine ⟨p, ?_⟩
  rcases hc with ⟨B, hb⟩ | ⟨he, hq⟩
  · exact recover_truncated hd hlt hf hb hs
  · exact recover_exact hd hlt hf he hq hs

end Recovery

#print axioms Recovery.multiplicity_digit
#print axioms Recovery.gcd_recovery
#print axioms Recovery.recover_truncated
#print axioms Recovery.recover_exact
#print axioms Recovery.factor_spec
#print axioms Recovery.candidates_card
#print axioms Recovery.root_spec
#print axioms Recovery.comparison_count
#print axioms Recovery.search_ranges
#print axioms Recovery.bisect_step
#print axioms Recovery.candidate_size
#print axioms Recovery.deterministic_recovery
