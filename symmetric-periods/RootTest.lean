module

public import Window
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

namespace SymmetricPeriods
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

def shift : Module.End K (ℕ → K) where
  toFun f i := f (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shift_pow (q : ℕ) (f : ℕ → K) (i : ℕ) :
    (shift ^ q : Module.End K (ℕ → K)) f i = f (i + q) := by
  induction q generalizing i with
  | zero => rfl
  | succ q ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (ih (i+1)).trans (congrArg f (by omega))

/-- A test on the finite prefix of weights `0,…,m`. -/
def Detects (f : ℕ → K) (m q r : ℕ) : Prop :=
  ∃ i, i + q*r ≤ m ∧ aeval shift ((X^q-1)^r : K[X]) f i ≠ 0

theorem detects_power (f : ℕ → K) (m q p j : ℕ) [Fact p.Prime] [CharP K p] :
    Detects f m q (p^j) ↔ ∃ i, i + q*p^j ≤ m ∧ f (i+q*p^j) ≠ f i := by
  unfold Detects
  rw [sub_pow_char_pow (X^q : K[X]) 1 j, one_pow, ← pow_mul, map_sub, map_pow,
    aeval_X, map_one]
  simp only [LinearMap.sub_apply, Pi.sub_apply, shift_pow, one_apply_eq_self, sub_ne_zero]

omit [Field K] in
private theorem repeat_period {f : ℕ → K} {p : ℕ} (per : ∀ i, f (i+p) = f i)
    (n i : ℕ) : f (i+n*p) = f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]

/-- On a finite orbit in characteristic zero a nonzero difference cannot
    be shift invariant: iterating it around the orbit would give nonzero drift. -/
private theorem drift [CharZero K] {f : ℕ → K} {p q : ℕ} (hp : 0 < p)
    (per : ∀ i, f (i+p) = f i) (change : ∃ i, f (i+q) ≠ f i) :
    ∃ i, f (i+q+q) - f (i+q) ≠ f (i+q) - f i := by
  by_contra! same
  obtain ⟨i, ne⟩ := change
  let c := f (i+q) - f i
  have run (n : ℕ) : f (i+n*q) = f i + n*c ∧ f (i+n*q+q) - f (i+n*q) = c := by
    induction n with
    | zero => simp [c]
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, same]
      refine ⟨?_, ih.2⟩
      rw [sub_eq_iff_eq_add.mp ih.2, ih.1, Nat.cast_succ]; ring
  have eq := (run p).1
  rw [Nat.mul_comm p q, repeat_period per, eq_comm, add_eq_left] at eq
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (sub_ne_zero.mpr ne)) eq

/-- Every order detects a moving orbit, provided a full period of starts
    fits after taking the differences. The period need not be prime. -/
theorem detects_orbit [CharZero K] {f : ℕ → K} {m p q r : ℕ} (hp : 0 < p)
    (per : ∀ i, f (i+p) = f i) (change : ∃ i, f (i+q) ≠ f i)
    (fit : q*r+(p-1) ≤ m) : Detects f m q r := by
  induction r generalizing f m with
  | zero =>
    obtain ⟨i, ne⟩ := change
    have live : ∃ j, f j ≠ 0 := by
      by_cases h : f i = 0
      · exact ⟨i+q, by rwa [← h]⟩
      exact ⟨i, h⟩
    obtain ⟨j, hj⟩ := live
    have rem := repeat_period per (j/p) (j%p)
    rw [Nat.mul_comm (j/p), Nat.mod_add_div] at rem
    refine ⟨j%p, by have := Nat.mod_lt j hp; omega, ?_⟩
    rw [pow_zero, map_one, one_apply_eq_self, ← rem]
    exact hj
  | succ r ih =>
    let g := fun i => f (i+q) - f i
    have gp (i) : g (i+p) = g i := by
      unfold g; rw [show i+p+q = i+q+p by omega, per, per]
    rw [Nat.mul_succ] at fit
    obtain ⟨i, hi, nz⟩ := ih (m := m-q) gp (drift hp per change) (by omega)
    have eq : aeval shift (X^q-1 : K[X]) f = g := by
      funext n
      rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, shift_pow]
      rfl
    refine ⟨i, ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · rwa [pow_succ, map_mul, mul_apply_eq_comp, eq]

private def symbol (l : List K) : K[X] := (l.map fun a => X - C a).prod

private lemma action (l : List K) (f : ℕ → K) :
    contract l f = aeval shift (symbol l) f := by
  induction l generalizing f with
  | nil => simp [symbol, contract]
  | cons a l ih =>
    have eq : symbol (a :: l) = symbol l * (X - C a) := by
      simp [symbol, mul_comm]
    rw [contract, ih, eq, map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C]
    rfl

private def rounds (s : Finset K) (r : ℕ) : List K := (List.replicate r s.toList).flatten

private lemma full (s : Finset K) (r : ℕ) :
    symbol (rounds s r) = (∏ a ∈ s, (X - C a)) ^ r := by
  induction r with
  | zero => simp [symbol, rounds]
  | succ r ih =>
    rw [pow_succ', ← ih]
    simp only [symbol, rounds, List.replicate_succ, List.flatten_cons, List.map_append,
      List.prod_append, Finset.prod_map_toList]

omit [Field K] in
private lemma length_rounds (s : Finset K) (r : ℕ) :
    (rounds s r).length = s.card * r := by
  induction r with
  | zero => simp [rounds]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm (s.card * r), ← ih]
    simp only [rounds, List.replicate_succ, List.flatten_cons, List.length_append,
      Finset.length_toList]

variable [DecidableEq K]

omit [Field K] in
private lemma count_rounds (s : Finset K) (r : ℕ) (b : K) :
    (rounds s r).count b = if b ∈ s then r else 0 := by
  have single : s.toList.count b = if b ∈ s then 1 else 0 := by
    split
    · exact List.count_eq_one_of_mem s.nodup_toList (by simpa)
    · exact List.count_eq_zero.mpr (by simpa)
  induction r with
  | zero => simp [rounds]
  | succ r ih =>
    rw [show rounds s (r+1) = s.toList ++ rounds s r by simp [rounds, List.replicate_succ],
      List.count_append, single, ih]
    split <;> omega

/-- Full rounds annihilate any periodic table, without a digit expansion. -/
theorem annihilator {q p : ℕ} [Fact p.Prime] [CharP K p] {ζ : K}
    (root : IsPrimitiveRoot ζ q) (pos : 0 < q) (b : ℕ)
    (f : ℕ → K) (period : ∀ n, f (n + q*p^b) = f n) :
    ∃ l : List K, l.length = q*p^b ∧ (∀ a ∈ l, a ^ q = 1) ∧ contract l f = 0 := by
  let s := nthRootsFinset q (1 : K)
  refine ⟨rounds s (p^b), ?_, ?_, ?_⟩
  · rw [length_rounds, show s.card = q from root.card_nthRootsFinset]
  · intro a ha
    have h := List.count_pos_iff.mpr ha
    rw [count_rounds] at h
    exact (mem_nthRootsFinset pos _).mp (by by_contra bad; simp [bad] at h : a ∈ s)
  · rw [action, full, ← X_pow_sub_one_eq_prod pos root,
      sub_pow_char_pow (X^q : K[X]) 1 b, one_pow, ← pow_mul, map_sub, map_pow,
      aeval_X, map_one]
    funext i
    simp only [LinearMap.sub_apply, Pi.sub_apply, shift_pow, one_apply_eq_self,
      period, sub_self, Pi.zero_apply]

/-- The chosen root occurs `r` times, all others `h` times. Both the
    polynomial test and the list witness use only fitting starts. -/
theorem root_test {q r h m : ℕ} {ζ : K} (root : IsPrimitiveRoot ζ q) (pos : 0 < q)
    (hr : r ≤ h) (fit : q*h ≤ m) (f : ℕ → K) (test : Detects f m q r) :
    ∃ a ∈ nthRootsFinset q (1 : K), ∃ l : List K,
      l.length = q*r + (q-1)*(h-r) ∧
      (∀ b, l.count b = if b ∈ nthRootsFinset q (1 : K) then (if b = a then r else h) else 0) ∧
      ∃ i, i + l.length ≤ m ∧ contract l f i ≠ 0 := by
  let s := nthRootsFinset q (1 : K)
  have card : s.card = q := root.card_nthRootsFinset
  have budget : q*r + q*(h-r) ≤ m := by rwa [← Nat.mul_add, Nat.add_sub_of_le hr]
  obtain ⟨i, hi, ok⟩ := test
  have eq : contract (rounds s r) f = aeval shift ((X^q-1)^r : K[X]) f := by
    rw [action, full, X_pow_sub_one_eq_prod pos root]
  obtain ⟨a, ha, t, len, count, j, hj, nz⟩ := eliminate s (h-r) (m+1-q*r)
    (contract (rounds s r) f) (Finset.card_pos.mp (by omega)) (by rw [card]; omega)
    ⟨i, by omega, by rwa [eq]⟩
  refine ⟨a, ha, rounds s r ++ t, ?_, ?_, j, ?_, ?_⟩
  · rw [List.length_append, length_rounds, len, card]
  · intro b
    change _ = if b ∈ s then _ else _
    rw [List.count_append, count_rounds, count]
    by_cases hb : b ∈ s
    · by_cases ba : b = a <;> simp [hb, ba, Nat.add_sub_of_le hr]
    · simp [hb]
  · rw [List.length_append, length_rounds, card]; omega
  · rwa [contract_append]

end
end SymmetricPeriods
