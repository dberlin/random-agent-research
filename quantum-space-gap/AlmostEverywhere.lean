module
public import Hierarchy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Almost-everywhere overflow on the two-track language (last paragraph of
the proof of Theorem 2), complexity class predicates for worst-case, constant,
and Monte Carlo space, and the necessity direction of the dichotomy. -/

@[expose] public section
namespace QuantumSpaceGap
open TwoTrack MeasureTheory Finset CappedInstrument
noncomputable section

namespace WorkMachine

/-- The machine accepts within `K` steps. -/
def acceptedBy {α : Type} [Fintype α] (M : WorkMachine α) (w : List α) (K : ℕ) :
    Set (ℕ → Option (Fin M.outcomes)) :=
  ⋃ t ∈ Finset.range (K + 1), M.oEvent w (fun z => z.control.accepting = true) t

/-- Accepting within `K` steps on runs using at most `S` work cells has
probability at most `M.acceptWithin w S K`. -/
theorem outcomeLaw_acceptedBy_inter_space_le {α : Type} [Fintype α] (M : WorkMachine α)
    (w : List α) (S K : ℕ) :
    M.outcomeLaw w (M.acceptedBy w K ∩ {ω | M.space w ω ≤ S}) ≤
      ENNReal.ofReal (M.acceptWithin w S K) := by
  classical
  have sub : M.acceptedBy w K ∩ {ω | M.space w ω ≤ S} ⊆
      ⋃ t ∈ Finset.range (K + 1),
        M.oEvent w (fun z => z.control.accepting = true ∧ z.peak ≤ S) t := by
    rintro ω ⟨acc, sp⟩
    simp only [acceptedBy, Set.mem_iUnion] at acc ⊢
    obtain ⟨t, ht, h, eq, hacc⟩ := acc
    refine ⟨t, ht, h, eq, hacc, ?_⟩
    have : ((M.run w t h).peak : ℕ∞) ≤ M.space w ω :=
      le_iSup_of_le t (le_iSup_of_le h (le_iSup_of_le eq le_rfl))
    exact_mod_cast this.trans sp
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [acceptWithin, ENNReal.ofReal_sum_of_nonneg fun t _ => M.acceptMass_nonneg w S t]
  refine Finset.sum_le_sum fun t _ => le_of_eq ?_
  rw [outcomeLaw_oEvent (accept_invariant (M.peak_invariant w S)) t]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun h _ => ?_)
  by_cases c : (M.run w t h).control.accepting = true ∧ (M.run w t h).peak ≤ S <;> simp [c]

/-- On any non-cheap member, an ordinary bounded-error recognizer has
probability at least `1 - 2 * ε - η` of either exceeding cap `S` or not
accepting within `K` steps, even when only accepting runs are counted. -/
theorem overflow_or_slow_of_not_cheap {α : Type} [Fintype α] (M : WorkMachine α) (w : List α)
    (S K : ℕ) {ε η : ℝ} (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η)
    (acc : ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w))
    (not_cheap : ¬ (ε + η ≤ M.acceptWithin w S K)) :
    ENNReal.ofReal (1 - 2 * ε - η) ≤
      M.outcomeLaw w (M.accepted w ∩ ({ω | ¬ M.space w ω ≤ S} ∪ (M.acceptedBy w K)ᶜ)) := by
  have hlt : M.acceptWithin w S K ≤ ε + η := le_of_not_ge not_cheap
  have good : M.outcomeLaw w (M.acceptedBy w K ∩ {ω | M.space w ω ≤ S}) ≤
      ENNReal.ofReal (ε + η) :=
    (M.outcomeLaw_acceptedBy_inter_space_le w S K).trans (ENNReal.ofReal_le_ofReal hlt)
  have cover : M.accepted w ⊆
      (M.acceptedBy w K ∩ {ω | M.space w ω ≤ S}) ∪
      (M.accepted w ∩ ({ω | ¬ M.space w ω ≤ S} ∪ (M.acceptedBy w K)ᶜ)) := by
    intro ω hω
    by_cases h1 : ω ∈ M.acceptedBy w K
    · by_cases h2 : M.space w ω ≤ S
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨hω, Or.inl h2⟩
    · exact Or.inr ⟨hω, Or.inr h1⟩
  have total := acc.trans ((measure_mono cover).trans (measure_union_le _ _))
  have eq_sub : 1 - 2 * ε - η = (1 - ε) - (ε + η) := by ring
  rw [eq_sub, ENNReal.ofReal_sub _ (by linarith)]
  exact tsub_le_iff_left.mpr (total.trans (add_le_add good le_rfl))

private theorem two_mul_log_log_le_log (n : ℕ) :
    2 * Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := by
  by_cases z : Nat.log 2 n = 0
  · simp [z]
  · have a : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.pow_log_le_self 2 z
    have b2 : ∀ x : ℕ, 2 * x ≤ 2 ^ x := by
      intro x
      induction x with
      | zero => simp
      | succ x ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := x); omega
    exact (b2 _).trans a

private theorem log_log_ge_of_pow {n m : ℕ} (h : 2 ^ (2 ^ m) ≤ n) :
    m ≤ Nat.log 2 (Nat.log 2 n) := by
  have h1 : 2 ^ m ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h
  exact Nat.le_log_of_pow_le (by norm_num) h1

open Classical in
/-- **Almost-everywhere overflow** (last paragraph of the proof of Theorem 2).
For a sufficiently small constant `a > 0`, cap `S = ⌊a * s(n)⌋`, any polynomial
step bound `K(n) ≤ n ^ k + k`, and `η = 1 / n`, at every sufficiently large
length `n` and on every valid ruler upper track `u` of length `n`:
1. the fraction of cheap diagonal inputs (accepted within `K(n)` steps and `S`
   cells with probability at least `ε + 1 / n`) is at most `2 ^ (-h / 2)`;
2. on every non-cheap diagonal input, an ordinary bounded-error recognizer has
   probability at least `1 - 2 * ε - 1 / n` of either exceeding cap `S` or not
   accepting within `K(n)` steps (even counting only accepting runs). -/
theorem almost_everywhere_overflow (s : ℕ → ℕ) (C : ℕ) (hC : 1 ≤ C)
    {n₁ : ℕ} (low : ∀ n ≥ n₁, 2 * Nat.log 2 (Nat.log 2 n) ≤ C * s n)
    {b : ℕ} (up : ∀ n, s n ≤ b * (Nat.log 2 n + 1))
    (M : WorkMachine Sym) {ε : ℝ} (hε0 : 0 ≤ ε)
    (K : ℕ → ℕ) (k : ℕ) (hKpos : ∀ n, 1 ≤ K n) (hKpoly : ∀ n, K n ≤ n ^ k + k)
    (member : ∀ w ∈ Lang s C, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w))
    (nonmember : ∀ w, w ∉ Lang s C → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : List Ruler.Symbol,
      Ruler.Valid u → u.length = n →
      let h := 2 ^ (ell s C n - 1)
      let S := Nat.floor (a * (s n : ℝ))
      let Cheap : (Fin h → Bool) → Prop :=
        fun x => ε + 1 / (n : ℝ) ≤ M.acceptWithin (pre u h x ++ suf u h x) S (K n)
      (Fintype.card {x : Fin h → Bool // Cheap x} : ℝ) / (2 ^ h : ℝ) ≤ (2 : ℝ) ^ (-(h : ℝ) / 2) ∧
      ∀ x : Fin h → Bool, ¬ Cheap x →
        let w := pre u h x ++ suf u h x
        ENNReal.ofReal (1 - 2 * ε - 1 / (n : ℝ)) ≤
          M.outcomeLaw w (M.accepted w ∩ ({ω | ¬ M.space w ω ≤ S} ∪ (M.acceptedBy w (K n))ᶜ)) := by
  let D : ℕ := 8 * (M.rate + 1) * (b + 1)
  have hDpos : 0 < D := by positivity
  let a : ℝ := 1 / (D : ℝ)
  have ha : 0 < a := by positivity
  let Mconst : ℕ := k + 2 * M.rate + 10
  let m₀ : ℕ := max (C * D) (1 + 2 * Mconst)
  let n₀ : ℕ := max (max n₁ (max 3 (k + 1))) (2 ^ (2 ^ m₀))
  refine ⟨a, ha, n₀, fun n hn u valid ulen => ?_⟩
  have hn1 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn3 : 3 ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hnk : k + 1 ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hnpow : 2 ^ (2 ^ m₀) ≤ n := (le_max_right _ _).trans hn
  have hm₀ : m₀ ≤ Nat.log 2 (Nat.log 2 n) := log_log_ge_of_pow hnpow
  have hCD : C * D ≤ Nat.log 2 (Nat.log 2 n) := (le_max_left _ _).trans hm₀
  have hMc : 1 + 2 * Mconst ≤ Nat.log 2 (Nat.log 2 n) := (le_max_right _ _).trans hm₀
  have lowe : 2 * Nat.log 2 (Nat.log 2 n) ≤ C * s n := low n hn1
  have ell_ge : 2 * Nat.log 2 (Nat.log 2 n) ≤ ell s C n := by
    rw [ell]
    exact le_min (two_mul_log_log_le_log n) lowe
  have ell_pos : 1 ≤ ell s C n := by omega
  set h := 2 ^ (ell s C n - 1) with hh
  set S := Nat.floor (a * (s n : ℝ)) with hSdef
  set Cheap : (Fin h → Bool) → Prop :=
    fun x => ε + 1 / (n : ℝ) ≤ M.acceptWithin (pre u h x ++ suf u h x) S (K n) with hCheap
  have two_h : 2 * h = 2 ^ ell s C n := by
    rw [hh, ← pow_succ']
    congr 1
    omega
  have le_n : 2 * h ≤ u.length := by
    rw [two_h, ulen]
    exact (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have iff (x y : Fin h → Bool) : pre u h x ++ suf u h y ∈ Lang s C ↔ x = y :=
    mem_iff s C valid le_n (by rw [two_h, ulen]) x y
  -- 1 ≤ S because s n ≥ D
  have hs_ge_D : D ≤ s n := by
    have : C * D ≤ C * s n := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hS : 1 ≤ S := by
    rw [hSdef, Nat.one_le_floor_iff]
    have : (D : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hs_ge_D
    have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    rw [show a * (s n : ℝ) = (s n : ℝ) / (D : ℝ) by simp [a, div_eq_mul_inv, mul_comm]]
    exact (one_le_div hDr).mpr this
  -- Upper bound on S in terms of ell
  have hDS_le_s : D * S ≤ s n := by
    have hfloor : (S : ℝ) ≤ a * (s n : ℝ) := Nat.floor_le (by positivity)
    have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    have hmul : (D : ℝ) * (S : ℝ) ≤ (s n : ℝ) := by
      calc (D : ℝ) * (S : ℝ) ≤ (D : ℝ) * (a * (s n : ℝ)) :=
            mul_le_mul_of_nonneg_left hfloor hDr.le
        _ = (s n : ℝ) := by
            show (D : ℝ) * ((1 / (D : ℝ)) * (s n : ℝ)) = (s n : ℝ)
            field_simp
    exact_mod_cast hmul
  have s_le : s n ≤ (b + 1) * (ell s C n + 1) := by
    rcases le_total (Nat.log 2 n) (C * s n) with c | c
    · rw [ell, min_eq_left c]
      exact (up n).trans (Nat.mul_le_mul_right _ (by omega))
    · rw [ell, min_eq_right c]
      calc s n ≤ C * s n := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (b + 1) * (C * s n + 1) := by nlinarith
  have h8rS : 8 * M.rate * S ≤ ell s C n + 1 := by
    have h1 : 8 * (M.rate + 1) * (b + 1) * S ≤ (b + 1) * (ell s C n + 1) :=
      hDS_le_s.trans s_le
    have h2 : (b + 1) * (8 * (M.rate + 1) * S) ≤ (b + 1) * (ell s C n + 1) := by linarith
    have h3 : 8 * (M.rate + 1) * S ≤ ell s C n + 1 :=
      Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos b)
    nlinarith
  -- Part 1: fraction of cheap inputs ≤ 2 ^ (-h / 2)
  refine ⟨?_, ?_⟩
  · have hη : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hcut := M.cut_bound (ι := {x : Fin h → Bool // Cheap x}) S hS
      (fun x => pre u h x.1) (fun x => suf u h x.1) (hKpos n) hη
      (fun x => x.2)
      (fun x y ne T' => by
        have hne : x.1 ≠ y.1 := fun hxy => ne (Subtype.ext hxy)
        have hnon := nonmember _ (mt (iff x.1 y.1).mp hne)
        have le := (M.acceptBy_le_accepted (pre u h x.1 ++ suf u h y.1) T').trans hnon
        rcases ENNReal.ofReal_le_ofReal_iff'.mp le with h1 | h2
        · exact h1
        · exact h2.trans hε0)
    rw [CappedInstrument.finrank_boundary] at hcut
    -- Bound 1 + 2 * K n / (1 / n) ≤ 2 ^ ((k + 3) * (Nat.log 2 n + 1))
    have hKn_nat : 1 + 2 * K n * n ≤ n ^ (k + 3) := by
      have hk_le : k ≤ n ^ k := by
        cases k with
        | zero => simp
        | succ k' =>
          calc k' + 1 ≤ n := by omega
            _ = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ (k' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hK2 : K n ≤ 2 * n ^ k := by
        have := hKpoly n
        omega
      have h1_le : 1 ≤ n ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h5 : 5 ≤ n ^ 2 := by nlinarith
      calc 1 + 2 * K n * n ≤ 1 + 2 * (2 * n ^ k) * n := by nlinarith
        _ = 1 + 4 * n ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ 5 * n ^ (k + 1) := by omega
        _ ≤ n ^ 2 * n ^ (k + 1) := Nat.mul_le_mul_right _ h5
        _ = n ^ (k + 3) := by rw [← pow_add]; congr 1; omega
    have hbase_le : 1 + 2 * (K n : ℝ) / (1 / (n : ℝ)) ≤
        (2 : ℝ) ^ ((k + 3) * (Nat.log 2 n + 1)) := by
      have eq_div : 1 + 2 * (K n : ℝ) / (1 / (n : ℝ)) = ((1 + 2 * K n * n : ℕ) : ℝ) := by
        push_cast
        simp only [one_div, div_inv_eq_mul]
      rw [eq_div]
      have hlog : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
      have hnat : 1 + 2 * K n * n ≤ 2 ^ ((k + 3) * (Nat.log 2 n + 1)) := by
        calc 1 + 2 * K n * n ≤ n ^ (k + 3) := hKn_nat
          _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (k + 3) := Nat.pow_le_pow_left hlog _
          _ = 2 ^ ((k + 3) * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
      exact_mod_cast hnat
    have hbase_ge_one : (1 : ℝ) ≤ 1 + 2 * (K n : ℝ) / (1 / (n : ℝ)) := by
      have : (0 : ℝ) ≤ 2 * (K n : ℝ) / (1 / (n : ℝ)) := by positivity
      linarith
    -- Exponent bound: (k + 3) * (Nat.log 2 n + 1) * 2 ^ B ≤ h / 2
    set B := 2 * (M.rate * (S + 1) + 2) with hBdef
    have hexp_dim : (2 * M.d S * M.q S ^ 2 + 2) ^ 2 ≤ 2 ^ B :=
      M.boundary_dimension_bound S hS
    have hexp_total : 2 * ((k + 3) * (Nat.log 2 n + 1) * 2 ^ B) ≤ h := by
      have ha1 : k + 3 ≤ 2 ^ (k + 3) := Nat.lt_two_pow_self.le
      have hb1 : Nat.log 2 n + 1 ≤ 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
        Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Nat.log 2 n)
      have hprod : 2 * ((k + 3) * (Nat.log 2 n + 1) * 2 ^ B) ≤
          2 ^ (1 + (k + 3) + (Nat.log 2 (Nat.log 2 n) + 1) + B) := by
        calc 2 * ((k + 3) * (Nat.log 2 n + 1) * 2 ^ B)
            ≤ 2 ^ 1 * (2 ^ (k + 3) * 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) * 2 ^ B) := by
              rw [pow_one]
              exact Nat.mul_le_mul_left 2
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha1 hb1))
          _ = 2 ^ (1 + (k + 3) + (Nat.log 2 (Nat.log 2 n) + 1) + B) := by
              simp only [← pow_add]; congr 1; omega
      refine hprod.trans ?_
      rw [hh]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      -- Need: 1 + (k + 3) + (Nat.log 2 (Nat.log 2 n) + 1) + 2 * (M.rate * (S + 1) + 2) ≤ ell - 1
      have hB_eq : B = 2 * (M.rate * S) + 2 * M.rate + 4 := by rw [hBdef]; ring
      have h4 : 4 * (2 * (M.rate * S)) ≤ ell s C n + 1 := by linarith
      have hMc' : 1 + 2 * (k + 2 * M.rate + 10) ≤ Nat.log 2 (Nat.log 2 n) := hMc
      rw [hB_eq]
      omega
    have hcard_le : (Fintype.card {x : Fin h → Bool // Cheap x} : ℝ) ≤
        (2 : ℝ) ^ ((h : ℝ) / 2) := by
      calc (Fintype.card {x : Fin h → Bool // Cheap x} : ℝ)
          ≤ (1 + 2 * (K n : ℝ) / (1 / (n : ℝ))) ^ ((2 * M.d S * M.q S ^ 2 + 2) ^ 2) := hcut
        _ ≤ (1 + 2 * (K n : ℝ) / (1 / (n : ℝ))) ^ (2 ^ B) :=
            pow_le_pow_right₀ hbase_ge_one hexp_dim
        _ ≤ ((2 : ℝ) ^ ((k + 3) * (Nat.log 2 n + 1))) ^ (2 ^ B) :=
            pow_le_pow_left₀ (by linarith) hbase_le _
        _ = (2 : ℝ) ^ ((k + 3) * (Nat.log 2 n + 1) * 2 ^ B) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ ((((k + 3) * (Nat.log 2 n + 1) * 2 ^ B : ℕ) : ℝ)) :=
            (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ ((h : ℝ) / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have : (2 : ℝ) * (((k + 3) * (Nat.log 2 n + 1) * 2 ^ B : ℕ) : ℝ) ≤ (h : ℝ) := by
              exact_mod_cast hexp_total
            linarith
    have h2h_pos : (0 : ℝ) < (2 ^ h : ℝ) := by positivity
    rw [div_le_iff₀ h2h_pos]
    calc (Fintype.card {x : Fin h → Bool // Cheap x} : ℝ)
        ≤ (2 : ℝ) ^ ((h : ℝ) / 2) := hcard_le
      _ = (2 : ℝ) ^ (-(h : ℝ) / 2) * (2 ^ h : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
  -- Part 2: on every non-cheap diagonal input, overflow or slow acceptance has probability ≥ 1 - 2ε - 1/n
  · intro x hnc
    exact M.overflow_or_slow_of_not_cheap (pre u h x ++ suf u h x) S (K n)
      hε0 (by positivity) (member _ ((iff x x).mpr rfl)) hnc

end WorkMachine

/-! ## Complexity class predicates -/

/-- Bounded-error expected-polynomial-time recognition in worst-case `O(s)` space. -/
def InWorstSpace {α : Type} [Fintype α] (s : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∃ (M : WorkMachine α) (ε : ℝ) (k A B : ℕ),
    0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w ∈ L, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w)) ∧
    (∀ w, w ∉ L → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) ∧
    (∀ w, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) ∧
    (∀ n, M.worstCaseSpace n ≤ (A * s n + B : ℕ))

/-- Bounded-error expected-polynomial-time recognition in constant worst-case space. -/
def InConstSpace {α : Type} [Fintype α] (L : Set (List α)) : Prop :=
  ∃ (M : WorkMachine α) (ε : ℝ) (k S : ℕ),
    0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w ∈ L, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w)) ∧
    (∀ w, w ∉ L → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) ∧
    (∀ w, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) ∧
    (∀ n, M.worstCaseSpace n ≤ S)

/-- Bounded-error expected-polynomial-time recognition in Monte Carlo `O(s)` space. -/
def InMonteCarloSpace {α : Type} [Fintype α] (s : ℕ → ℕ) (L : Set (List α)) : Prop :=
  ∃ (M : WorkMachine α) (ε : ℝ) (k A B : ℕ),
    0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w ∈ L, ENNReal.ofReal (1 - ε) ≤
      M.outcomeLaw w (M.accepted w ∩ {ω | M.space w ω ≤ (A * s w.length + B : ℕ)})) ∧
    (∀ w, w ∉ L → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) ∧
    (∀ w, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k))

/-- Constant-space languages lie in worst-case `O(s)` space for every budget `s`. -/
theorem inConstSpace_subset_inWorstSpace {α : Type} [Fintype α] (s : ℕ → ℕ)
    {L : Set (List α)} (h : InConstSpace L) : InWorstSpace s L := by
  obtain ⟨M, ε, k, S, hε0, hε, hmem, hnon, htime, hS⟩ := h
  exact ⟨M, ε, k, 0, S, hε0, hε, hmem, hnon, htime, fun n => by simpa using hS n⟩

/-- Constant space coincides with worst-case `O(1)` space. -/
theorem inConstSpace_iff_inWorstSpace_one {α : Type} [Fintype α] {L : Set (List α)} :
    InConstSpace L ↔ InWorstSpace (fun _ => 1) L := by
  constructor
  · exact inConstSpace_subset_inWorstSpace (fun _ => 1)
  · rintro ⟨M, ε, k, A, B, hε0, hε, hmem, hnon, htime, hbudget⟩
    exact ⟨M, ε, k, A + B, hε0, hε, hmem, hnon, htime, fun n => by simpa using hbudget n⟩

/-- Every worst-case `O(s)`-space language is also in Monte Carlo `O(s)` space. -/
theorem inWorstSpace_subset_inMonteCarloSpace {α : Type} [Fintype α] {s : ℕ → ℕ}
    {L : Set (List α)} (h : InWorstSpace s L) : InMonteCarloSpace s L := by
  obtain ⟨M, ε, k, A, B, hε0, hε, hmem, hnon, htime, hbudget⟩ := h
  refine ⟨M, ε, k, A, B, hε0, hε, fun w hw => ?_, hnon, htime⟩
  have hess : essSup (M.space w) (M.outcomeLaw w) ≤ (A * s w.length + B : ℕ) := by
    have h1 : essSup (M.space w) (M.outcomeLaw w) ≤ M.worstCaseSpace w.length :=
      le_iSup_of_le w (le_iSup_of_le (rfl : w.length = w.length) le_rfl)
    exact h1.trans (hbudget w.length)
  have hnull : M.outcomeLaw w {ω | ¬ M.space w ω ≤ (A * s w.length + B : ℕ)} = 0 := by
    have h1 : M.outcomeLaw w {ω | ¬ M.space w ω ≤ essSup (M.space w) (M.outcomeLaw w)} = 0 :=
      ae_iff.mp ae_le_essSup
    refine measure_mono_null (fun ω hω => fun hle => hω (hle.trans hess)) h1
  have cover : M.accepted w ⊆
      (M.accepted w ∩ {ω | M.space w ω ≤ (A * s w.length + B : ℕ)}) ∪
      {ω | ¬ M.space w ω ≤ (A * s w.length + B : ℕ)} := by
    intro ω hω
    by_cases hle : M.space w ω ≤ (A * s w.length + B : ℕ)
    · exact Or.inl ⟨hω, hle⟩
    · exact Or.inr hle
  calc ENNReal.ofReal (1 - ε)
      ≤ M.outcomeLaw w (M.accepted w) := hmem w hw
    _ ≤ M.outcomeLaw w (M.accepted w ∩ {ω | M.space w ω ≤ (A * s w.length + B : ℕ)}) +
        M.outcomeLaw w {ω | ¬ M.space w ω ≤ (A * s w.length + B : ℕ)} :=
        (measure_mono cover).trans (measure_union_le _ _)
    _ = M.outcomeLaw w (M.accepted w ∩ {ω | M.space w ω ≤ (A * s w.length + B : ℕ)}) := by
        rw [hnull, add_zero]

/-! ## Dichotomy necessity -/

/-- **Dichotomy necessity.** If `s` is nondecreasing and not `Ω(log log n)`,
then every language recognizable in worst-case `O(s)` space (with bounded error
and expected polynomial time) is already recognizable in constant space. -/
theorem dichotomy_necessity {α : Type} [Fintype α] {s : ℕ → ℕ} (mono : Monotone s)
    (small : ¬ ∃ c n₀, ∀ n ≥ n₀, Nat.log 2 (Nat.log 2 n) ≤ c * s n)
    {L : Set (List α)} (hL : InWorstSpace s L) : InConstSpace L := by
  obtain ⟨M, ε, k, A, B, hε0, hε, hmem, hnon, htime, hbudget⟩ := hL
  push Not at small
  have safe_of_le (w : List α) (S : ℕ) (hS : 1 ≤ S) (le : M.worstCaseSpace w.length ≤ S) :
      M.Safe S w := by
    rw [M.safe_iff_histories w hS]
    intro t h nz
    have hk : (M.run w t h).peak ∈ M.historyPeaks w := ⟨t, h, nz, rfl⟩
    have hpk : ((M.run w t h).peak : ℕ∞) ≤ M.worstCaseSpace w.length := by
      simp only [WorkMachine.worstCaseSpace, WorkMachine.essSup_space]
      exact le_iSup_of_le w (le_iSup_of_le rfl (le_iSup₂_of_le _ hk le_rfl))
    exact Nat.cast_le.mp (hpk.trans le)
  obtain ⟨S, hS, hsafe⟩ := M.collapse mono A B (fun w S hS le =>
    safe_of_le w S hS ((hbudget w.length).trans (Nat.cast_le.mpr le))) (fun L _ N => small L N)
  refine ⟨M, ε, k, S, hε0, hε, hmem, hnon, htime, fun n => ?_⟩
  simp only [WorkMachine.worstCaseSpace, WorkMachine.essSup_space]
  refine iSup_le fun w => iSup_le fun _ => iSup_le fun m => iSup_le fun hm => ?_
  obtain ⟨t, h, nz, rfl⟩ := hm
  exact Nat.cast_le.mpr ((M.safe_iff_histories w hS).mp (hsafe w) t h nz)

end
end QuantumSpaceGap
