import Mathlib
import Rectangle

/-!
# Dense cylinder intersections carry many labels

The number-on-forehead analogue of `rectangle_labels`: a dense intersection of `h` cylinders in
`h` blocks of `k × q` bits carries many labels of the masked generalized inner product.  The proof
is the Babai–Nisan–Szegedy induction on the number of parties, in integer arithmetic.
-/

namespace DepthThree

/-- The masked generalized-inner-product label of `h` parties: for each index `i`, the parity of
the number of live places `j` at which every party has a one. -/
def glabel {h k q : ℕ} (alive : Fin k → Fin q → Bool) (z : Fin h → Fin k → Fin q → Bool) :
    Fin k → Bool :=
  fun i => decide (Odd (Finset.univ.filter (fun j => alive i j = true ∧ ∀ l, z l i j = true)).card)

/-- The number of dead places. -/
def deadCount {k q : ℕ} (alive : Fin k → Fin q → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).card

/-! ### Elementary inequalities -/

/-- Power mean inequality for exponents that are powers of two. -/
lemma pow_sum_le {ι : Type*} (s : Finset ι) (n : ℕ) : ∀ x : ι → ℤ,
    (∑ i ∈ s, x i) ^ 2 ^ n * s.card ≤ (s.card : ℤ) ^ 2 ^ n * ∑ i ∈ s, x i ^ 2 ^ n := by
  induction n with
  | zero => intro x; simp [mul_comm]
  | succ n ih =>
    intro x
    have hc : (0 : ℤ) ≤ s.card := Nat.cast_nonneg _
    have h1 : (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 := ih (fun i => x i ^ 2)
    have e1 : ∀ y : ℤ, y ^ 2 ^ (n + 1) = (y ^ 2) ^ 2 ^ n := by
      intro y; rw [← pow_mul, pow_succ, mul_comm]
    simp only [e1]
    calc ((∑ i ∈ s, x i) ^ 2) ^ 2 ^ n * s.card
        ≤ ((s.card : ℤ) * ∑ i ∈ s, x i ^ 2) ^ 2 ^ n * s.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h1 _) hc
      _ = (s.card : ℤ) ^ 2 ^ n * ((∑ i ∈ s, x i ^ 2) ^ 2 ^ n * s.card) := by rw [mul_pow]; ring
      _ ≤ (s.card : ℤ) ^ 2 ^ n * ((s.card : ℤ) ^ 2 ^ n * ∑ i ∈ s, (x i ^ 2) ^ 2 ^ n) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hc _)
      _ = ((s.card : ℤ) ^ 2) ^ 2 ^ n * ∑ i ∈ s, (x i ^ 2) ^ 2 ^ n := by
          rw [← mul_assoc, ← mul_pow, ← sq]

lemma weight_arith (t Z' x : ℤ) (n c1 c2 : ℕ) (h : t * (2 ^ n) ^ c1 ≤ Z' * x ^ c1) :
    t * (2 ^ (n + 1)) ^ (c1 + c2) ≤ Z' * ((2 * x) ^ c1 * (2 * 2 ^ n) ^ c2) := by
  have h2 : (0 : ℤ) ≤ 2 ^ c1 * (2 * 2 ^ n) ^ c2 := by positivity
  calc t * (2 ^ (n + 1)) ^ (c1 + c2)
      = (t * (2 ^ n) ^ c1) * (2 ^ c1 * (2 * 2 ^ n) ^ c2) := by
        rw [pow_succ, pow_add, mul_pow]; ring
    _ ≤ (Z' * x ^ c1) * (2 ^ c1 * (2 * 2 ^ n) ^ c2) := mul_le_mul_of_nonneg_right h h2
    _ = Z' * ((2 * x) ^ c1 * (2 * 2 ^ n) ^ c2) := by rw [mul_pow 2 x c1]; ring

lemma step_arith (S A B Z c d : ℤ) (n : ℕ) (hZ : 0 < Z) (hc : 0 ≤ c)
    (h1 : S ^ 2 ≤ Z ^ (n + 1) * A)
    (h2 : A ^ 2 ^ n * Z ^ 2 ≤ (Z ^ 2) ^ 2 ^ n * B)
    (h3 : B * c ≤ Z ^ ((n + 1) * 2 ^ n) * (Z ^ 2 * d)) :
    |S| ^ 2 ^ (n + 1) * c ≤ Z ^ ((n + 1 + 1) * 2 ^ (n + 1)) * d := by
  have hpow : |S| ^ 2 ^ (n + 1) = (S ^ 2) ^ 2 ^ n := by
    rw [pow_succ 2 n, mul_comm, pow_mul, sq_abs]
  have h4 : (S ^ 2) ^ 2 ^ n ≤ (Z ^ (n + 1) * A) ^ 2 ^ n := pow_le_pow_left₀ (sq_nonneg S) h1 _
  have hZ2 : (0 : ℤ) < Z ^ 2 := by positivity
  have hZa : (0 : ℤ) ≤ (Z ^ (n + 1)) ^ 2 ^ n := pow_nonneg (pow_nonneg hZ.le _) _
  have hZb : (0 : ℤ) ≤ (Z ^ 2) ^ 2 ^ n := pow_nonneg hZ2.le _
  have key : |S| ^ 2 ^ (n + 1) * c * Z ^ 2 ≤ Z ^ ((n + 1 + 1) * 2 ^ (n + 1)) * d * Z ^ 2 := by
    calc |S| ^ 2 ^ (n + 1) * c * Z ^ 2 = (S ^ 2) ^ 2 ^ n * (c * Z ^ 2) := by rw [hpow]; ring
      _ ≤ (Z ^ (n + 1) * A) ^ 2 ^ n * (c * Z ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (mul_nonneg hc hZ2.le)
      _ = (Z ^ (n + 1)) ^ 2 ^ n * c * (A ^ 2 ^ n * Z ^ 2) := by rw [mul_pow]; ring
      _ ≤ (Z ^ (n + 1)) ^ 2 ^ n * c * ((Z ^ 2) ^ 2 ^ n * B) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hZa hc)
      _ = (Z ^ (n + 1)) ^ 2 ^ n * (Z ^ 2) ^ 2 ^ n * (B * c) := by ring
      _ ≤ (Z ^ (n + 1)) ^ 2 ^ n * (Z ^ 2) ^ 2 ^ n * (Z ^ ((n + 1) * 2 ^ n) * (Z ^ 2 * d)) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hZa hZb)
      _ = Z ^ ((n + 1 + 1) * 2 ^ (n + 1)) * d * Z ^ 2 := by
          rw [pow_succ 2 n]
          generalize 2 ^ n = N
          ring
  exact le_of_mul_le_mul_right key hZ2

lemma large_arith (t Zf D K Pn N : ℤ) (e μ r : ℕ) (he : e ≠ 0) (hD0 : 0 < D)
    (hK : 0 ≤ K) (hPn : 0 ≤ Pn) (hN : 1 ≤ N) (hZf : 0 ≤ Zf)
    (h1 : t ^ e * N ^ (μ + r) ≤ Zf ^ e * (N - 1) ^ (μ + r))
    (h2 : Zf ≤ D * Pn)
    (h3 : (D * K) ^ e * (N - 1) ^ μ ≤ N ^ μ) :
    t * K ≤ Pn := by
  have hN0 : (0 : ℤ) ≤ N - 1 := by linarith
  have hNpos : (0 : ℤ) < N := by linarith
  have hDK : (0 : ℤ) ≤ (D * K) ^ e := pow_nonneg (mul_nonneg hD0.le hK) _
  have hA : (D * K) ^ e * (N - 1) ^ (μ + r) ≤ N ^ (μ + r) := by
    calc (D * K) ^ e * (N - 1) ^ (μ + r) = ((D * K) ^ e * (N - 1) ^ μ) * (N - 1) ^ r := by
          rw [pow_add]; ring
      _ ≤ N ^ μ * (N - 1) ^ r := mul_le_mul_of_nonneg_right h3 (pow_nonneg hN0 _)
      _ ≤ N ^ μ * N ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0 (by linarith) _) (pow_nonneg hNpos.le _)
      _ = N ^ (μ + r) := by rw [pow_add]
  have hB : (t * (D * K)) ^ e * N ^ (μ + r) ≤ (D * Pn) ^ e * N ^ (μ + r) := by
    calc (t * (D * K)) ^ e * N ^ (μ + r) = (t ^ e * N ^ (μ + r)) * (D * K) ^ e := by
          rw [mul_pow]; ring
      _ ≤ (Zf ^ e * (N - 1) ^ (μ + r)) * (D * K) ^ e := mul_le_mul_of_nonneg_right h1 hDK
      _ = Zf ^ e * ((D * K) ^ e * (N - 1) ^ (μ + r)) := by ring
      _ ≤ Zf ^ e * N ^ (μ + r) := mul_le_mul_of_nonneg_left hA (pow_nonneg hZf _)
      _ ≤ (D * Pn) ^ e * N ^ (μ + r) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZf h2 _) (pow_nonneg hNpos.le _)
  have hC : (t * (D * K)) ^ e ≤ (D * Pn) ^ e := le_of_mul_le_mul_right hB (pow_pos hNpos _)
  have hD' : t * (D * K) ≤ D * Pn := le_of_pow_le_pow_left₀ he (mul_nonneg hD0.le hPn) hC
  have hE : D * (t * K) ≤ D * Pn := by linarith [hD']
  exact le_of_mul_le_mul_left hE hD0

/-! ### The discrepancy of the masked generalized inner product -/

section Discrepancy

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The sign of the generalized inner product of `n` parties restricted to the coordinate set
`M`: the product over `p ∈ M` of `-1` if every party has a one at `p`, and `1` otherwise. -/
def gip {n : ℕ} (M : Finset P) (z : Fin n → P → Bool) : ℤ :=
  ∏ p ∈ M, sgn (decide (∀ l, z l p = true))

omit [Fintype P] [DecidableEq P] in
lemma gip_cons_mul {n : ℕ} (M : Finset P) (a a' : P → Bool) (ω : Fin n → P → Bool) :
    gip M (Fin.cons a ω : Fin (n + 1) → P → Bool) *
        gip M (Fin.cons a' ω : Fin (n + 1) → P → Bool) =
      gip (M.filter (fun p => a p ≠ a' p)) ω := by
  unfold gip
  rw [← Finset.prod_mul_distrib, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  have h : ∀ b : P → Bool,
      (∀ l : Fin (n + 1), (Fin.cons b ω : Fin (n + 1) → P → Bool) l p = true) ↔
        (b p = true ∧ ∀ l, ω l p = true) := by
    intro b
    constructor
    · intro hall
      exact ⟨by simpa using hall 0, fun l => by simpa using hall l.succ⟩
    · rintro ⟨h0, hs⟩ l
      refine Fin.cases ?_ (fun i => ?_) l
      · simpa using h0
      · simpa using hs i
  simp only [h]
  by_cases hω : ∀ l, ω l p = true <;> cases a p <;> cases a' p <;> simp [sgn, hω]

lemma sum_cons {n : ℕ} {β : Type} [Fintype β] (f : (Fin (n + 1) → β) → ℤ) :
    ∑ z, f z = ∑ ω : Fin n → β, ∑ a : β, f (Fin.cons a ω) := by
  have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => β))
    (fun p : β × (Fin n → β) => f (Fin.cons p.1 p.2)) f (fun p => rfl)
  rw [← h, Fintype.sum_prod_type_right]

lemma card_parties (m : ℕ) :
    (Fintype.card (Fin m → P → Bool) : ℤ) = (2 ^ Fintype.card P) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

lemma card_pairs :
    (Fintype.card ((P → Bool) × (P → Bool)) : ℤ) = ((2 : ℤ) ^ Fintype.card P) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, sq]
  norm_cast

/-- One party: the sum of the sign over all inputs. -/
lemma sum_gip_one (M : Finset P) :
    ∑ z : Fin 1 → P → Bool, gip M z = if M = ∅ then 2 ^ Fintype.card P else 0 := by
  have h1 : ∀ z : Fin 1 → P → Bool, gip M z = ∏ p, (if p ∈ M then sgn (z 0 p) else 1) := by
    intro z
    unfold gip
    rw [Fintype.prod_ite_mem]
    apply Finset.prod_congr rfl
    intro p _
    congr 1
    simp [Fin.forall_fin_one]
  simp only [h1]
  have h2 : ∑ z : Fin 1 → P → Bool, ∏ p, (if p ∈ M then sgn (z 0 p) else 1) =
      ∑ a : P → Bool, ∏ p, (if p ∈ M then sgn (a p) else 1) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (P → Bool)) _ _ (fun z => rfl)
  rw [h2, ← Fintype.prod_sum (fun p (b : Bool) => if p ∈ M then sgn b else 1)]
  have h3 : ∀ p, ∑ b : Bool, (if p ∈ M then sgn b else 1) = if p ∈ M then 0 else 2 := by
    intro p
    rw [Fintype.sum_bool]
    by_cases hp : p ∈ M <;> simp [hp, sgn]
  simp only [h3]
  split_ifs with hM
  · subst hM; simp
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hM
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

/-- Summing the weights of all pairs of inputs of one party. -/
lemma sum_weight (M : Finset P) (x y : ℤ) :
    ∑ aa : (P → Bool) × (P → Bool), ∏ p ∈ M, (if aa.1 p ≠ aa.2 p then 2 * x else 2 * y) =
      (2 ^ Fintype.card P) ^ 2 * (x + y) ^ M.card := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ a a' : P → Bool, ∏ p ∈ M, (if a p ≠ a' p then 2 * x else 2 * y) =
      ∏ p, (if p ∈ M then (if a p ≠ a' p then 2 * x else 2 * y) else 1) :=
    fun a a' => (Fintype.prod_ite_mem _ _).symm
  simp only [h1]
  have h2 : ∀ a : P → Bool,
      ∑ a' : P → Bool, ∏ p, (if p ∈ M then (if a p ≠ a' p then 2 * x else 2 * y) else 1) =
        ∏ p, ∑ b' : Bool, (if p ∈ M then (if a p ≠ b' then 2 * x else 2 * y) else 1) := by
    intro a
    rw [Fintype.prod_sum]
  simp only [h2]
  rw [← Fintype.prod_sum (fun p (b : Bool) =>
    ∑ b' : Bool, (if p ∈ M then (if b ≠ b' then 2 * x else 2 * y) else 1))]
  have h3 : ∀ p, ∑ b : Bool, ∑ b' : Bool,
      (if p ∈ M then (if b ≠ b' then 2 * x else 2 * y) else 1) =
        4 * (if p ∈ M then x + y else 1) := by
    intro p
    by_cases hp : p ∈ M
    · simp only [hp, ite_true, Fintype.sum_bool]
      simp
      ring
    · simp only [hp, ite_false, Fintype.sum_bool]
      norm_num
  simp only [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Fintype.prod_ite_mem, Finset.prod_const,
    Finset.card_univ]
  congr 1
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Cauchy–Schwarz over the inputs of the remaining parties, after splitting off one party. -/
lemma cs_step {m : ℕ} (M : Finset P) (φ₀ : (Fin m → P → Bool) → ℤ)
    (ψ : Fin m → (P → Bool) → (Fin m → P → Bool) → ℤ) (hφ₀ : ∀ ω, |φ₀ ω| ≤ 1) :
    (∑ ω, φ₀ ω * ∑ a : P → Bool,
        (∏ l, ψ l a ω) * gip M (Fin.cons a ω : Fin (m + 1) → P → Bool)) ^ 2 ≤
      (2 ^ Fintype.card P) ^ m *
        ∑ aa : (P → Bool) × (P → Bool), ∑ ω, (∏ l, ψ l aa.1 ω * ψ l aa.2 ω) *
          gip (M.filter (fun p => aa.1 p ≠ aa.2 p)) ω := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ φ₀
    (fun ω => ∑ a : P → Bool, (∏ l, ψ l a ω) * gip M (Fin.cons a ω : Fin (m + 1) → P → Bool))
  have h2 : ∑ ω, φ₀ ω ^ 2 ≤ (2 ^ Fintype.card P) ^ m := by
    calc ∑ ω, φ₀ ω ^ 2 ≤ ∑ _ω : Fin m → P → Bool, (1 : ℤ) :=
          Finset.sum_le_sum (fun ω _ => (sq_le_one_iff_abs_le_one _).mpr (hφ₀ ω))
      _ = (2 ^ Fintype.card P) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_one, card_parties]
  have h3 : ∑ ω, (∑ a : P → Bool,
        (∏ l, ψ l a ω) * gip M (Fin.cons a ω : Fin (m + 1) → P → Bool)) ^ 2 =
      ∑ aa : (P → Bool) × (P → Bool), ∑ ω, (∏ l, ψ l aa.1 ω * ψ l aa.2 ω) *
          gip (M.filter (fun p => aa.1 p ≠ aa.2 p)) ω := by
    rw [Fintype.sum_prod_type]
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a' _
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.prod_mul_distrib, ← gip_cons_mul]
    ring
  calc _ ≤ _ := h1
    _ ≤ (2 ^ Fintype.card P) ^ m * ∑ ω, (∑ a : P → Bool,
        (∏ l, ψ l a ω) * gip M (Fin.cons a ω : Fin (m + 1) → P → Bool)) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = _ := by rw [h3]

/-- **Discrepancy of the masked generalized inner product** against cylinder intersections.
For `n + 1` parties with inputs in `P → Bool`, functions `φ l` bounded by one in absolute value
such that `φ l` does not depend on the input of party `l`, and a set `M` of coordinates. -/
theorem disc_bound (n : ℕ) :
    ∀ (M : Finset P) (φ : Fin (n + 1) → (Fin (n + 1) → P → Bool) → ℤ),
      (∀ l z, |φ l z| ≤ 1) → (∀ l z u, φ l (Function.update z l u) = φ l z) →
      |∑ z, (∏ l, φ l z) * gip M z| ^ 2 ^ n * (2 ^ n) ^ M.card ≤
        (2 ^ Fintype.card P) ^ ((n + 1) * 2 ^ n) * (2 ^ n - 1) ^ M.card := by
  induction n with
  | zero =>
    intro M φ hb hind
    have hconst : ∀ z, φ 0 z = φ 0 (fun _ _ => false) := by
      intro z
      rw [← hind 0 z (fun _ => false)]
      congr 1
      funext l
      have hl : l = 0 := Fin.eq_zero l
      rw [hl, Function.update_self]
    have hS : ∑ z, (∏ l, φ l z) * gip M z =
        φ 0 (fun _ _ => false) * (if M = ∅ then 2 ^ Fintype.card P else 0) := by
      rw [← sum_gip_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [Fin.prod_univ_one, hconst z]
    rw [hS]
    simp only [zero_add, pow_zero, pow_one, one_pow, mul_one, sub_self]
    by_cases hM : M = ∅
    · subst hM
      simp only [ite_true, Finset.card_empty, pow_zero, mul_one, abs_mul]
      have h2 : |(2 : ℤ) ^ Fintype.card P| = 2 ^ Fintype.card P := abs_of_nonneg (by positivity)
      rw [h2]
      exact mul_le_of_le_one_left (by positivity) (hb 0 _)
    · simp only [hM, ↓reduceIte, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (pow_nonneg le_rfl _)
  | succ n ih =>
    intro M φ hb hind
    obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = 2 ^ Fintype.card P := ⟨_, rfl⟩
    have hZpos : 0 < Z := by rw [hZ]; positivity
    have hφ₀ : ∀ (a : P → Bool) (ω : Fin (n + 1) → P → Bool),
        φ 0 (Fin.cons a ω) = φ 0 (Fin.cons (fun _ => false) ω) := by
      intro a ω
      have h := hind 0 (Fin.cons a ω) (fun _ => false)
      rw [Fin.update_cons_zero] at h
      exact h.symm
    have hS : ∑ z, (∏ l, φ l z) * gip M z =
        ∑ ω : Fin (n + 1) → P → Bool, φ 0 (Fin.cons (fun _ => false) ω) *
          ∑ a : P → Bool, (∏ l : Fin (n + 1), φ l.succ (Fin.cons a ω)) *
            gip M (Fin.cons a ω : Fin (n + 1 + 1) → P → Bool) := by
      rw [sum_cons]
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fin.prod_univ_succ, hφ₀ a ω]
      ring
    obtain ⟨T, hT⟩ : ∃ T : (P → Bool) × (P → Bool) → ℤ, ∀ aa, T aa =
        ∑ ω : Fin (n + 1) → P → Bool,
          (∏ l : Fin (n + 1), φ l.succ (Fin.cons aa.1 ω) * φ l.succ (Fin.cons aa.2 ω)) *
            gip (M.filter (fun p => aa.1 p ≠ aa.2 p)) ω := ⟨_, fun _ => rfl⟩
    have hCS : (∑ z, (∏ l, φ l z) * gip M z) ^ 2 ≤ Z ^ (n + 1) * ∑ aa, T aa := by
      rw [hS, hZ]
      simp only [hT]
      exact cs_step M (fun ω => φ 0 (Fin.cons (fun _ => false) ω))
        (fun l a ω => φ l.succ (Fin.cons a ω)) (fun ω => hb 0 _)
    have hW : ∀ aa : (P → Bool) × (P → Bool),
        |T aa| ^ 2 ^ n * (2 ^ (n + 1)) ^ M.card ≤ Z ^ ((n + 1) * 2 ^ n) *
          ∏ p ∈ M, (if aa.1 p ≠ aa.2 p then 2 * (2 ^ n - 1) else 2 * 2 ^ n) := by
      intro aa
      have hcard := Finset.card_filter_add_card_filter_not (s := M) (fun p => aa.1 p ≠ aa.2 p)
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← hcard]
      refine weight_arith _ _ _ n _ _ ?_
      rw [hZ, hT]
      refine ih (M.filter (fun p => aa.1 p ≠ aa.2 p))
        (fun l ω => φ l.succ (Fin.cons aa.1 ω) * φ l.succ (Fin.cons aa.2 ω)) ?_ ?_
      · intro l ω
        rw [abs_mul]
        calc |φ l.succ (Fin.cons aa.1 ω)| * |φ l.succ (Fin.cons aa.2 ω)| ≤ 1 * 1 :=
              mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · intro l ω u
        simp only [Fin.cons_update, hind]
    have h1 : (∑ z, (∏ l, φ l z) * gip M z) ^ 2 ≤ Z ^ (n + 1) * ∑ aa, |T aa| :=
      hCS.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun aa _ => le_abs_self _)) (pow_nonneg hZpos.le _))
    have h2 : (∑ aa, |T aa|) ^ 2 ^ n * Z ^ 2 ≤ (Z ^ 2) ^ 2 ^ n * ∑ aa, |T aa| ^ 2 ^ n := by
      have := pow_sum_le (Finset.univ : Finset ((P → Bool) × (P → Bool))) n (fun aa => |T aa|)
      rw [Finset.card_univ, card_pairs, ← hZ] at this
      exact this
    have h3 : (∑ aa, |T aa| ^ 2 ^ n) * (2 ^ (n + 1)) ^ M.card ≤
        Z ^ ((n + 1) * 2 ^ n) * (Z ^ 2 * (2 ^ (n + 1) - 1) ^ M.card) := by
      rw [Finset.sum_mul]
      calc ∑ aa, |T aa| ^ 2 ^ n * (2 ^ (n + 1)) ^ M.card
          ≤ ∑ aa : (P → Bool) × (P → Bool), Z ^ ((n + 1) * 2 ^ n) *
              ∏ p ∈ M, (if aa.1 p ≠ aa.2 p then 2 * (2 ^ n - 1) else 2 * 2 ^ n) :=
            Finset.sum_le_sum (fun aa _ => hW aa)
        _ = Z ^ ((n + 1) * 2 ^ n) * (Z ^ 2 * (2 ^ (n + 1) - 1) ^ M.card) := by
            rw [← Finset.mul_sum, sum_weight, ← hZ]
            congr 3
            ring
    rw [← hZ]
    exact step_arith _ _ _ Z _ _ n hZpos (by positivity) h1 h2 h3

end Discrepancy

/-! ### Labels of a dense cylinder intersection -/

lemma sgn_glabel {h k q : ℕ} (alive : Fin k → Fin q → Bool) (z : Fin h → Fin k → Fin q → Bool)
    (i : Fin k) :
    sgn (glabel alive z i) =
      ∏ j, (if alive i j = true ∧ ∀ l, z l i j = true then (-1 : ℤ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  unfold glabel sgn
  by_cases hodd : Odd (Finset.univ.filter (fun j => alive i j = true ∧ ∀ l, z l i j = true)).card
  · simp [hodd, hodd.neg_one_pow]
  · simp [hodd, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]

/-- The live places in the rows of `S`. -/
def liveSet {k q : ℕ} (alive : Fin k → Fin q → Bool) (S : Finset (Fin k)) :
    Finset (Fin k × Fin q) :=
  Finset.univ.filter (fun p => p.1 ∈ S ∧ alive p.1 p.2 = true)

lemma chi_glabel {h k q : ℕ} (alive : Fin k → Fin q → Bool) (S : Finset (Fin k))
    (z : Fin h → Fin k → Fin q → Bool) :
    chi S (glabel alive z) = gip (liveSet alive S) (fun l p => z l p.1 p.2) := by
  unfold chi gip liveSet
  rw [Finset.prod_filter, Fintype.prod_prod_type, ← Fintype.prod_ite_mem]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, true_and]
    rw [sgn_glabel]
    apply Finset.prod_congr rfl
    intro j _
    by_cases ha : alive i j = true
    · by_cases hz : ∀ l, z l i j = true <;> simp [ha, hz, sgn]
    · simp [ha]
  · simp [hi]

lemma card_liveSet {k q a : ℕ} (alive : Fin k → Fin q → Bool) (S : Finset (Fin k))
    (hS : a < S.card) : (a + 1) * q - deadCount alive ≤ (liveSet alive S).card := by
  have h1 : (S ×ˢ (Finset.univ : Finset (Fin q))).card = S.card * q := by simp
  have h2 : (S ×ˢ (Finset.univ : Finset (Fin q))) ⊆ liveSet alive S ∪
      Finset.univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false) := by
    intro p hp
    rw [Finset.mem_product] at hp
    unfold liveSet
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hA : alive p.1 p.2
    · right; rfl
    · left; exact ⟨hp.1, rfl⟩
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h4 : (a + 1) * q ≤ S.card * q := Nat.mul_le_mul_right q hS
  unfold deadCount
  omega

/-- **A dense cylinder intersection carries many labels.**  Let `c l` be cylinders (`c l` does not
depend on the input of party `l`) whose intersection has density at least `1 / D`.  If the
discrepancy bound for sets of more than `a` rows beats `D * 2 ^ k`, the intersection carries at
least `2 ^ k / (smallSets k a + 1)` labels. -/
theorem cylinder_labels {h k q a D : ℕ} (hh : 1 ≤ h) (alive : Fin k → Fin q → Bool)
    (c : Fin h → (Fin h → Fin k → Fin q → Bool) → Prop) [∀ l, DecidablePred (c l)]
    (hc : ∀ l z u, c l (Function.update z l u) ↔ c l z)
    (hdens : 2 ^ (h * (k * q)) ≤ D * (Finset.univ.filter (fun z => ∀ l, c l z)).card)
    (hD : (D * 2 ^ k) ^ 2 ^ (h - 1) * (2 ^ (h - 1) - 1) ^ ((a + 1) * q - deadCount alive) ≤
      (2 ^ (h - 1)) ^ ((a + 1) * q - deadCount alive)) :
    2 ^ k ≤ (smallSets k a + 1) *
      ((Finset.univ.filter (fun z => ∀ l, c l z)).image (glabel alive)).card := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hD
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin (n + 1) → Fin k → Fin q → Bool),
      E = Finset.univ.filter (fun z => ∀ l, c l z) := ⟨_, rfl⟩
  rw [← hE] at hdens ⊢
  have hPpos : 0 < E.card := by
    rcases Nat.eq_zero_or_pos E.card with h0 | h0
    · rw [h0, Nat.mul_zero] at hdens
      exact absurd hdens (Nat.not_le.mpr (by positivity))
    · exact h0
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, Nat.zero_mul] at hdens
      exact absurd hdens (Nat.not_le.mpr (by positivity))
    · exact h0
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin k) → ℤ, ∀ S, T S = ∑ z ∈ E, chi S (glabel alive z) :=
    ⟨_, fun _ => rfl⟩
  -- trivial bound
  have hTtriv : ∀ S, |T S| ≤ (E.card : ℤ) := by
    intro S
    rw [hT]
    calc |∑ z ∈ E, chi S (glabel alive z)| ≤ ∑ z ∈ E, |chi S (glabel alive z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = E.card := by simp [abs_chi]
  -- the discrepancy bound
  have hdisc : ∀ S : Finset (Fin k), |T S| ^ 2 ^ n * (2 ^ n) ^ (liveSet alive S).card ≤
      ((2 : ℤ) ^ (k * q)) ^ ((n + 1) * 2 ^ n) * (2 ^ n - 1) ^ (liveSet alive S).card := by
    intro S
    have hcur : ∀ (z' : Fin (n + 1) → Fin k × Fin q → Bool) (l : Fin (n + 1))
        (u : Fin k × Fin q → Bool),
        (fun l' i j => Function.update z' l u l' (i, j)) =
          Function.update (fun l' i j => z' l' (i, j)) l (fun i j => u (i, j)) := by
      intro z' l u
      funext l' i j
      by_cases hl : l' = l
      · subst hl; simp
      · simp [hl]
    have key := disc_bound n (liveSet alive S)
      (fun l (z' : Fin (n + 1) → Fin k × Fin q → Bool) =>
        if c l (fun l' i j => z' l' (i, j)) then (1 : ℤ) else 0)
      (fun l z' => by split_ifs <;> simp)
      (fun l z' u => by rw [hcur z' l u]; simp only [hc])
    have hsum : ∑ z' : Fin (n + 1) → Fin k × Fin q → Bool,
        (∏ l, (if c l (fun l' i j => z' l' (i, j)) then (1 : ℤ) else 0)) *
          gip (liveSet alive S) z' = T S := by
      rw [hT, hE, Finset.sum_filter]
      symm
      refine Fintype.sum_equiv ⟨fun z l p => z l p.1 p.2, fun z' l i j => z' l (i, j),
        fun _ => rfl, fun _ => rfl⟩ _ _ ?_
      intro z
      show (if ∀ l, c l z then chi S (glabel alive z) else 0) =
        (∏ l, (if c l z then (1 : ℤ) else 0)) * gip (liveSet alive S) (fun l p => z l p.1 p.2)
      rw [Fintype.prod_boole, ← chi_glabel alive S z]
      split_ifs <;> simp
    rw [hsum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at key
    exact key
  -- bound for large sets
  have hTlarge : ∀ S : Finset (Fin k), a < S.card → |T S| * 2 ^ k ≤ (E.card : ℤ) := by
    intro S hS
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (card_liveSet alive S hS)
    have h1 := hdisc S
    rw [hr, pow_mul ((2 : ℤ) ^ (k * q)) (n + 1) (2 ^ n)] at h1
    have h2 : ((2 : ℤ) ^ (k * q)) ^ (n + 1) ≤ (D : ℤ) * E.card := by
      rw [← pow_mul, mul_comm (k * q)]
      exact_mod_cast hdens
    have hN1 : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      norm_num
    have h3 : ((D : ℤ) * 2 ^ k) ^ 2 ^ n * ((2 : ℤ) ^ n - 1) ^ ((a + 1) * q - deadCount alive) ≤
        ((2 : ℤ) ^ n) ^ ((a + 1) * q - deadCount alive) := by
      rw [← hN1]
      exact_mod_cast hD
    exact large_arith |T S| (((2 : ℤ) ^ (k * q)) ^ (n + 1)) D (2 ^ k) E.card (2 ^ n) (2 ^ n)
      ((a + 1) * q - deadCount alive) r (by positivity) (by exact_mod_cast hDpos)
      (by positivity) (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)) (by positivity) h1 h2 h3
  -- point bound
  have hpoint : ∀ y : Fin k → Bool,
      (2 : ℤ) ^ k * ((E.filter (fun z => glabel alive z = y)).card : ℤ) =
        ∑ S : Finset (Fin k), chi S y * T S := by
    intro y
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ z : Fin (n + 1) → Fin k → Fin q → Bool,
        ∑ S : Finset (Fin k), chi S y * chi S (glabel alive z) =
          if glabel alive z = y then 2 ^ k else 0 := by
      intro z
      rw [sum_chi_mul_chi]
      simp only [eq_comm]
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcount : ∀ y : Fin k → Bool,
      2 ^ k * (E.filter (fun z => glabel alive z = y)).card ≤ (smallSets k a + 1) * E.card := by
    intro y
    have h2k : (0 : ℤ) < 2 ^ k := by positivity
    have hP0 : (0 : ℤ) ≤ E.card := Nat.cast_nonneg _
    have hterm : ∀ S : Finset (Fin k), (2 : ℤ) ^ k * (chi S y * T S) ≤
        if S.card ≤ a then (2 : ℤ) ^ k * E.card else E.card := by
      intro S
      have h1 : chi S y * T S ≤ |T S| := by
        calc chi S y * T S ≤ |chi S y * T S| := le_abs_self _
          _ = |T S| := by rw [abs_mul, abs_chi, one_mul]
      split_ifs with hS
      · exact mul_le_mul_of_nonneg_left (h1.trans (hTtriv S)) h2k.le
      · have h3 := hTlarge S (by omega)
        calc (2 : ℤ) ^ k * (chi S y * T S) ≤ 2 ^ k * |T S| :=
              mul_le_mul_of_nonneg_left h1 h2k.le
          _ = |T S| * 2 ^ k := mul_comm _ _
          _ ≤ E.card := h3
    have hmain : (2 : ℤ) ^ k * ((2 : ℤ) ^ k *
        ((E.filter (fun z => glabel alive z = y)).card : ℤ)) ≤
        (2 : ℤ) ^ k * (((smallSets k a : ℤ) + 1) * E.card) := by
      rw [hpoint y, Finset.mul_sum]
      calc ∑ S : Finset (Fin k), (2 : ℤ) ^ k * (chi S y * T S)
          ≤ ∑ S : Finset (Fin k), (if S.card ≤ a then (2 : ℤ) ^ k * E.card else E.card) :=
            Finset.sum_le_sum (fun S _ => hterm S)
        _ = (smallSets k a : ℤ) * ((2 : ℤ) ^ k * E.card) +
            (((Finset.univ : Finset (Finset (Fin k))).filter (fun S => ¬ S.card ≤ a)).card : ℤ)
              * E.card := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            rfl
        _ ≤ (smallSets k a : ℤ) * ((2 : ℤ) ^ k * E.card) + (2 : ℤ) ^ k * E.card := by
            have hc' : (((Finset.univ : Finset (Finset (Fin k))).filter
                (fun S => ¬ S.card ≤ a)).card : ℤ) ≤ (2 : ℤ) ^ k := by
              have : ((Finset.univ : Finset (Finset (Fin k))).filter
                  (fun S => ¬ S.card ≤ a)).card ≤ 2 ^ k := by
                calc _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_filter_le _ _
                  _ = 2 ^ k := by simp
              exact_mod_cast this
            have := mul_le_mul_of_nonneg_right hc' hP0
            linarith
        _ = (2 : ℤ) ^ k * (((smallSets k a : ℤ) + 1) * E.card) := by ring
    have := le_of_mul_le_mul_left hmain h2k
    exact_mod_cast this
  -- sum over the image
  have hsumP : E.card = ∑ y ∈ E.image (glabel alive),
      (E.filter (fun z => glabel alive z = y)).card :=
    Finset.card_eq_sum_card_image _ _
  have hfinal : 2 ^ k * E.card ≤
      (smallSets k a + 1) * (E.image (glabel alive)).card * E.card := by
    calc 2 ^ k * E.card = ∑ y ∈ E.image (glabel alive),
          2 ^ k * (E.filter (fun z => glabel alive z = y)).card := by
          rw [← Finset.mul_sum, ← hsumP]
      _ ≤ ∑ _y ∈ E.image (glabel alive), (smallSets k a + 1) * E.card :=
          Finset.sum_le_sum (fun y _ => hcount y)
      _ = (smallSets k a + 1) * (E.image (glabel alive)).card * E.card := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  exact Nat.le_of_mul_le_mul_right hfinal hPpos

end DepthThree

#print axioms DepthThree.cylinder_labels
