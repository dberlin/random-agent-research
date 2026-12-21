import Mathlib

/-!
# Dense cylinder intersections carry every ternary label

The ternary analogue of `Cylinder.lean` of the companion project `depth-three-wires`: the label of
`h` parties is, for each index, the number modulo three of live places at which every party has a
one.  `phase_bound` is the discrepancy bound for the corresponding complex phase against cylinder
intersections, and `tcylinder_full` shows that a dense intersection of `h` cylinders carries
*every* label.
-/

namespace DepthThree

open Finset

/-- The number of dead places. -/
def deadCount {k q : ℕ} (alive : Fin k → Fin q → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).card

/-- The ternary label: for each index `i`, the number modulo three of live places `j` at which
every party has a one. -/
def tlabel {h k q : ℕ} (alive : Fin k → Fin q → Bool) (z : Fin h → Fin k → Fin q → Bool) :
    Fin k → ZMod 3 :=
  fun i => ((Finset.univ.filter (fun j => alive i j = true ∧ ∀ l, z l i j = true)).card : ZMod 3)

/-! ### The character of `ZMod 3` -/

/-- The standard additive character of `ZMod 3`. -/
noncomputable def om : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

lemma om_norm (a : ZMod 3) : ‖om a‖ = 1 := by
  unfold om
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma om_mul_neg (a : ZMod 3) : om a * om (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

lemma om_conj (a : ZMod 3) : (starRingEnd ℂ) (om a) = om (-a) := by
  rw [← Complex.inv_eq_conj (om_norm a)]
  exact inv_eq_of_mul_eq_one_right (om_mul_neg a)

lemma om_sum : ∑ c : ZMod 3, om c = 0 := by
  classical
  rw [AddChar.sum_eq_ite]
  have h : om ≠ 0 := by
    intro h
    have h1 : om 1 = om 0 := by rw [h]; simp
    exact absurd (ZMod.injective_stdAddChar h1) (by decide)
  simp [h]

lemma om_three : 1 + (om 1 + om 2) = 0 := by
  have h := om_sum
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    AddChar.map_zero_eq_one] at h
  exact h

lemma norm_one_add_om (c : ZMod 3) : ‖1 + om c‖ * (if c ≠ 0 then 2 else 1) = 2 := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  have h3 := om_three
  rcases hc with rfl | rfl | rfl
  · rw [AddChar.map_zero_eq_one]
    norm_num
  · have e : 1 + om 1 = -om 2 := by linear_combination h3
    rw [e, norm_neg, om_norm, ite_eq_left (by decide : _)]
    norm_num
  · have e : 1 + om 2 = -om 1 := by linear_combination h3
    rw [e, norm_neg, om_norm, ite_eq_left (by decide : _)]
    norm_num

lemma om_sum_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    om (∑ i ∈ s, f i) = ∏ i ∈ s, om (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma om_sum_mul (d : ZMod 3) : ∑ c : ZMod 3, om (c * d) = if d = 0 then 3 else 0 := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by revert d; decide
  rcases hd with rfl | rfl | rfl
  · simp
  · simp only [mul_one, om_sum]
    rw [ite_eq_right (by decide)]
  · have e : ∀ c : ZMod 3, c * 2 = -c := by decide
    simp only [e]
    rw [ite_eq_right (by decide), ← om_sum]
    exact Equiv.sum_comp (Equiv.neg (ZMod 3)) (fun c => om c)

/-! ### Elementary inequalities -/

lemma pow_sum_le_real {ι : Type*} (s : Finset ι) (n : ℕ) : ∀ x : ι → ℝ,
    (∑ i ∈ s, x i) ^ 2 ^ n * s.card ≤ (s.card : ℝ) ^ 2 ^ n * ∑ i ∈ s, x i ^ 2 ^ n := by
  induction n with
  | zero => intro x; simp [mul_comm]
  | succ n ih =>
    intro x
    have hc : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h1 : (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := sq_sum_le_card_mul_sum_sq
    have h2 := ih (fun i => x i ^ 2)
    have e1 : ∀ y : ℝ, y ^ 2 ^ (n + 1) = (y ^ 2) ^ 2 ^ n := by
      intro y; rw [← pow_mul, pow_succ, mul_comm]
    simp only [e1]
    calc ((∑ i ∈ s, x i) ^ 2) ^ 2 ^ n * s.card
        ≤ ((s.card : ℝ) * ∑ i ∈ s, x i ^ 2) ^ 2 ^ n * s.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h1 _) hc
      _ = (s.card : ℝ) ^ 2 ^ n * ((∑ i ∈ s, x i ^ 2) ^ 2 ^ n * s.card) := by rw [mul_pow]; ring
      _ ≤ (s.card : ℝ) ^ 2 ^ n * ((s.card : ℝ) ^ 2 ^ n * ∑ i ∈ s, (x i ^ 2) ^ 2 ^ n) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hc _)
      _ = ((s.card : ℝ) ^ 2) ^ 2 ^ n * ∑ i ∈ s, (x i ^ 2) ^ 2 ^ n := by
          rw [← mul_assoc, ← mul_pow, ← sq]

lemma weight_arith_real (t Z' x : ℝ) (n c1 c2 : ℕ) (h : t * (2 ^ n) ^ c1 ≤ Z' * x ^ c1) :
    t * (2 ^ (n + 1)) ^ (c1 + c2) ≤ Z' * ((2 * x) ^ c1 * (2 * 2 ^ n) ^ c2) := by
  have h2 : (0 : ℝ) ≤ 2 ^ c1 * (2 * 2 ^ n) ^ c2 := by positivity
  calc t * (2 ^ (n + 1)) ^ (c1 + c2)
      = (t * (2 ^ n) ^ c1) * (2 ^ c1 * (2 * 2 ^ n) ^ c2) := by
        rw [pow_succ, pow_add, mul_pow]; ring
    _ ≤ (Z' * x ^ c1) * (2 ^ c1 * (2 * 2 ^ n) ^ c2) := mul_le_mul_of_nonneg_right h h2
    _ = Z' * ((2 * x) ^ c1 * (2 * 2 ^ n) ^ c2) := by rw [mul_pow 2 x c1]; ring

lemma step_arith_real (S A B Z c d : ℝ) (n : ℕ) (hZ : 0 < Z) (hc : 0 ≤ c)
    (h1 : S ^ 2 ≤ Z ^ (n + 1) * A)
    (h2 : A ^ 2 ^ n * Z ^ 2 ≤ (Z ^ 2) ^ 2 ^ n * B)
    (h3 : B * c ≤ Z ^ ((n + 1) * 2 ^ n) * (Z ^ 2 * d)) :
    S ^ 2 ^ (n + 1) * c ≤ Z ^ ((n + 1 + 1) * 2 ^ (n + 1)) * d := by
  have hpow : S ^ 2 ^ (n + 1) = (S ^ 2) ^ 2 ^ n := by
    rw [pow_succ 2 n, mul_comm, pow_mul]
  have h4 : (S ^ 2) ^ 2 ^ n ≤ (Z ^ (n + 1) * A) ^ 2 ^ n := pow_le_pow_left₀ (sq_nonneg S) h1 _
  have hZ2 : (0 : ℝ) < Z ^ 2 := by positivity
  have hZa : (0 : ℝ) ≤ (Z ^ (n + 1)) ^ 2 ^ n := pow_nonneg (pow_nonneg hZ.le _) _
  have hZb : (0 : ℝ) ≤ (Z ^ 2) ^ 2 ^ n := pow_nonneg hZ2.le _
  have key : S ^ 2 ^ (n + 1) * c * Z ^ 2 ≤ Z ^ ((n + 1 + 1) * 2 ^ (n + 1)) * d * Z ^ 2 := by
    calc S ^ 2 ^ (n + 1) * c * Z ^ 2 = (S ^ 2) ^ 2 ^ n * (c * Z ^ 2) := by rw [hpow]; ring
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

lemma large_arith_real (t Zf D K Pn N : ℝ) (e μ r : ℕ) (he : e ≠ 0) (hD0 : 0 < D)
    (hK : 0 ≤ K) (hPn : 0 < Pn) (hN : 2 ≤ N) (ht : 0 ≤ t) (hZf : 0 ≤ Zf)
    (h1 : t ^ e * N ^ (μ + r) ≤ Zf ^ e * (N - 1) ^ (μ + r))
    (h2 : Zf ≤ D * Pn)
    (h3 : (D * K) ^ e * (N - 1) ^ μ < N ^ μ) :
    t * K < Pn := by
  have hN0 : (0 : ℝ) < N - 1 := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hDK : (0 : ℝ) ≤ (D * K) ^ e := pow_nonneg (mul_nonneg hD0.le hK) _
  have hDP : (0 : ℝ) < (D * Pn) ^ e := pow_pos (mul_pos hD0 hPn) _
  have hA : (D * K) ^ e * (N - 1) ^ (μ + r) < N ^ (μ + r) := by
    calc (D * K) ^ e * (N - 1) ^ (μ + r) = ((D * K) ^ e * (N - 1) ^ μ) * (N - 1) ^ r := by
          rw [pow_add]; ring
      _ < N ^ μ * (N - 1) ^ r := mul_lt_mul_of_pos_right h3 (pow_pos hN0 _)
      _ ≤ N ^ μ * N ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0.le (by linarith) _)
            (pow_nonneg hNpos.le _)
      _ = N ^ (μ + r) := by rw [pow_add]
  have hB : (t * (D * K)) ^ e * N ^ (μ + r) < (D * Pn) ^ e * N ^ (μ + r) := by
    calc (t * (D * K)) ^ e * N ^ (μ + r) = (t ^ e * N ^ (μ + r)) * (D * K) ^ e := by
          rw [mul_pow]; ring
      _ ≤ (Zf ^ e * (N - 1) ^ (μ + r)) * (D * K) ^ e := mul_le_mul_of_nonneg_right h1 hDK
      _ = Zf ^ e * ((D * K) ^ e * (N - 1) ^ (μ + r)) := by ring
      _ ≤ (D * Pn) ^ e * ((D * K) ^ e * (N - 1) ^ (μ + r)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZf h2 _)
            (mul_nonneg hDK (pow_nonneg hN0.le _))
      _ < (D * Pn) ^ e * N ^ (μ + r) := mul_lt_mul_of_pos_left hA hDP
  have hC : (t * (D * K)) ^ e < (D * Pn) ^ e := lt_of_mul_lt_mul_right hB (pow_nonneg hNpos.le _)
  have hD' : t * (D * K) < D * Pn :=
    lt_of_pow_lt_pow_left₀ e (mul_nonneg hD0.le hPn.le) hC
  have hE : D * (t * K) < D * Pn := by linarith [hD']
  exact lt_of_mul_lt_mul_left hE hD0.le

/-! ### The phase of a ternary combination of generalized inner products -/

section Discrepancy

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The phase of `n` parties with coefficients `cf`: the product over the places `p` at which
every party has a one of `om (cf p)`; that is, `om` of the sum of `cf p` over these places. -/
noncomputable def tph {n : ℕ} (cf : P → ZMod 3) (z : Fin n → P → Bool) : ℂ :=
  ∏ p, if (∀ l, z l p = true) then om (cf p) else 1

/-- The support of a coefficient function. -/
def supp (cf : P → ZMod 3) : Finset P := Finset.univ.filter (fun p => cf p ≠ 0)

/-- The coefficients after doubling one party. -/
def dcf (cf : P → ZMod 3) (a a' : P → Bool) : P → ZMod 3 :=
  fun p => (if a p = true then cf p else 0) - (if a' p = true then cf p else 0)

omit [DecidableEq P] in
lemma mem_supp (cf : P → ZMod 3) (p : P) : p ∈ supp cf ↔ cf p ≠ 0 := by
  unfold supp
  simp

omit [DecidableEq P] in
lemma supp_dcf (cf : P → ZMod 3) (a a' : P → Bool) :
    supp (dcf cf a a') = (supp cf).filter (fun p => a p ≠ a' p) := by
  ext p
  rw [mem_supp, Finset.mem_filter, mem_supp]
  cases ha : a p <;> cases ha' : a' p <;> simp [dcf, ha, ha']

omit [DecidableEq P] in
lemma tph_cons_mul {n : ℕ} (cf : P → ZMod 3) (a a' : P → Bool) (ω : Fin n → P → Bool) :
    tph cf (Fin.cons a ω : Fin (n + 1) → P → Bool) *
        (starRingEnd ℂ) (tph cf (Fin.cons a' ω : Fin (n + 1) → P → Bool)) =
      tph (dcf cf a a') ω := by
  unfold tph
  rw [map_prod, ← Finset.prod_mul_distrib]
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
  simp only [h, dcf]
  by_cases hω : ∀ l, ω l p = true <;> cases a p <;> cases a' p <;>
    simp [hω, om_conj, om_mul_neg]

lemma sum_cons_c {n : ℕ} {β : Type} [Fintype β] (f : (Fin (n + 1) → β) → ℂ) :
    ∑ z, f z = ∑ ω : Fin n → β, ∑ a : β, f (Fin.cons a ω) := by
  have h := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => β))
    (fun p : β × (Fin n → β) => f (Fin.cons p.1 p.2)) f (fun p => rfl)
  rw [← h, Fintype.sum_prod_type_right]

lemma card_parties_real (m : ℕ) :
    (Fintype.card (Fin m → P → Bool) : ℝ) = (2 ^ Fintype.card P) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

lemma card_pairs_real :
    (Fintype.card ((P → Bool) × (P → Bool)) : ℝ) = ((2 : ℝ) ^ Fintype.card P) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, sq]
  norm_cast

/-- One party: the sum of the phase over all inputs. -/
lemma sum_tph_one (cf : P → ZMod 3) :
    ∑ z : Fin 1 → P → Bool, tph cf z = ∏ p, (1 + om (cf p)) := by
  have h1 : ∀ z : Fin 1 → P → Bool, tph cf z = ∏ p, (if z 0 p = true then om (cf p) else 1) := by
    intro z
    unfold tph
    apply Finset.prod_congr rfl
    intro p _
    simp [Fin.forall_fin_one]
  simp only [h1]
  have h2 : ∑ z : Fin 1 → P → Bool, ∏ p, (if z 0 p = true then om (cf p) else 1) =
      ∑ a : P → Bool, ∏ p, (if a p = true then om (cf p) else 1) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (P → Bool)) _ _ (fun z => rfl)
  rw [h2, ← Fintype.prod_sum (fun p (b : Bool) => if b = true then om (cf p) else 1)]
  apply Finset.prod_congr rfl
  intro p _
  rw [Fintype.sum_bool]
  simp [add_comm]

/-- Summing the weights of all pairs of inputs of one party. -/
lemma sum_weight_real (M : Finset P) (x y : ℝ) :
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
lemma cs_step_c {m : ℕ} (cf : P → ZMod 3) (φ₀ : (Fin m → P → Bool) → ℂ)
    (ψ : Fin m → (P → Bool) → (Fin m → P → Bool) → ℂ) (hφ₀ : ∀ ω, ‖φ₀ ω‖ ≤ 1) :
    ‖∑ ω, φ₀ ω * ∑ a : P → Bool,
        (∏ l, ψ l a ω) * tph cf (Fin.cons a ω : Fin (m + 1) → P → Bool)‖ ^ 2 ≤
      ((2 : ℝ) ^ Fintype.card P) ^ m *
        ∑ aa : (P → Bool) × (P → Bool), ‖∑ ω, (∏ l, ψ l aa.1 ω * (starRingEnd ℂ) (ψ l aa.2 ω)) *
          tph (dcf cf aa.1 aa.2) ω‖ := by
  obtain ⟨G, hG⟩ : ∃ G : (Fin m → P → Bool) → ℂ, ∀ ω, G ω = ∑ a : P → Bool,
      (∏ l, ψ l a ω) * tph cf (Fin.cons a ω : Fin (m + 1) → P → Bool) := ⟨_, fun _ => rfl⟩
  simp only [← hG]
  have h1 : ‖∑ ω, φ₀ ω * G ω‖ ≤ ∑ ω, ‖G ω‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ₀ ω)
  have h2 : (∑ ω, ‖G ω‖) ^ 2 ≤
      ((Finset.univ : Finset (Fin m → P → Bool)).card : ℝ) * ∑ ω, ‖G ω‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_univ, card_parties_real] at h2
  have h3 : ((∑ ω, ‖G ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ aa : (P → Bool) × (P → Bool), ∑ ω, (∏ l, ψ l aa.1 ω * (starRingEnd ℂ) (ψ l aa.2 ω)) *
          tph (dcf cf aa.1 aa.2) ω := by
    rw [Fintype.sum_prod_type]
    push_cast
    have e : ∀ ω, ((‖G ω‖ : ℂ)) ^ 2 = G ω * (starRingEnd ℂ) (G ω) :=
      fun ω => (RCLike.mul_conj (G ω)).symm
    simp only [e]
    simp only [hG, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a' _
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.prod_mul_distrib, ← tph_cons_mul, map_mul, map_prod]
    ring
  have h4 : ∑ ω, ‖G ω‖ ^ 2 ≤
      ∑ aa : (P → Bool) × (P → Bool), ‖∑ ω, (∏ l, ψ l aa.1 ω * (starRingEnd ℂ) (ψ l aa.2 ω)) *
          tph (dcf cf aa.1 aa.2) ω‖ := by
    have h5 : ∑ ω, ‖G ω‖ ^ 2 = ‖((∑ ω, ‖G ω‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [h5, h3]
    exact norm_sum_le _ _
  calc ‖∑ ω, φ₀ ω * G ω‖ ^ 2 ≤ (∑ ω, ‖G ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ ≤ ((2 : ℝ) ^ Fintype.card P) ^ m * ∑ ω, ‖G ω‖ ^ 2 := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **Phase bound** against cylinder intersections.  For `n + 1` parties with inputs in
`P → Bool`, complex functions `φ l` bounded by one in absolute value such that `φ l` does not
depend on the input of party `l`, and coefficients `cf : P → ZMod 3`. -/
theorem phase_bound (n : ℕ) :
    ∀ (cf : P → ZMod 3) (φ : Fin (n + 1) → (Fin (n + 1) → P → Bool) → ℂ),
      (∀ l z, ‖φ l z‖ ≤ 1) → (∀ l z u, φ l (Function.update z l u) = φ l z) →
      ‖∑ z, (∏ l, φ l z) * tph cf z‖ ^ 2 ^ n * ((2 : ℝ) ^ (n + 1)) ^ (supp cf).card ≤
        ((2 : ℝ) ^ Fintype.card P) ^ ((n + 1) * 2 ^ n) * ((2 : ℝ) ^ (n + 1) - 1) ^ (supp cf).card := by
  induction n with
  | zero =>
    intro cf φ hb hind
    have hconst : ∀ z, φ 0 z = φ 0 (fun _ _ => false) := by
      intro z
      rw [← hind 0 z (fun _ => false)]
      congr 1
      funext l
      have hl : l = 0 := Fin.eq_zero l
      rw [hl, Function.update_self]
    have hS : ∑ z, (∏ l, φ l z) * tph cf z =
        φ 0 (fun _ _ => false) * ∏ p, (1 + om (cf p)) := by
      rw [← sum_tph_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [Fin.prod_univ_one, hconst z]
    rw [hS]
    simp only [zero_add, pow_zero, pow_one, mul_one]
    have hprod : ‖∏ p, (1 + om (cf p))‖ * (2 : ℝ) ^ (supp cf).card = 2 ^ Fintype.card P := by
      have e : (2 : ℝ) ^ (supp cf).card = ∏ p, (if cf p ≠ 0 then (2 : ℝ) else 1) := by
        unfold supp
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [norm_prod, e, ← Finset.prod_mul_distrib]
      simp only [norm_one_add_om]
      rw [Finset.prod_const, Finset.card_univ]
    have h21 : ((2 : ℝ) - 1) ^ (supp cf).card = 1 := by norm_num
    rw [h21, mul_one, norm_mul, mul_assoc, hprod]
    exact mul_le_of_le_one_left (by positivity) (hb 0 _)
  | succ n ih =>
    intro cf φ hb hind
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 2 ^ Fintype.card P := ⟨_, rfl⟩
    have hZpos : 0 < Z := by rw [hZ]; positivity
    have hφ₀ : ∀ (a : P → Bool) (ω : Fin (n + 1) → P → Bool),
        φ 0 (Fin.cons a ω) = φ 0 (Fin.cons (fun _ => false) ω) := by
      intro a ω
      have h := hind 0 (Fin.cons a ω) (fun _ => false)
      rw [Fin.update_cons_zero] at h
      exact h.symm
    have hS : ∑ z, (∏ l, φ l z) * tph cf z =
        ∑ ω : Fin (n + 1) → P → Bool, φ 0 (Fin.cons (fun _ => false) ω) *
          ∑ a : P → Bool, (∏ l : Fin (n + 1), φ l.succ (Fin.cons a ω)) *
            tph cf (Fin.cons a ω : Fin (n + 1 + 1) → P → Bool) := by
      rw [sum_cons_c]
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fin.prod_univ_succ, hφ₀ a ω]
      ring
    obtain ⟨T, hT⟩ : ∃ T : (P → Bool) × (P → Bool) → ℂ, ∀ aa, T aa =
        ∑ ω : Fin (n + 1) → P → Bool,
          (∏ l : Fin (n + 1), φ l.succ (Fin.cons aa.1 ω) *
            (starRingEnd ℂ) (φ l.succ (Fin.cons aa.2 ω))) *
            tph (dcf cf aa.1 aa.2) ω := ⟨_, fun _ => rfl⟩
    have h1 : ‖∑ z, (∏ l, φ l z) * tph cf z‖ ^ 2 ≤ Z ^ (n + 1) * ∑ aa, ‖T aa‖ := by
      rw [hS, hZ]
      simp only [hT]
      exact cs_step_c cf (fun ω => φ 0 (Fin.cons (fun _ => false) ω))
        (fun l a ω => φ l.succ (Fin.cons a ω)) (fun ω => hb 0 _)
    have hW : ∀ aa : (P → Bool) × (P → Bool),
        ‖T aa‖ ^ 2 ^ n * ((2 : ℝ) ^ (n + 1 + 1)) ^ (supp cf).card ≤ Z ^ ((n + 1) * 2 ^ n) *
          ∏ p ∈ supp cf,
            (if aa.1 p ≠ aa.2 p then 2 * ((2 : ℝ) ^ (n + 1) - 1) else 2 * 2 ^ (n + 1)) := by
      intro aa
      have hcard := Finset.card_filter_add_card_filter_not (s := supp cf)
        (fun p => aa.1 p ≠ aa.2 p)
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← hcard]
      refine weight_arith_real _ _ _ (n + 1) _ _ ?_
      rw [hZ, hT, ← supp_dcf]
      refine ih (dcf cf aa.1 aa.2)
        (fun l ω => φ l.succ (Fin.cons aa.1 ω) * (starRingEnd ℂ) (φ l.succ (Fin.cons aa.2 ω)))
        ?_ ?_
      · intro l ω
        rw [norm_mul, RCLike.norm_conj]
        calc ‖φ l.succ (Fin.cons aa.1 ω)‖ * ‖φ l.succ (Fin.cons aa.2 ω)‖ ≤ 1 * 1 :=
              mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · intro l ω u
        simp only [Fin.cons_update, hind]
    have h2 : (∑ aa, ‖T aa‖) ^ 2 ^ n * Z ^ 2 ≤ (Z ^ 2) ^ 2 ^ n * ∑ aa, ‖T aa‖ ^ 2 ^ n := by
      have := pow_sum_le_real (Finset.univ : Finset ((P → Bool) × (P → Bool))) n
        (fun aa => ‖T aa‖)
      rw [Finset.card_univ, card_pairs_real, ← hZ] at this
      exact this
    have hxy : (2 : ℝ) ^ (n + 1) - 1 + 2 ^ (n + 1) = 2 ^ (n + 1 + 1) - 1 := by ring
    have h3 : (∑ aa, ‖T aa‖ ^ 2 ^ n) * ((2 : ℝ) ^ (n + 1 + 1)) ^ (supp cf).card ≤
        Z ^ ((n + 1) * 2 ^ n) * (Z ^ 2 * ((2 : ℝ) ^ (n + 1 + 1) - 1) ^ (supp cf).card) := by
      rw [Finset.sum_mul]
      calc ∑ aa, ‖T aa‖ ^ 2 ^ n * ((2 : ℝ) ^ (n + 1 + 1)) ^ (supp cf).card
          ≤ ∑ aa : (P → Bool) × (P → Bool), Z ^ ((n + 1) * 2 ^ n) *
              ∏ p ∈ supp cf,
                (if aa.1 p ≠ aa.2 p then 2 * ((2 : ℝ) ^ (n + 1) - 1) else 2 * 2 ^ (n + 1)) :=
            Finset.sum_le_sum (fun aa _ => hW aa)
        _ = Z ^ ((n + 1) * 2 ^ n) * (Z ^ 2 * ((2 : ℝ) ^ (n + 1 + 1) - 1) ^ (supp cf).card) := by
            rw [← Finset.mul_sum, sum_weight_real, ← hZ, hxy]
    rw [← hZ]
    exact step_arith_real _ _ _ Z _ _ n hZpos (by positivity) h1 h2 h3

end Discrepancy

/-! ### Labels of a dense cylinder intersection -/

/-- The coefficients on places belonging to the combination `lam` of the label. -/
def lcf {k q : ℕ} (alive : Fin k → Fin q → Bool) (lam : Fin k → ZMod 3) :
    Fin k × Fin q → ZMod 3 :=
  fun p => if alive p.1 p.2 = true then lam p.1 else 0

lemma om_tlabel {h k q : ℕ} (alive : Fin k → Fin q → Bool) (lam : Fin k → ZMod 3)
    (z : Fin h → Fin k → Fin q → Bool) :
    om (∑ i, lam i * tlabel alive z i) = tph (lcf alive lam) (fun l p => z l p.1 p.2) := by
  rw [om_sum_prod]
  unfold tph
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  unfold tlabel
  rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ← Finset.prod_const,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases ha : alive i j = true
  · by_cases hz : ∀ l, z l i j = true <;> simp [lcf, ha, hz]
  · by_cases hz : ∀ l, z l i j = true <;> simp [lcf, ha, hz]

lemma card_supp_lcf {k q : ℕ} (alive : Fin k → Fin q → Bool) (lam : Fin k → ZMod 3)
    (hlam : lam ≠ 0) : q - deadCount alive ≤ (supp (lcf alive lam)).card := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hlam
  have h1 : (({i₀} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin q))).card = q := by simp
  have h2 : (({i₀} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin q))) ⊆
      supp (lcf alive lam) ∪
        Finset.univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_singleton] at hp
    simp only [Finset.mem_union, mem_supp, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hA : alive p.1 p.2
    · right; rfl
    · left
      have e : lcf alive lam p = lam i₀ := by
        show (if alive p.1 p.2 = true then lam p.1 else 0) = lam i₀
        rw [hA, hp.1]
        rfl
      rw [e]
      simpa using hi₀
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  unfold deadCount
  omega

/-- **A dense cylinder intersection carries every ternary label.**  Let `c l` be cylinders
(`c l` does not depend on the input of party `l`) whose intersection has density at least
`1 / D`.  If the phase bound beats `D * 3 ^ k`, every label occurs on the intersection. -/
theorem tcylinder_full {h k q D : ℕ} (hh : 1 ≤ h) (alive : Fin k → Fin q → Bool)
    (c : Fin h → (Fin h → Fin k → Fin q → Bool) → Prop) [∀ l, DecidablePred (c l)]
    (hc : ∀ l z u, c l (Function.update z l u) ↔ c l z)
    (hdens : 2 ^ (h * (k * q)) ≤ D * (Finset.univ.filter (fun z => ∀ l, c l z)).card)
    (hD : (D * 3 ^ k) ^ 2 ^ (h - 1) * (2 ^ h - 1) ^ (q - deadCount alive) <
      (2 ^ h) ^ (q - deadCount alive)) :
    ∀ y : Fin k → ZMod 3, ∃ z, (∀ l, c l z) ∧ tlabel alive z = y := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hD
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin (n + 1) → Fin k → Fin q → Bool),
      E = Finset.univ.filter (fun z => ∀ l, c l z) := ⟨_, rfl⟩
  rw [← hE] at hdens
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
  obtain ⟨T, hT⟩ : ∃ T : (Fin k → ZMod 3) → ℂ,
      ∀ lam, T lam = ∑ z ∈ E, om (∑ i, lam i * tlabel alive z i) := ⟨_, fun _ => rfl⟩
  -- the phase bound
  have hdisc : ∀ lam : Fin k → ZMod 3,
      ‖T lam‖ ^ 2 ^ n * ((2 : ℝ) ^ (n + 1)) ^ (supp (lcf alive lam)).card ≤
        ((2 : ℝ) ^ (k * q)) ^ ((n + 1) * 2 ^ n) *
          ((2 : ℝ) ^ (n + 1) - 1) ^ (supp (lcf alive lam)).card := by
    intro lam
    have hcur : ∀ (z' : Fin (n + 1) → Fin k × Fin q → Bool) (l : Fin (n + 1))
        (u : Fin k × Fin q → Bool),
        (fun l' i j => Function.update z' l u l' (i, j)) =
          Function.update (fun l' i j => z' l' (i, j)) l (fun i j => u (i, j)) := by
      intro z' l u
      funext l' i j
      by_cases hl : l' = l
      · subst hl; simp
      · simp [hl]
    have key := phase_bound n (lcf alive lam)
      (fun l (z' : Fin (n + 1) → Fin k × Fin q → Bool) =>
        if c l (fun l' i j => z' l' (i, j)) then (1 : ℂ) else 0)
      (fun l z' => by split_ifs <;> simp)
      (fun l z' u => by rw [hcur z' l u]; simp only [hc])
    have hsum : ∑ z' : Fin (n + 1) → Fin k × Fin q → Bool,
        (∏ l, (if c l (fun l' i j => z' l' (i, j)) then (1 : ℂ) else 0)) *
          tph (lcf alive lam) z' = T lam := by
      rw [hT, hE, Finset.sum_filter]
      symm
      refine Fintype.sum_equiv ⟨fun z l p => z l p.1 p.2, fun z' l i j => z' l (i, j),
        fun _ => rfl, fun _ => rfl⟩ _ _ ?_
      intro z
      show (if ∀ l, c l z then om (∑ i, lam i * tlabel alive z i) else 0) =
        (∏ l, (if c l z then (1 : ℂ) else 0)) * tph (lcf alive lam) (fun l p => z l p.1 p.2)
      rw [Fintype.prod_boole, ← om_tlabel alive lam z]
      split_ifs <;> simp
    rw [hsum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at key
    exact key
  -- bound for nonzero combinations
  have hlarge : ∀ lam : Fin k → ZMod 3, lam ≠ 0 → ‖T lam‖ * (3 : ℝ) ^ k < (E.card : ℝ) := by
    intro lam hlam
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (card_supp_lcf alive lam hlam)
    have h1 := hdisc lam
    rw [hr, pow_mul ((2 : ℝ) ^ (k * q)) (n + 1) (2 ^ n)] at h1
    have h2 : ((2 : ℝ) ^ (k * q)) ^ (n + 1) ≤ (D : ℝ) * E.card := by
      rw [← pow_mul, mul_comm (k * q)]
      exact_mod_cast hdens
    have hN1 : ((2 ^ (n + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]
      norm_num
    have h3 : ((D : ℝ) * 3 ^ k) ^ 2 ^ n * ((2 : ℝ) ^ (n + 1) - 1) ^ (q - deadCount alive) <
        ((2 : ℝ) ^ (n + 1)) ^ (q - deadCount alive) := by
      rw [← hN1]
      exact_mod_cast hD
    have hN2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
      have := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show 1 ≤ n + 1 by omega)
      simpa using this
    exact large_arith_real ‖T lam‖ (((2 : ℝ) ^ (k * q)) ^ (n + 1)) D (3 ^ k) E.card (2 ^ (n + 1))
      (2 ^ n) (q - deadCount alive) r (by positivity) (by exact_mod_cast hDpos)
      (by positivity) (by exact_mod_cast hPpos) hN2 (norm_nonneg _) (by positivity) h1 h2 h3
  -- Fourier inversion
  have hpoint : ∀ y : Fin k → ZMod 3,
      ∑ lam : Fin k → ZMod 3, om (-∑ i, lam i * y i) * T lam =
        ((E.filter (fun z => tlabel alive z = y)).card : ℂ) * 3 ^ k := by
    intro y
    simp only [hT, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hz : ∀ z : Fin (n + 1) → Fin k → Fin q → Bool,
        ∑ lam : Fin k → ZMod 3,
          om (-∑ i, lam i * y i) * om (∑ i, lam i * tlabel alive z i) =
          if tlabel alive z = y then (3 : ℂ) ^ k else 0 := by
      intro z
      have e1 : ∀ lam : Fin k → ZMod 3,
          om (-∑ i, lam i * y i) * om (∑ i, lam i * tlabel alive z i) =
            ∏ i, om (lam i * (tlabel alive z i - y i)) := by
        intro lam
        rw [← AddChar.map_add_eq_mul, ← om_sum_prod, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [e1]
      rw [← Fintype.prod_sum (fun i (c : ZMod 3) => om (c * (tlabel alive z i - y i)))]
      simp only [om_sum_mul, sub_eq_zero]
      rw [Finset.prod_ite_zero]
      by_cases heq : tlabel alive z = y
      · simp [heq]
      · rw [ite_eq_right heq, ite_eq_right]
        intro hall
        exact heq (funext (fun i => hall i (Finset.mem_univ i)))
    simp only [hz]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  intro y
  by_contra hno
  have hzero : (E.filter (fun z => tlabel alive z = y)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz heq
    rw [hE] at hz
    exact hno ⟨z, (Finset.mem_filter.1 hz).2, heq⟩
  have hp := hpoint y
  rw [hzero, Nat.cast_zero, zero_mul,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → ZMod 3))] at hp
  have hT0 : om (-∑ i, (0 : Fin k → ZMod 3) i * y i) * T 0 = (E.card : ℂ) := by
    rw [hT]
    simp
  rw [hT0] at hp
  have hnorm : (E.card : ℝ) ≤
      ∑ lam ∈ (Finset.univ : Finset (Fin k → ZMod 3)).erase 0, ‖T lam‖ := by
    have e : (E.card : ℂ) = -∑ lam ∈ (Finset.univ : Finset (Fin k → ZMod 3)).erase 0,
        om (-∑ i, lam i * y i) * T lam := by linear_combination hp
    have e2 : (E.card : ℝ) = ‖(E.card : ℂ)‖ := by rw [Complex.norm_natCast]
    rw [e2, e, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun lam _ => ?_))
    rw [norm_mul, om_norm, one_mul]
  have hsum : (∑ lam ∈ (Finset.univ : Finset (Fin k → ZMod 3)).erase 0, ‖T lam‖) * (3 : ℝ) ^ k ≤
      (((Finset.univ : Finset (Fin k → ZMod 3)).erase 0).card : ℝ) * E.card := by
    rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun lam hl => (hlarge lam (Finset.ne_of_mem_erase hl)).le)
  have hcard : (((Finset.univ : Finset (Fin k → ZMod 3)).erase 0).card : ℝ) + 1 = (3 : ℝ) ^ k := by
    have := Finset.card_erase_add_one (Finset.mem_univ (0 : Fin k → ZMod 3))
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hPpos
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have := mul_le_mul_of_nonneg_right hnorm h3k.le
  nlinarith

end DepthThree

#print axioms DepthThree.tcylinder_full
#print axioms DepthThree.phase_bound
