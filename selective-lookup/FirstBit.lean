module

public import Mathlib
public import ExactFeedback

/-!
# Theorem 11: the first bit and arbitrary address distributions

Setting of `ExactFeedback`: the encoder holds `e : E`, which matters through its
odd set `odd e : Vec ι`; the decoder holds the table `g : Vec ι` and outputs a
bit; the target is `odd e ⬝ᵥ g`. There are no probes. Here the table is uniform
and `e` has an arbitrary law `μ`, independent of the table.

For a protocol `P` the correlation is
`corr μ odd P = |E_e E_g sgn (P.run e g) * sgn (odd e ⬝ᵥ g)|`.
With `p s` the probability of odd set `s`, `K = 2 ^ r`, a set `A` of `K`
largest odd-set probabilities (all of them if there are fewer than `K`),
`H = ∑ s ∈ A, p s` and `T = √(K * ∑ s ∉ A, p s ^ 2)`:

* `corr_le`: every protocol with at most `r` forward and `q` feedback bits has
  correlation at most `min 1 (H + 2 ^ (q / 2) * T)` (for every set `A`);
* `exists_corr_ge`: for `r ≥ 1` some protocol with at most `r` forward bits and
  no feedback has correlation at least `(H + T) / (4 √3)`;
* `theorem11`: the two bounds for the optimum `optCorr`.

The sorted order of the paper is expressed by top sets (`IsTop`); they exist
(`exists_isTop`).
-/

@[expose] public section

namespace SelectiveLookup

namespace FirstBit

open Finset Matrix

/-! ### Signs and characters -/

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- The sign of a bit: `0 ↦ 1`, `1 ↦ -1`. -/
noncomputable def sgn (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

theorem sgn_one : sgn 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [sgn, h]

theorem sgn_mul_self (x : ZMod 2) : sgn x * sgn x = 1 := by
  rcases zmod2_cases x with rfl | rfl
  · norm_num [sgn_zero]
  · norm_num [sgn_one]

theorem abs_sgn (x : ZMod 2) : |sgn x| = 1 := by
  rcases zmod2_cases x with rfl | rfl
  · norm_num [sgn_zero]
  · norm_num [sgn_one]

theorem sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · norm_num [sgn_zero]
  · norm_num [sgn_zero, sgn_one]
  · norm_num [sgn_zero, sgn_one]
  · rw [h11]
    norm_num [sgn_zero, sgn_one]

/-- The sign of a Boolean: `false ↦ 1`, `true ↦ -1`. -/
noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by
  cases b <;> norm_num [sg]

section Characters

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The character of the table cube indexed by `s`. -/
noncomputable def chi (s g : Vec ι) : ℝ := sgn (s ⬝ᵥ g)

theorem sum_chi_ne_zero (u : Vec ι) (hu : u ≠ 0) : ∑ g : Vec ι, chi u g = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h
    exact hu (funext fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  have hj1 : u j = 1 := (zmod2_cases (u j)).resolve_left hj
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single j (1 : ZMod 2))) (fun g : Vec ι => chi u g)
  have h2 : ∀ g : Vec ι, chi u (Equiv.addRight (Pi.single j (1 : ZMod 2)) g) = -chi u g := by
    intro g
    simp only [Equiv.coe_addRight, chi]
    rw [dotProduct_add, dotProduct_single, mul_one, hj1, sgn_add, sgn_one]
    ring
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

theorem sum_chi_mul_chi (s t : Vec ι) :
    ∑ g : Vec ι, chi s g * chi t g = if s = t then (Fintype.card (Vec ι) : ℝ) else 0 := by
  have h : ∀ g : Vec ι, chi s g * chi t g = chi (s + t) g := by
    intro g
    simp only [chi]
    rw [add_dotProduct, sgn_add]
  split_ifs with hst
  · subst hst
    have h1 : ∀ g : Vec ι, chi s g * chi s g = 1 := fun g => sgn_mul_self _
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp only [h]
    apply sum_chi_ne_zero
    intro h0
    apply hst
    funext i
    have key : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact key _ _ (congrFun h0 i)

end Characters

/-! ### Definitions -/

section Defs

variable {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]

/-- The probability of an odd set under the address law `μ`. -/
noncomputable def oddMass (μ : E → ℝ) (odd : E → Vec ι) (s : Vec ι) : ℝ :=
  ∑ e, if odd e = s then μ e else 0

/-- The correlation of a protocol with the target bit: the address tuple has
law `μ`, the table is uniform and independent. -/
noncomputable def corr (μ : E → ℝ) (odd : E → Vec ι) (P : Proto E (Vec ι)) : ℝ :=
  |∑ e, μ e * ((∑ g : Vec ι, sgn (P.run e g) * sgn (odd e ⬝ᵥ g)) / (Fintype.card (Vec ι) : ℝ))|

/-- The optimal correlation `C_*(0,r,q)` with `r` forward and `q` feedback bits
and no probes. -/
noncomputable def optCorr (μ : E → ℝ) (odd : E → Vec ι) (r q : ℕ) : ℝ :=
  sSup {c | ∃ P : Proto E (Vec ι), P.fwd ≤ r ∧ P.fb ≤ q ∧ corr μ odd P = c}

/-- Weighted correlation sum over a set of tables. -/
noncomputable def phi (odd : E → Vec ι) (P : Proto E (Vec ι)) (w : E → ℝ)
    (T : Finset (Vec ι)) : ℝ :=
  ∑ e, w e * ∑ g ∈ T, sgn (P.run e g) * chi (odd e) g

/-- The sum of the squared odd-set masses of a weight, written over pairs. -/
noncomputable def qd (odd : E → Vec ι) (w : E → ℝ) : ℝ :=
  ∑ e, ∑ e', if odd e = odd e' then w e * w e' else 0

/-- The weighted character sum at a table. -/
noncomputable def dsum (odd : E → Vec ι) (w : E → ℝ) (g : Vec ι) : ℝ :=
  ∑ e, w e * chi (odd e) g

end Defs

/-- `A` is a set of `K` largest values of `p` (all of them if there are fewer
than `K` points). -/
def IsTop {α : Type} [Fintype α] (p : α → ℝ) (K : ℕ) (A : Finset α) : Prop :=
  A.card = min K (Fintype.card α) ∧ ∀ s ∈ A, ∀ s' ∉ A, p s' ≤ p s

/-! ### The upper bound -/

section Upper

variable {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem oddMass_nonneg (μ : E → ℝ) (hμ : ∀ e, 0 ≤ μ e) (odd : E → Vec ι) (s : Vec ι) :
    0 ≤ oddMass μ odd s :=
  Finset.sum_nonneg fun e _ => by
    split_ifs
    exacts [hμ e, le_rfl]

theorem sum_mul_comp_odd (μ : E → ℝ) (odd : E → Vec ι) (h : Vec ι → ℝ) :
    ∑ e, μ e * h (odd e) = ∑ s, oddMass μ odd s * h s := by
  simp only [oddMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [DecidableEq ι] in
theorem sum_head (μ : E → ℝ) (odd : E → Vec ι) (A : Finset (Vec ι)) :
    ∑ e, (if odd e ∈ A then μ e else 0) = ∑ s ∈ A, oddMass μ odd s := by
  simp only [oddMass]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => (Finset.sum_ite_eq A (odd e) (fun _ => μ e)).symm

theorem qd_eq (odd : E → Vec ι) (w : E → ℝ) : qd odd w = ∑ s : Vec ι, oddMass w odd s ^ 2 := by
  symm
  simp only [oddMass, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp only [qd]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_ite, mul_zero]
  exact if_congr eq_comm rfl rfl

omit [DecidableEq ι] in
theorem oddMass_tail (μ : E → ℝ) (odd : E → Vec ι) (A : Finset (Vec ι)) (s : Vec ι) :
    oddMass (fun e => if odd e ∈ A then 0 else μ e) odd s =
      if s ∈ A then 0 else oddMass μ odd s := by
  unfold oddMass
  by_cases hs : s ∈ A
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h1 : odd e = s
    · have h2 : odd e ∈ A := h1 ▸ hs
      simp [h2]
    · simp [h1]
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : odd e = s
    · have h2 : odd e ∉ A := h1 ▸ hs
      simp [h2]
    · simp [h1]

theorem qd_tail (μ : E → ℝ) (odd : E → Vec ι) (A : Finset (Vec ι)) :
    qd odd (fun e => if odd e ∈ A then 0 else μ e) = ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2 := by
  have h := Finset.sum_add_sum_compl A
    (fun s => oddMass (fun e => if odd e ∈ A then 0 else μ e) odd s ^ 2)
  have h1 : ∑ s ∈ A, oddMass (fun e => if odd e ∈ A then 0 else μ e) odd s ^ 2 = 0 :=
    Finset.sum_eq_zero fun s hs => by
      rw [oddMass_tail]
      simp [hs]
  have h2 : ∑ s ∈ Aᶜ, oddMass (fun e => if odd e ∈ A then 0 else μ e) odd s ^ 2 =
      ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2 :=
    Finset.sum_congr rfl fun s hs => by
      rw [oddMass_tail]
      simp [Finset.mem_compl.mp hs]
  rw [qd_eq, ← h, h1, h2, zero_add]

theorem sum_dsum_sq (odd : E → Vec ι) (w : E → ℝ) :
    ∑ g : Vec ι, dsum odd w g ^ 2 = (Fintype.card (Vec ι) : ℝ) * qd odd w := by
  simp only [dsum, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp only [qd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have h : ∑ g : Vec ι, w e * chi (odd e) g * (w e' * chi (odd e') g) =
      w e * w e' * ∑ g : Vec ι, chi (odd e) g * chi (odd e') g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [h, sum_chi_mul_chi]
  split_ifs <;> ring

theorem phi_leaf_sq (odd : E → Vec ι) (out : Vec ι → ZMod 2) (w : E → ℝ) (T : Finset (Vec ι)) :
    phi odd (Proto.leaf out) w T ^ 2 ≤
      (Fintype.card (Vec ι) : ℝ) * (T.card : ℝ) * qd odd w := by
  have h1 : phi odd (Proto.leaf out) w T = ∑ g ∈ T, sgn (out g) * dsum odd w g := by
    simp only [phi, Proto.run, dsum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => by ring
  have h2 : ∑ g ∈ T, sgn (out g) ^ 2 = (T.card : ℝ) := by
    simp only [pow_two, sgn_mul_self, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∑ g ∈ T, dsum odd w g ^ 2 ≤ ∑ g : Vec ι, dsum odd w g ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  calc phi odd (Proto.leaf out) w T ^ 2 = (∑ g ∈ T, sgn (out g) * dsum odd w g) ^ 2 := by rw [h1]
    _ ≤ (∑ g ∈ T, sgn (out g) ^ 2) * ∑ g ∈ T, dsum odd w g ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (T.card : ℝ) * ((Fintype.card (Vec ι) : ℝ) * qd odd w) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left (h3.trans_eq (sum_dsum_sq odd w)) (Nat.cast_nonneg _)
    _ = _ := by ring

omit [DecidableEq ι] in
theorem phi_enc (odd : E → Vec ι) (f : E → Bool) (l r : Proto E (Vec ι)) (w : E → ℝ)
    (T : Finset (Vec ι)) :
    phi odd (Proto.enc f l r) w T =
      phi odd l (fun e => if f e then 0 else w e) T +
        phi odd r (fun e => if f e then w e else 0) T := by
  simp only [phi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : f e <;> simp [Proto.run, h]

omit [DecidableEq ι] in
theorem phi_dec (odd : E → Vec ι) (f : Vec ι → Bool) (l r : Proto E (Vec ι)) (w : E → ℝ)
    (T : Finset (Vec ι)) :
    phi odd (Proto.dec f l r) w T =
      phi odd l w (T.filter fun g => ¬ f g = true) +
        phi odd r w (T.filter fun g => f g = true) := by
  simp only [phi, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not T (fun g => f g = true), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun g hg => ?_
    have hg' := (Finset.mem_filter.mp hg).2
    simp [Proto.run, hg']
  · refine Finset.sum_congr rfl fun g hg => ?_
    have hg' := (Finset.mem_filter.mp hg).2
    simp [Proto.run, hg']

omit [DecidableEq ι] in
theorem phi_add (odd : E → Vec ι) (P : Proto E (Vec ι)) (w₁ w₂ : E → ℝ) (T : Finset (Vec ι)) :
    phi odd P (fun e => w₁ e + w₂ e) T = phi odd P w₁ T + phi odd P w₂ T := by
  simp only [phi, add_mul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem qd_split (odd : E → Vec ι) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (f : E → Bool) :
    qd odd (fun e => if f e then 0 else w e) + qd odd (fun e => if f e then w e else 0) ≤
      qd odd w := by
  simp only [qd, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => ?_
  split_ifs <;> nlinarith [mul_nonneg (hw e) (hw e')]

theorem enc_arith (x y q0 q1 Q C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (h0 : x ^ 2 ≤ c * (C * q0))
    (h1 : y ^ 2 ≤ c * (C * q1)) (hq : q0 + q1 ≤ Q) : (x + y) ^ 2 ≤ 2 * c * (C * Q) := by
  have h2 : c * (C * (q0 + q1)) ≤ c * (C * Q) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hC) hc
  nlinarith [sq_nonneg (x - y)]

theorem dec_arith (x y Q N c0 c1 c : ℝ) (h0 : x ^ 2 ≤ c * (N * c0 * Q))
    (h1 : y ^ 2 ≤ c * (N * c1 * Q)) : (x + y) ^ 2 ≤ 2 * c * (N * (c0 + c1) * Q) := by
  nlinarith [sq_nonneg (x - y)]

/-- The rectangle bound, by induction on the protocol tree: on a set `T` of
tables and for nonnegative weights `w` on encoder inputs. -/
theorem phi_sq_le (odd : E → Vec ι) : ∀ (P : Proto E (Vec ι)) (a b : ℕ), P.fwd ≤ a → P.fb ≤ b →
    ∀ (w : E → ℝ), (∀ e, 0 ≤ w e) → ∀ T : Finset (Vec ι),
      phi odd P w T ^ 2 ≤
        (2 : ℝ) ^ a * 2 ^ b * ((Fintype.card (Vec ι) : ℝ) * (T.card : ℝ) * qd odd w) := by
  intro P
  induction P with
  | leaf out =>
    intro a b _ _ w _ T
    have h := phi_leaf_sq odd out w T
    have hX : 0 ≤ (Fintype.card (Vec ι) : ℝ) * (T.card : ℝ) * qd odd w :=
      le_trans (sq_nonneg _) h
    have h1 : (1 : ℝ) ≤ 2 ^ a * 2 ^ b :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    exact h.trans (le_mul_of_one_le_left hX h1)
  | enc f l r ihl ihr =>
    intro a b ha hb w hw T
    simp only [Proto.fwd, Proto.fb] at ha hb
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h0 := ihl a' b (by omega) (by omega) (fun e => if f e then 0 else w e)
      (fun e => by
        show 0 ≤ (if f e then 0 else w e)
        split_ifs
        exacts [le_rfl, hw e]) T
    have h1 := ihr a' b (by omega) (by omega) (fun e => if f e then w e else 0)
      (fun e => by
        show 0 ≤ (if f e then w e else 0)
        split_ifs
        exacts [hw e, le_rfl]) T
    have hq := qd_split odd w hw f
    have hC : (0 : ℝ) ≤ (Fintype.card (Vec ι) : ℝ) * (T.card : ℝ) := by positivity
    have hc : (0 : ℝ) ≤ 2 ^ a' * 2 ^ b := by positivity
    have key := enc_arith _ _ _ _ _ _ _ hC hc h0 h1 hq
    rw [phi_enc]
    refine key.trans_eq ?_
    ring
  | dec f l r ihl ihr =>
    intro a b ha hb w hw T
    simp only [Proto.fwd, Proto.fb] at ha hb
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h0 := ihl a b' (by omega) (by omega) w hw (T.filter fun g => ¬ f g = true)
    have h1 := ihr a b' (by omega) (by omega) w hw (T.filter fun g => f g = true)
    have hT : ((T.filter fun g => ¬ f g = true).card : ℝ) + ((T.filter fun g => f g = true).card : ℝ)
        = (T.card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := T) (fun g => f g = true)
      rw [← h]
      push_cast
      ring
    have key := dec_arith _ _ _ _ _ _ _ h0 h1
    rw [hT] at key
    rw [phi_dec]
    refine key.trans_eq ?_
    ring

theorem abs_phi_le (odd : E → Vec ι) (P : Proto E (Vec ι)) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (T : Finset (Vec ι)) : |phi odd P w T| ≤ (∑ e, w e) * (Fintype.card (Vec ι) : ℝ) := by
  calc |phi odd P w T| ≤ ∑ e, |w e * ∑ g ∈ T, sgn (P.run e g) * chi (odd e) g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, w e * (Fintype.card (Vec ι) : ℝ) := Finset.sum_le_sum fun e _ => by
        rw [abs_mul, abs_of_nonneg (hw e)]
        refine mul_le_mul_of_nonneg_left ?_ (hw e)
        calc |∑ g ∈ T, sgn (P.run e g) * chi (odd e) g|
            ≤ ∑ g ∈ T, |sgn (P.run e g) * chi (odd e) g| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ _g ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun g _ => by
              rw [abs_mul, chi, abs_sgn, abs_sgn, mul_one]
          _ = (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (Fintype.card (Vec ι) : ℝ) := by exact_mod_cast Finset.card_le_univ T
    _ = _ := by rw [Finset.sum_mul]

theorem corr_eq (μ : E → ℝ) (odd : E → Vec ι) (P : Proto E (Vec ι)) :
    corr μ odd P = |phi odd P μ Finset.univ| / (Fintype.card (Vec ι) : ℝ) := by
  have hN : (0 : ℝ) ≤ (Fintype.card (Vec ι) : ℝ) := Nat.cast_nonneg _
  have h : |phi odd P μ Finset.univ| / (Fintype.card (Vec ι) : ℝ) =
      |phi odd P μ Finset.univ / (Fintype.card (Vec ι) : ℝ)| := by
    rw [abs_div, abs_of_nonneg hN]
  rw [h]
  simp only [corr, phi, chi]
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => (mul_div_assoc _ _ _).symm

theorem corr_le_one (μ : E → ℝ) (hμ0 : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e = 1) (odd : E → Vec ι)
    (P : Proto E (Vec ι)) : corr μ odd P ≤ 1 := by
  have hNpos : (0 : ℝ) < (Fintype.card (Vec ι) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [corr_eq, div_le_one hNpos]
  have := abs_phi_le odd P μ hμ0 Finset.univ
  rwa [hμ1, one_mul] at this

/-- **Theorem 11, upper bound.** Every protocol with at most `r` forward bits
and at most `q` feedback bits has correlation at most `H + 2 ^ (q / 2) * T`, and
at most `1`. Here `A` is any set of odd sets; the paper takes `2 ^ r` largest
ones. -/
theorem corr_le (μ : E → ℝ) (hμ0 : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e = 1) (odd : E → Vec ι)
    (A : Finset (Vec ι)) (r q : ℕ) (P : Proto E (Vec ι)) (hr : P.fwd ≤ r) (hq : P.fb ≤ q) :
    corr μ odd P ≤ min 1 (∑ s ∈ A, oddMass μ odd s +
      (2 : ℝ) ^ ((q : ℝ) / 2) * √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) := by
  have hNpos : (0 : ℝ) < (Fintype.card (Vec ι) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine le_min (corr_le_one μ hμ0 hμ1 odd P) ?_
  rw [corr_eq]
  have hμ : μ = fun e => (if odd e ∈ A then μ e else 0) + (if odd e ∈ A then 0 else μ e) := by
    funext e
    split_ifs <;> simp
  have hsplit : phi odd P μ Finset.univ =
      phi odd P (fun e => if odd e ∈ A then μ e else 0) Finset.univ +
        phi odd P (fun e => if odd e ∈ A then 0 else μ e) Finset.univ := by
    conv_lhs => rw [hμ]
    exact phi_add odd P _ _ _
  have hA := abs_phi_le odd P (fun e => if odd e ∈ A then μ e else 0)
    (fun e => by
      show 0 ≤ (if odd e ∈ A then μ e else 0)
      split_ifs
      exacts [hμ0 e, le_rfl]) Finset.univ
  rw [sum_head] at hA
  have ht2 := phi_sq_le odd P r q hr hq (fun e => if odd e ∈ A then 0 else μ e)
    (fun e => by
      show 0 ≤ (if odd e ∈ A then 0 else μ e)
      split_ifs
      exacts [le_rfl, hμ0 e]) Finset.univ
  rw [qd_tail, Finset.card_univ] at ht2
  have ht := Real.abs_le_sqrt ht2
  have hpow : (2 : ℝ) ^ ((q : ℝ) / 2) = √((2 : ℝ) ^ q) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hrew : √((2 : ℝ) ^ r * 2 ^ q * ((Fintype.card (Vec ι) : ℝ) * (Fintype.card (Vec ι) : ℝ) *
      ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) =
      (Fintype.card (Vec ι) : ℝ) *
        ((2 : ℝ) ^ ((q : ℝ) / 2) * √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) := by
    rw [hpow, show (2 : ℝ) ^ r * 2 ^ q * ((Fintype.card (Vec ι) : ℝ) * (Fintype.card (Vec ι) : ℝ) *
        ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2) = (Fintype.card (Vec ι) : ℝ) ^ 2 *
        ((2 : ℝ) ^ q * ((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le, Real.sqrt_mul (by positivity)]
  rw [hrew] at ht
  rw [div_le_iff₀ hNpos, hsplit]
  calc |phi odd P (fun e => if odd e ∈ A then μ e else 0) Finset.univ +
        phi odd P (fun e => if odd e ∈ A then 0 else μ e) Finset.univ|
      ≤ |phi odd P (fun e => if odd e ∈ A then μ e else 0) Finset.univ| +
        |phi odd P (fun e => if odd e ∈ A then 0 else μ e) Finset.univ| := abs_add_le _ _
    _ ≤ _ := by linarith

end Upper

/-! ### Random signs: second and fourth moments -/

section Khintchine

variable {S : Type} [Fintype S] [DecidableEq S]

/-- A signed sum over a set of indices. -/
noncomputable def rsum (a : S → ℝ) (J : Finset S) (ε : S → Bool) : ℝ :=
  ∑ s ∈ J, sg (ε s) * a s

/-- Flip one sign. -/
def flip (j : S) (ε : S → Bool) : S → Bool := Function.update ε j (!ε j)

omit [Fintype S] in
theorem flip_flip (j : S) (ε : S → Bool) : flip j (flip j ε) = ε := by
  funext s
  by_cases h : s = j
  · subst h
    simp [flip]
  · simp [flip, h]

/-- Flipping one sign, as a permutation of the sign assignments. -/
def flipEquiv (j : S) : (S → Bool) ≃ (S → Bool) :=
  ⟨flip j, flip j, flip_flip j, flip_flip j⟩

theorem sum_sg_mul_eq_zero (j : S) (h : (S → Bool) → ℝ) (hh : ∀ ε, h (flip j ε) = h ε) :
    ∑ ε : S → Bool, sg (ε j) * h ε = 0 := by
  have e := Equiv.sum_comp (flipEquiv j) (fun ε => sg (ε j) * h ε)
  have e2 : ∀ ε : S → Bool, sg ((flipEquiv j ε) j) * h (flipEquiv j ε) = -(sg (ε j) * h ε) := by
    intro ε
    change sg (flip j ε j) * h (flip j ε) = _
    rw [hh]
    have h1 : flip j ε j = !ε j := by simp [flip]
    rw [h1]
    cases ε j <;> simp [sg]
  simp only [e2, Finset.sum_neg_distrib] at e
  linarith

omit [Fintype S] in
theorem rsum_flip (a : S → ℝ) (J : Finset S) (j : S) (hj : j ∉ J) (ε : S → Bool) :
    rsum a J (flip j ε) = rsum a J ε := by
  refine Finset.sum_congr rfl fun s hs => ?_
  have hne : s ≠ j := fun h => hj (h ▸ hs)
  simp [flip, hne]

theorem moments (a : S → ℝ) (J : Finset S) :
    ∑ ε : S → Bool, rsum a J ε ^ 2 = (Fintype.card (S → Bool) : ℝ) * ∑ s ∈ J, a s ^ 2 ∧
    ∑ ε : S → Bool, rsum a J ε ^ 4 ≤
      3 * (Fintype.card (S → Bool) : ℝ) * (∑ s ∈ J, a s ^ 2) ^ 2 := by
  induction J using Finset.induction_on with
  | empty => simp [rsum]
  | insert j J hj ih =>
    obtain ⟨ih2, ih4⟩ := ih
    have hR : ∀ ε, rsum a (insert j J) ε = sg (ε j) * a j + rsum a J ε := fun ε => by
      simp only [rsum]
      rw [Finset.sum_insert hj]
    have hinv := rsum_flip a J j hj
    have z1 : ∑ ε : S → Bool, sg (ε j) * rsum a J ε = 0 := sum_sg_mul_eq_zero j (rsum a J) hinv
    have z3 : ∑ ε : S → Bool, sg (ε j) * rsum a J ε ^ 3 = 0 :=
      sum_sg_mul_eq_zero j (fun ε => rsum a J ε ^ 3) (fun ε => by simp only [hinv])
    have p2 : ∀ ε, rsum a (insert j J) ε ^ 2 =
        a j ^ 2 + rsum a J ε ^ 2 + 2 * a j * (sg (ε j) * rsum a J ε) := by
      intro ε
      rw [hR]
      linear_combination (a j ^ 2) * sg_mul_self (ε j)
    have p4 : ∀ ε, rsum a (insert j J) ε ^ 4 =
        a j ^ 4 + 6 * a j ^ 2 * rsum a J ε ^ 2 + rsum a J ε ^ 4 +
          4 * a j ^ 3 * (sg (ε j) * rsum a J ε) + 4 * a j * (sg (ε j) * rsum a J ε ^ 3) := by
      intro ε
      rw [hR]
      linear_combination ((sg (ε j) ^ 2 + 1) * a j ^ 4 + 4 * sg (ε j) * a j ^ 3 * rsum a J ε +
        6 * a j ^ 2 * rsum a J ε ^ 2) * sg_mul_self (ε j)
    have s2 : ∑ ε : S → Bool, rsum a (insert j J) ε ^ 2 =
        ∑ _ε : S → Bool, a j ^ 2 + ∑ ε : S → Bool, rsum a J ε ^ 2 +
          2 * a j * ∑ ε : S → Bool, sg (ε j) * rsum a J ε := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ε _ => p2 ε
    have s4 : ∑ ε : S → Bool, rsum a (insert j J) ε ^ 4 =
        ∑ _ε : S → Bool, a j ^ 4 + 6 * a j ^ 2 * ∑ ε : S → Bool, rsum a J ε ^ 2 +
          ∑ ε : S → Bool, rsum a J ε ^ 4 + 4 * a j ^ 3 * ∑ ε : S → Bool, sg (ε j) * rsum a J ε +
          4 * a j * ∑ ε : S → Bool, sg (ε j) * rsum a J ε ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ε _ => p4 ε
    have hM : (0 : ℝ) ≤ (Fintype.card (S → Bool) : ℝ) := Nat.cast_nonneg _
    constructor
    · rw [s2, z1, ih2, Finset.sum_insert hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    · rw [s4, z1, z3, ih2, Finset.sum_insert hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h4 : (0 : ℝ) ≤ (Fintype.card (S → Bool) : ℝ) * a j ^ 4 :=
        mul_nonneg hM (by positivity)
      nlinarith [ih4, h4]

/-- The first-moment bound for random signs, from the second and fourth
moments: `E |∑ ε_s a_s| ≥ (∑ a_s ^ 2) ^ (1/2) / √3`. -/
theorem khintchine (a : S → ℝ) :
    (Fintype.card (S → Bool) : ℝ) * √(∑ s, a s ^ 2) / √3 ≤
      ∑ ε : S → Bool, |∑ s, sg (ε s) * a s| := by
  change _ ≤ ∑ ε : S → Bool, |rsum a Finset.univ ε|
  obtain ⟨h2, h4⟩ := moments a Finset.univ
  have hM0 : (0 : ℝ) ≤ (Fintype.card (S → Bool) : ℝ) := Nat.cast_nonneg _
  have hv0 : 0 ≤ ∑ s, a s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 ≤ ∑ ε : S → Bool, |rsum a Finset.univ ε| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  generalize (Fintype.card (S → Bool) : ℝ) = M at h2 h4 hM0 ⊢
  generalize ∑ s, a s ^ 2 = v at h2 h4 hv0 ⊢
  generalize hSg : ∑ ε : S → Bool, |rsum a Finset.univ ε| = Sg at hpos ⊢
  rcases hv0.eq_or_lt with hz | hvpos
  · rw [← hz, Real.sqrt_zero, mul_zero, zero_div]
    exact hpos
  have hu : 0 < √v := Real.sqrt_pos.mpr hvpos
  have hvu : v = √v ^ 2 := (Real.sq_sqrt hv0).symm
  generalize √v = u at hu hvu ⊢
  have h33 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  generalize √(3 : ℝ) = c at h3 h33 ⊢
  have hτ : 0 < c * u := mul_pos h3 hu
  have pt : ∀ x : ℝ, 3 * x ^ 2 * (c * u) ^ 2 - x ^ 4 ≤ 2 * (c * u) ^ 3 * |x| := by
    intro x
    have key : 0 ≤ |x| * (|x| - c * u) ^ 2 * (|x| + 2 * (c * u)) :=
      mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg _)) (by linarith [abs_nonneg x])
    have e2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have e4 : x ^ 4 = |x| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    rw [e2, e4]
    nlinarith [key]
  have hsum : 3 * (c * u) ^ 2 * (M * v) - 3 * M * v ^ 2 ≤ 2 * (c * u) ^ 3 * Sg := by
    calc 3 * (c * u) ^ 2 * (M * v) - 3 * M * v ^ 2
        ≤ 3 * (c * u) ^ 2 * ∑ ε : S → Bool, rsum a Finset.univ ε ^ 2 -
          ∑ ε : S → Bool, rsum a Finset.univ ε ^ 4 := by
          rw [h2]
          linarith [h4]
      _ = ∑ ε : S → Bool, (3 * rsum a Finset.univ ε ^ 2 * (c * u) ^ 2 -
            rsum a Finset.univ ε ^ 4) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ε : S → Bool, 2 * (c * u) ^ 3 * |rsum a Finset.univ ε| :=
          Finset.sum_le_sum fun ε _ => pt _
      _ = 2 * (c * u) ^ 3 * Sg := by rw [← hSg, Finset.mul_sum]
  rw [div_le_iff₀ h3]
  have h6 : 6 * u ^ 3 * (M * u) ≤ 6 * u ^ 3 * (Sg * c) := by
    have e1 : 3 * (c * u) ^ 2 * (M * v) - 3 * M * v ^ 2 = 6 * u ^ 3 * (M * u) := by
      rw [hvu]
      linear_combination (3 * u ^ 4 * M) * h33
    have e2 : 2 * (c * u) ^ 3 * Sg = 6 * u ^ 3 * (Sg * c) := by
      linear_combination (2 * c * u ^ 3 * Sg) * h33
    rw [e1, e2] at hsum
    exact hsum
  exact le_of_mul_le_mul_left h6 (by positivity)

end Khintchine

/-! ### The lower bound: bins and public signs -/

section Lower

variable {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]

/-- The real sign used by the decoder. -/
noncomputable def sgnR (F : ℝ) : ℝ := if 0 ≤ F then 1 else -1

theorem sgnR_mul (F : ℝ) : sgnR F * F = |F| := by
  unfold sgnR
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (not_le.mp h)]

/-- The decoder's output bit: the sign of `F` times the sign sent by the
encoder. -/
noncomputable def outBit (F : ℝ) (σ : Bool) : ZMod 2 :=
  if 0 ≤ F then (if σ then 1 else 0) else (if σ then 0 else 1)

theorem sgn_outBit (F : ℝ) (σ : Bool) : sgn (outBit F σ) = sgnR F * sg σ := by
  unfold outBit sgnR
  by_cases h : 0 ≤ F <;> cases σ <;> simp [h, sgn_zero, sgn_one, sg]

/-- The decoder's statistic for a bin: the signed weighted character sum. -/
noncomputable def binF {B : Type} [DecidableEq B] (μ : E → ℝ) (odd : E → Vec ι)
    (β : Vec ι → B) (ε : Vec ι → Bool) (t : B) (g : Vec ι) : ℝ :=
  ∑ s, if β s = t then sg (ε s) * oddMass μ odd s * chi s g else 0

/-- The protocol of the lower bound: the encoder sends the bin of its odd set
and its public sign; the decoder multiplies that sign by the sign of the bin
statistic. -/
noncomputable def lbProto (μ : E → ℝ) (odd : E → Vec ι) {k : ℕ}
    (β : Vec ι → (Fin k → Bool)) (ε : Vec ι → Bool) : Proto E (Vec ι) :=
  Proto.encSend k (fun e => β (odd e)) fun t =>
    Proto.enc (fun e => ε (odd e))
      (Proto.leaf fun g => outBit (binF μ odd β ε t g) false)
      (Proto.leaf fun g => outBit (binF μ odd β ε t g) true)

theorem lbProto_run (μ : E → ℝ) (odd : E → Vec ι) {k : ℕ} (β : Vec ι → (Fin k → Bool))
    (ε : Vec ι → Bool) (e : E) (g : Vec ι) :
    (lbProto μ odd β ε).run e g = outBit (binF μ odd β ε (β (odd e)) g) (ε (odd e)) := by
  unfold lbProto
  rw [Proto.run_encSend]
  simp only [Proto.run]
  by_cases h : ε (odd e) = true <;> simp [h]

theorem lbProto_fwd (μ : E → ℝ) (odd : E → Vec ι) {k : ℕ} (β : Vec ι → (Fin k → Bool))
    (ε : Vec ι → Bool) : (lbProto μ odd β ε).fwd ≤ k + 1 :=
  Proto.fwd_encSend_le k _ _ 1 (fun t => by simp [Proto.fwd])

theorem lbProto_fb (μ : E → ℝ) (odd : E → Vec ι) {k : ℕ} (β : Vec ι → (Fin k → Bool))
    (ε : Vec ι → Bool) : (lbProto μ odd β ε).fb = 0 :=
  Nat.le_zero.mp (Proto.fb_encSend_le k _ _ 0 (fun t => by simp [Proto.fb]))

/-- The correlation of the bin protocol is the average over tables of the sum
of the absolute bin statistics. -/
theorem corr_lb (μ : E → ℝ) (odd : E → Vec ι) {k : ℕ} (β : Vec ι → (Fin k → Bool))
    (ε : Vec ι → Bool) :
    (∑ g : Vec ι, ∑ t, |binF μ odd β ε t g|) / (Fintype.card (Vec ι) : ℝ) ≤
      corr μ odd (lbProto μ odd β ε) := by
  unfold corr
  refine le_trans (le_of_eq ?_) (le_abs_self _)
  have h1 : ∑ e, μ e * ((∑ g : Vec ι, sgn ((lbProto μ odd β ε).run e g) * sgn (odd e ⬝ᵥ g)) /
        (Fintype.card (Vec ι) : ℝ)) =
      ∑ e, μ e * ((∑ g : Vec ι, sgn (outBit (binF μ odd β ε (β (odd e)) g) (ε (odd e))) *
        chi (odd e) g) / (Fintype.card (Vec ι) : ℝ)) :=
    Finset.sum_congr rfl fun e _ => by simp only [lbProto_run, chi]
  rw [h1]
  refine Eq.trans ?_ (sum_mul_comp_odd μ odd (fun s =>
    (∑ g : Vec ι, sgn (outBit (binF μ odd β ε (β s) g) (ε s)) * chi s g) /
      (Fintype.card (Vec ι) : ℝ))).symm
  have h2 : ∀ s : Vec ι, oddMass μ odd s *
      ((∑ g : Vec ι, sgn (outBit (binF μ odd β ε (β s) g) (ε s)) * chi s g) /
        (Fintype.card (Vec ι) : ℝ)) =
      (∑ g : Vec ι, oddMass μ odd s * (sgn (outBit (binF μ odd β ε (β s) g) (ε s)) * chi s g)) /
        (Fintype.card (Vec ι) : ℝ) := fun s => by
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => h2 s), ← Finset.sum_div]
  congr 1
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun g _ => ?_
  have e1 : ∀ s : Vec ι,
      oddMass μ odd s * (sgn (outBit (binF μ odd β ε (β s) g) (ε s)) * chi s g) =
      ∑ t, if β s = t then
        oddMass μ odd s * (sgn (outBit (binF μ odd β ε t g) (ε s)) * chi s g) else 0 := by
    intro s
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => e1 s), Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc |binF μ odd β ε t g| = sgnR (binF μ odd β ε t g) * binF μ odd β ε t g := (sgnR_mul _).symm
    _ = ∑ s, sgnR (binF μ odd β ε t g) *
          (if β s = t then sg (ε s) * oddMass μ odd s * chi s g else 0) := by
        rw [← Finset.mul_sum]
        rfl
    _ = _ := Finset.sum_congr rfl fun s _ => by
        split_ifs
        · rw [sgn_outBit]
          ring
        · rw [mul_zero]

/-- Some public sign assignment does at least as well as the average. -/
theorem exists_signs (μ : E → ℝ) (odd : E → Vec ι) {B : Type} [Fintype B] [DecidableEq B]
    (β : Vec ι → B) :
    ∃ ε : Vec ι → Bool, (Fintype.card (Vec ι) : ℝ) *
        ((∑ t, √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0)) / √3) ≤
      ∑ g : Vec ι, ∑ t, |binF μ odd β ε t g| := by
  have kh : ∀ (g : Vec ι) (t : B),
      (Fintype.card (Vec ι → Bool) : ℝ) * √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0) / √3 ≤
        ∑ ε : Vec ι → Bool, |binF μ odd β ε t g| := by
    intro g t
    have h : (Fintype.card (Vec ι → Bool) : ℝ) *
        √(∑ s, (if β s = t then oddMass μ odd s * chi s g else 0) ^ 2) / √3 ≤
        ∑ ε : Vec ι → Bool,
          |∑ s, sg (ε s) * (if β s = t then oddMass μ odd s * chi s g else 0)| :=
      khintchine _
    have e1 : ∑ s, (if β s = t then oddMass μ odd s * chi s g else 0) ^ 2 =
        ∑ s, if β s = t then oddMass μ odd s ^ 2 else 0 :=
      Finset.sum_congr rfl fun s _ => by
        split_ifs
        · rw [mul_pow, chi, pow_two (sgn _), sgn_mul_self, mul_one]
        · norm_num
    have e2 : ∀ ε : Vec ι → Bool,
        ∑ s, sg (ε s) * (if β s = t then oddMass μ odd s * chi s g else 0) =
          binF μ odd β ε t g := fun ε => by
      unfold binF
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · ring
      · rw [mul_zero]
    rw [e1] at h
    simp only [e2] at h
    exact h
  have e1 : ∑ _ε : Vec ι → Bool, (Fintype.card (Vec ι) : ℝ) *
        ((∑ t, √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0)) / √3) =
      ∑ _g : Vec ι, ∑ t, (Fintype.card (Vec ι → Bool) : ℝ) *
        √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0) / √3 := by
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hsum : ∑ _ε : Vec ι → Bool, (Fintype.card (Vec ι) : ℝ) *
        ((∑ t, √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0)) / √3) ≤
      ∑ ε : Vec ι → Bool, ∑ g : Vec ι, ∑ t, |binF μ odd β ε t g| := by
    rw [e1]
    refine le_of_le_of_eq ?_ Finset.sum_comm
    refine Finset.sum_le_sum fun g _ => ?_
    refine le_of_le_of_eq ?_ Finset.sum_comm
    exact Finset.sum_le_sum fun t _ => kh g t
  have hex : ∃ ε ∈ (Finset.univ : Finset (Vec ι → Bool)), _ ≤
      ∑ g : Vec ι, ∑ t, |binF μ odd β ε t g| :=
    Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  obtain ⟨ε, -, hε⟩ := hex
  exact ⟨ε, hε⟩

/-- The bin protocol with good public signs. -/
theorem lower_core (μ : E → ℝ) (odd : E → Vec ι) {k : ℕ} (β : Vec ι → (Fin k → Bool)) :
    ∃ P : Proto E (Vec ι), P.fwd ≤ k + 1 ∧ P.fb = 0 ∧
      (∑ t, √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0)) / √3 ≤ corr μ odd P := by
  have hNpos : (0 : ℝ) < (Fintype.card (Vec ι) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ε, hε⟩ := exists_signs μ odd β
  refine ⟨lbProto μ odd β ε, lbProto_fwd μ odd β ε, lbProto_fb μ odd β ε,
    le_trans ?_ (corr_lb μ odd β ε)⟩
  rw [le_div_iff₀ hNpos]
  linarith

end Lower

/-! ### Sorting and cyclic bins -/

section Sorted

theorem sum_le_sum_of_top {α : Type} [DecidableEq α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (A B : Finset α) (hcard : B.card ≤ A.card) (htop : ∀ a ∈ A, ∀ a' ∉ A, f a' ≤ f a) :
    ∑ a ∈ B, f a ≤ ∑ a ∈ A, f a := by
  have hc : (B \ A).card ≤ (A \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    have h2 := Finset.card_sdiff_add_card_inter A B
    rw [Finset.inter_comm] at h2
    omega
  have hB := Finset.sum_inter_add_sum_sdiff B A f
  have hA := Finset.sum_inter_add_sum_sdiff A B f
  rw [Finset.inter_comm] at hA
  have key : ∑ a ∈ B \ A, f a ≤ ∑ a ∈ A \ B, f a := by
    rcases (A \ B).eq_empty_or_nonempty with he | hne
    · have h0 : B \ A = ∅ := by
        rw [he, Finset.card_empty] at hc
        exact Finset.card_eq_zero.mp (by omega)
      rw [h0, he]
    · obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image (A \ B) f hne
      have ha0A := (Finset.mem_sdiff.mp ha0).1
      calc ∑ a ∈ B \ A, f a ≤ (B \ A).card • f a0 :=
            Finset.sum_le_card_nsmul _ _ _ (fun a ha => htop a0 ha0A a (Finset.mem_sdiff.mp ha).2)
        _ ≤ (A \ B).card • f a0 := nsmul_le_nsmul_left (hf a0) hc
        _ ≤ ∑ a ∈ A \ B, f a := Finset.card_nsmul_le_sum _ _ _ (fun a ha => hmin a ha)
  linarith

variable {α : Type} [Fintype α]

theorem exists_sorted (p : α → ℝ) :
    ∃ σ : Fin (Fintype.card α) ≃ α, ∀ i j, i ≤ j → p (σ j) ≤ p (σ i) := by
  let e0 : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let f : Fin (Fintype.card α) → ℝ := fun i => -p (e0 i)
  refine ⟨(Tuple.sort f).trans e0, fun i j hij => ?_⟩
  have h := Tuple.monotone_sort f hij
  exact neg_le_neg_iff.mp h

theorem card_filter_idx (σ : Fin (Fintype.card α) ≃ α) (K : ℕ) :
    (Finset.univ.filter fun s : α => (σ.symm s : ℕ) < K).card = min K (Fintype.card α) := by
  rw [← Finset.card_range (min K (Fintype.card α))]
  refine Finset.card_bij (fun s _ => (σ.symm s : ℕ)) ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hs).2 (σ.symm s).isLt)
  · intro a _ b _ h
    exact σ.symm.injective (Fin.ext h)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨σ ⟨i, lt_of_lt_of_le hi' (min_le_right _ _)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [Equiv.symm_apply_apply]
      exact lt_of_lt_of_le hi' (min_le_left _ _)
    · simp only [Equiv.symm_apply_apply]

/-- Top sets exist, so Theorem 11 is not vacuous. -/
theorem exists_isTop (p : α → ℝ) (K : ℕ) : ∃ A : Finset α, IsTop p K A := by
  obtain ⟨σ, hσ⟩ := exists_sorted p
  refine ⟨Finset.univ.filter fun s : α => (σ.symm s : ℕ) < K, card_filter_idx σ K, ?_⟩
  intro s hs s' hs'
  have h1 : (σ.symm s : ℕ) < K := (Finset.mem_filter.mp hs).2
  have h2 : ¬ (σ.symm s' : ℕ) < K := fun h => hs' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h := hσ (σ.symm s) (σ.symm s') (Fin.le_def.mpr (by omega))
  simpa using h

/-- The sorted values as a sequence, padded by zeros. -/
noncomputable def Qseq (p : α → ℝ) (σ : Fin (Fintype.card α) ≃ α) (i : ℕ) : ℝ :=
  if h : i < Fintype.card α then p (σ ⟨i, h⟩) else 0

theorem Qseq_val (p : α → ℝ) (σ : Fin (Fintype.card α) ≃ α) (i : Fin (Fintype.card α)) :
    Qseq p σ i = p (σ i) := by
  simp [Qseq]

theorem Qseq_of_not_lt (p : α → ℝ) (σ : Fin (Fintype.card α) ≃ α) {i : ℕ}
    (h : ¬ i < Fintype.card α) : Qseq p σ i = 0 := by
  simp [Qseq, h]

theorem Qseq_nonneg (p : α → ℝ) (hp : ∀ s, 0 ≤ p s) (σ : Fin (Fintype.card α) ≃ α) (i : ℕ) :
    0 ≤ Qseq p σ i := by
  unfold Qseq
  split_ifs
  exacts [hp _, le_rfl]

theorem Qseq_antitone (p : α → ℝ) (hp : ∀ s, 0 ≤ p s) (σ : Fin (Fintype.card α) ≃ α)
    (hσ : ∀ i j, i ≤ j → p (σ j) ≤ p (σ i)) (i j : ℕ) (hij : i ≤ j) :
    Qseq p σ j ≤ Qseq p σ i := by
  by_cases hj : j < Fintype.card α
  · have hi : i < Fintype.card α := lt_of_le_of_lt hij hj
    rw [show Qseq p σ j = p (σ ⟨j, hj⟩) from Qseq_val p σ ⟨j, hj⟩,
      show Qseq p σ i = p (σ ⟨i, hi⟩) from Qseq_val p σ ⟨i, hi⟩]
    exact hσ _ _ (Fin.le_def.mpr hij)
  · rw [Qseq_of_not_lt p σ hj]
    exact Qseq_nonneg p hp σ i

theorem transfer (p : α → ℝ) (σ : Fin (Fintype.card α) ≃ α) (c : ℕ → Prop) [DecidablePred c]
    (F : ℝ → ℝ) (hF : F 0 = 0) (L : ℕ) (hL : Fintype.card α ≤ L) :
    ∑ s : α, (if c (σ.symm s : ℕ) then F (p s) else 0) =
      ∑ i ∈ (Finset.range L).filter c, F (Qseq p σ i) := by
  calc ∑ s : α, (if c (σ.symm s : ℕ) then F (p s) else 0)
      = ∑ i : Fin (Fintype.card α), (if c (i : ℕ) then F (Qseq p σ i) else 0) := by
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Equiv.symm_apply_apply, Qseq_val]
    _ = ∑ i ∈ Finset.range (Fintype.card α), (if c i then F (Qseq p σ i) else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if c i then F (Qseq p σ i) else 0) _
    _ = ∑ i ∈ Finset.range L, (if c i then F (Qseq p σ i) else 0) :=
        Finset.sum_subset (Finset.range_mono hL) fun i _ hi => by
          have hi' : ¬ i < Fintype.card α := by simpa using hi
          rw [Qseq_of_not_lt p σ hi', hF, ite_self]
    _ = _ := (Finset.sum_filter _ _).symm

end Sorted

/-- Every tail entry is dominated by an entry of a fixed residue class one block
earlier, and each such entry is used at most `k` times. -/
theorem bin_fiber (Q : ℕ → ℝ) (hQ : ∀ i j, i ≤ j → Q j ≤ Q i) (h0 : ∀ i, 0 ≤ Q i)
    (k L b : ℕ) (hk : 1 ≤ k) (hb : b < k) :
    ∑ i ∈ (Finset.range L).filter (fun i => k ≤ i), Q i ^ 2 ≤
      (k : ℝ) * ∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2 := by
  have hφ : ∀ i ∈ (Finset.range L).filter (fun i => k ≤ i),
      (i / k - 1) * k + b ∈ (Finset.range L).filter (fun i => i % k = b) ∧
        (i / k - 1) * k + b ≤ i ∧ ((i / k - 1) * k + b) / k + 1 = i / k := by
    intro i hi
    obtain ⟨hiL, hik⟩ := Finset.mem_filter.mp hi
    have hiL' := Finset.mem_range.mp hiL
    have hd : 1 ≤ i / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    obtain ⟨d, hd'⟩ : ∃ d, i / k = d + 1 := ⟨i / k - 1, by omega⟩
    have hmul : (d + 1) * k ≤ i := by
      rw [← hd']
      exact Nat.div_mul_le_self i k
    rw [Nat.succ_mul] at hmul
    have hφi : (i / k - 1) * k + b = b + d * k := by
      rw [hd', Nat.add_sub_cancel, Nat.add_comm]
    rw [hφi]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    · rw [Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hb, hd']
      omega
  calc ∑ i ∈ (Finset.range L).filter (fun i => k ≤ i), Q i ^ 2
      ≤ ∑ i ∈ (Finset.range L).filter (fun i => k ≤ i), Q ((i / k - 1) * k + b) ^ 2 :=
        Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (h0 i) (hQ _ _ (hφ i hi).2.1) 2
    _ = ∑ j ∈ (Finset.range L).filter (fun i => i % k = b),
          ∑ i ∈ ((Finset.range L).filter (fun i => k ≤ i)).filter
            (fun i => (i / k - 1) * k + b = j), Q ((i / k - 1) * k + b) ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => (hφ i hi).1) _).symm
    _ ≤ ∑ j ∈ (Finset.range L).filter (fun i => i % k = b), (k : ℝ) * Q j ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hcard : (((Finset.range L).filter (fun i => k ≤ i)).filter
            (fun i => (i / k - 1) * k + b = j)).card ≤ k := by
          refine le_trans (Finset.card_le_card
            (t := Finset.Ico ((j / k + 1) * k) ((j / k + 1) * k + k)) ?_) (by simp)
          intro i hi
          obtain ⟨his, hij⟩ := Finset.mem_filter.mp hi
          have h3 := (hφ i his).2.2
          rw [hij] at h3
          rw [Finset.mem_Ico, h3]
          refine ⟨Nat.div_mul_le_self i k, ?_⟩
          have h1 : k * (i / k) + i % k = i := Nat.div_add_mod i k
          have h2 : i % k < k := Nat.mod_lt i (by omega)
          rw [Nat.mul_comm (i / k) k]
          omega
        calc ∑ i ∈ ((Finset.range L).filter (fun i => k ≤ i)).filter
              (fun i => (i / k - 1) * k + b = j), Q ((i / k - 1) * k + b) ^ 2
            = ∑ _i ∈ ((Finset.range L).filter (fun i => k ≤ i)).filter
              (fun i => (i / k - 1) * k + b = j), Q j ^ 2 :=
              Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          _ = ((((Finset.range L).filter (fun i => k ≤ i)).filter
              (fun i => (i / k - 1) * k + b = j)).card : ℝ) * Q j ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * Q j ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

/-- The bin estimate in sorted coordinates: with `k` cyclic bins the sum of the
Euclidean norms of the bins is at least `(H + T) / 4`. -/
theorem bin_index (Q : ℕ → ℝ) (hQ : ∀ i j, i ≤ j → Q j ≤ Q i) (h0 : ∀ i, 0 ≤ Q i)
    (k L : ℕ) (hk : 1 ≤ k) (hL : 2 * k ≤ L) :
    (∑ i ∈ Finset.range (2 * k), Q i +
        √(2 * (k : ℝ) * ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2)) / 4 ≤
      ∑ b ∈ Finset.range k, √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hS0 : 0 ≤ ∑ b ∈ Finset.range k,
      √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have ht0 : 0 ≤ ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : ∑ i ∈ Finset.range (2 * k), Q i ≤ 2 * ∑ b ∈ Finset.range k,
      √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2) := by
    have h1 : ∑ b ∈ Finset.range k, Q b ≤ ∑ b ∈ Finset.range k,
        √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2) :=
      Finset.sum_le_sum fun b hb => by
        have hb' := Finset.mem_range.mp hb
        have hle : Q b ^ 2 ≤ ∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2 :=
          Finset.single_le_sum (f := fun i => Q i ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.mod_eq_of_lt hb'⟩)
        calc Q b = √(Q b ^ 2) := (Real.sqrt_sq (h0 b)).symm
          _ ≤ _ := Real.sqrt_le_sqrt hle
    have h2 : ∑ i ∈ Finset.range (2 * k), Q i =
        ∑ i ∈ Finset.range k, Q i + ∑ i ∈ Finset.range k, Q (k + i) := by
      rw [two_mul, Finset.sum_range_add]
    have h3 : ∑ i ∈ Finset.range k, Q (k + i) ≤ ∑ i ∈ Finset.range k, Q i :=
      Finset.sum_le_sum fun i _ => hQ _ _ (by omega)
    linarith
  have hb : (k : ℝ) * ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2 ≤
      (∑ b ∈ Finset.range k,
        √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2)) ^ 2 := by
    have htY : ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2 ≤
        ∑ i ∈ (Finset.range L).filter (fun i => k ≤ i), Q i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        simp only [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, by omega⟩) (fun _ _ _ => sq_nonneg _)
    have hu : ∀ b ∈ Finset.range k,
        √((∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2) / (k : ℝ)) ≤
          √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2) := fun b hb =>
      Real.sqrt_le_sqrt (by
        rw [div_le_iff₀ hkR]
        have := bin_fiber Q hQ h0 k L b hk (Finset.mem_range.mp hb)
        linarith)
    have h5 : (k : ℝ) *
        √((∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2) / (k : ℝ)) ≤
        ∑ b ∈ Finset.range k,
          √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2) := by
      calc (k : ℝ) * √((∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2) / (k : ℝ))
          = ∑ _b ∈ Finset.range k,
            √((∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2) / (k : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hu
    have e : ((k : ℝ) *
        √((∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2) / (k : ℝ))) ^ 2 =
        (k : ℝ) * ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg ht0 hkR.le)]
      field_simp
    rw [← e]
    exact pow_le_pow_left₀ (mul_nonneg hkR.le (Real.sqrt_nonneg _)) h5 2
  have hT : √(2 * (k : ℝ) * ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Q i ^ 2) ≤
      2 * ∑ b ∈ Finset.range k,
        √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [hb, sq_nonneg (∑ b ∈ Finset.range k,
      √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b), Q i ^ 2))]⟩
  linarith

/-! ### Theorem 11 -/

section Main

variable {E ι : Type} [Fintype E] [Fintype ι] [DecidableEq ι]

/-- **Theorem 11, lower bound.** For `r ≥ 1` some protocol with at most `r`
forward bits and no feedback has correlation at least `(H + T) / (4 √3)`, where
`A` is a set of `2 ^ r` largest odd-set probabilities. -/
theorem exists_corr_ge (μ : E → ℝ) (hμ0 : ∀ e, 0 ≤ μ e) (odd : E → Vec ι) (r : ℕ) (hr : 1 ≤ r)
    (A : Finset (Vec ι)) (hA : IsTop (oddMass μ odd) (2 ^ r) A) :
    ∃ P : Proto E (Vec ι), P.fwd ≤ r ∧ P.fb = 0 ∧
      (∑ s ∈ A, oddMass μ odd s + √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) / (4 * √3) ≤
        corr μ odd P := by
  have hp : ∀ s, 0 ≤ oddMass μ odd s := oddMass_nonneg μ hμ0 odd
  obtain ⟨σ, hσ⟩ := exists_sorted (oddMass μ odd)
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ (r - 1) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.one_le_two_pow
  have hK : 2 ^ r = 2 * k := by
    rw [hk, ← pow_succ', Nat.sub_add_cancel hr]
  have hcard : Fintype.card (Fin (r - 1) → Bool) = Fintype.card (Fin k) := by simp [hk]
  let eqv : (Fin (r - 1) → Bool) ≃ Fin k := Fintype.equivOfCardEq hcard
  let β : Vec ι → (Fin (r - 1) → Bool) := fun s =>
    eqv.symm ⟨(σ.symm s : ℕ) % k, Nat.mod_lt _ hk1⟩
  obtain ⟨P, hf, hb, hc⟩ := lower_core μ odd β
  refine ⟨P, by omega, hb, le_trans ?_ hc⟩
  have hQa := Qseq_antitone (oddMass μ odd) hp σ hσ
  have hQ0 := Qseq_nonneg (oddMass μ odd) hp σ
  obtain ⟨L, hL⟩ : ∃ L, L = Fintype.card (Vec ι) + 2 * k := ⟨_, rfl⟩
  have S1 : ∑ t, √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0) =
      ∑ b ∈ Finset.range k, √(∑ i ∈ (Finset.range L).filter (fun i => i % k = b),
        Qseq (oddMass μ odd) σ i ^ 2) := by
    calc ∑ t, √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0)
        = ∑ c : Fin k, √(∑ s, if β s = eqv.symm c then oddMass μ odd s ^ 2 else 0) :=
          (Equiv.sum_comp eqv.symm
            (fun t => √(∑ s, if β s = t then oddMass μ odd s ^ 2 else 0))).symm
      _ = ∑ c : Fin k, √(∑ i ∈ (Finset.range L).filter (fun i => i % k = (c : ℕ)),
            Qseq (oddMass μ odd) σ i ^ 2) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          congr 1
          refine Eq.trans ?_ (transfer (oddMass μ odd) σ (fun i => i % k = (c : ℕ))
            (fun x => x ^ 2) (by norm_num) L (by omega))
          refine Finset.sum_congr rfl fun s _ => ?_
          have hiff : β s = eqv.symm c ↔ (σ.symm s : ℕ) % k = (c : ℕ) := by
            simp only [β, eqv.symm.injective.eq_iff, Fin.ext_iff]
          exact if_congr hiff rfl rfl
      _ = _ := Fin.sum_univ_eq_sum_range (fun b => √(∑ i ∈ (Finset.range L).filter
            (fun i => i % k = b), Qseq (oddMass μ odd) σ i ^ 2)) k
  have hA'card := card_filter_idx σ (2 * k)
  have hA'top : ∀ s ∈ Finset.univ.filter (fun s : Vec ι => (σ.symm s : ℕ) < 2 * k),
      ∀ s' ∉ Finset.univ.filter (fun s : Vec ι => (σ.symm s : ℕ) < 2 * k),
        oddMass μ odd s' ≤ oddMass μ odd s := by
    intro s hs s' hs'
    have h1 : (σ.symm s : ℕ) < 2 * k := (Finset.mem_filter.mp hs).2
    have h2 : ¬ (σ.symm s' : ℕ) < 2 * k := fun h =>
      hs' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h := hσ (σ.symm s) (σ.symm s') (Fin.le_def.mpr (by omega))
    simpa using h
  have hcA : A.card = (Finset.univ.filter (fun s : Vec ι => (σ.symm s : ℕ) < 2 * k)).card := by
    rw [hA.1, hK, hA'card]
  have hH : ∑ s ∈ A, oddMass μ odd s ≤
      ∑ i ∈ Finset.range (2 * k), Qseq (oddMass μ odd) σ i := by
    calc ∑ s ∈ A, oddMass μ odd s
        ≤ ∑ s ∈ Finset.univ.filter (fun s : Vec ι => (σ.symm s : ℕ) < 2 * k), oddMass μ odd s :=
          sum_le_sum_of_top (oddMass μ odd) hp _ A hcA.le hA'top
      _ = ∑ s, if (σ.symm s : ℕ) < 2 * k then oddMass μ odd s else 0 := Finset.sum_filter _ _
      _ = ∑ i ∈ (Finset.range L).filter (fun i => i < 2 * k), Qseq (oddMass μ odd) σ i :=
          transfer (oddMass μ odd) σ (fun i => i < 2 * k) (fun x => x) rfl L (by omega)
      _ = _ := by
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
  have hTl : ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2 ≤
      ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Qseq (oddMass μ odd) σ i ^ 2 := by
    have h1 : ∑ s ∈ Finset.univ.filter (fun s : Vec ι => (σ.symm s : ℕ) < 2 * k),
        oddMass μ odd s ^ 2 ≤ ∑ s ∈ A, oddMass μ odd s ^ 2 :=
      sum_le_sum_of_top (fun s => oddMass μ odd s ^ 2) (fun s => sq_nonneg _) A _ hcA.ge
        (fun s hs s' hs' => pow_le_pow_left₀ (hp s') (hA.2 s hs s' hs') 2)
    have h2 := Finset.sum_add_sum_compl A (fun s => oddMass μ odd s ^ 2)
    have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Vec ι => (σ.symm s : ℕ) < 2 * k) (fun s => oddMass μ odd s ^ 2)
    have h4 : ∑ s ∈ Finset.univ.filter (fun s : Vec ι => ¬ (σ.symm s : ℕ) < 2 * k),
        oddMass μ odd s ^ 2 =
        ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i), Qseq (oddMass μ odd) σ i ^ 2 := by
      calc ∑ s ∈ Finset.univ.filter (fun s : Vec ι => ¬ (σ.symm s : ℕ) < 2 * k),
            oddMass μ odd s ^ 2
          = ∑ s, if ¬ (σ.symm s : ℕ) < 2 * k then oddMass μ odd s ^ 2 else 0 :=
            Finset.sum_filter _ _
        _ = ∑ i ∈ (Finset.range L).filter (fun i => ¬ i < 2 * k),
              Qseq (oddMass μ odd) σ i ^ 2 :=
            transfer (oddMass μ odd) σ (fun i => ¬ i < 2 * k) (fun x => x ^ 2) (by norm_num) L
              (by omega)
        _ = _ := Finset.sum_congr (Finset.filter_congr fun i _ => not_lt) fun _ _ => rfl
    linarith
  have hT : √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2) ≤
      √(2 * (k : ℝ) * ∑ i ∈ (Finset.range L).filter (fun i => 2 * k ≤ i),
        Qseq (oddMass μ odd) σ i ^ 2) :=
    Real.sqrt_le_sqrt (by
      rw [show (2 : ℝ) ^ r = 2 * (k : ℝ) by exact_mod_cast hK]
      exact mul_le_mul_of_nonneg_left hTl (by positivity))
  have hidx := bin_index (Qseq (oddMass μ odd) σ) hQa hQ0 k L hk1 (by omega)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [S1, ← div_div]
  gcongr
  linarith

theorem optCorr_bddAbove (μ : E → ℝ) (hμ0 : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e = 1)
    (odd : E → Vec ι) (r q : ℕ) :
    BddAbove {c | ∃ P : Proto E (Vec ι), P.fwd ≤ r ∧ P.fb ≤ q ∧ corr μ odd P = c} :=
  ⟨1, by
    rintro c ⟨P, -, -, rfl⟩
    exact corr_le_one μ hμ0 hμ1 odd P⟩

/-- **Theorem 11.** For an arbitrary address law `μ` independent of the fair
table, `r ≥ 1`, `K = 2 ^ r`, a set `A` of `K` largest odd-set probabilities,
`H = ∑ s ∈ A, p s` and `T = √(K * ∑ s ∉ A, p s ^ 2)`:
`(H + T) / (4 √3) ≤ C_*(0,r,q) ≤ min 1 (H + 2 ^ (q / 2) * T)`. -/
theorem theorem11 (μ : E → ℝ) (hμ0 : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e = 1) (odd : E → Vec ι)
    (r q : ℕ) (hr : 1 ≤ r) (A : Finset (Vec ι)) (hA : IsTop (oddMass μ odd) (2 ^ r) A) :
    (∑ s ∈ A, oddMass μ odd s + √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) / (4 * √3) ≤
        optCorr μ odd r q ∧
      optCorr μ odd r q ≤ min 1 (∑ s ∈ A, oddMass μ odd s +
        (2 : ℝ) ^ ((q : ℝ) / 2) * √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) := by
  obtain ⟨P, hf, hb, hc⟩ := exists_corr_ge μ hμ0 odd r hr A hA
  constructor
  · exact le_csSup_of_le (optCorr_bddAbove μ hμ0 hμ1 odd r q) ⟨P, hf, by omega, rfl⟩ hc
  · refine csSup_le ⟨_, P, hf, by omega, rfl⟩ ?_
    rintro c ⟨P', hf', hb', rfl⟩
    exact corr_le μ hμ0 hμ1 odd A r q P' hf' hb'

/-- **Theorem 11, stated for protocols** (without the supremum): every protocol
within the budgets obeys the upper bound, and some protocol within the budgets
reaches the lower bound. -/
theorem theorem11_protocols (μ : E → ℝ) (hμ0 : ∀ e, 0 ≤ μ e) (hμ1 : ∑ e, μ e = 1)
    (odd : E → Vec ι) (r q : ℕ) (hr : 1 ≤ r) (A : Finset (Vec ι))
    (hA : IsTop (oddMass μ odd) (2 ^ r) A) :
    (∀ P : Proto E (Vec ι), P.fwd ≤ r → P.fb ≤ q →
      corr μ odd P ≤ min 1 (∑ s ∈ A, oddMass μ odd s +
        (2 : ℝ) ^ ((q : ℝ) / 2) * √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2))) ∧
    ∃ P : Proto E (Vec ι), P.fwd ≤ r ∧ P.fb ≤ q ∧
      (∑ s ∈ A, oddMass μ odd s + √((2 : ℝ) ^ r * ∑ s ∈ Aᶜ, oddMass μ odd s ^ 2)) / (4 * √3) ≤
        corr μ odd P := by
  refine ⟨fun P hf hb => corr_le μ hμ0 hμ1 odd A r q P hf hb, ?_⟩
  obtain ⟨P, hf, hb, hc⟩ := exists_corr_ge μ hμ0 odd r hr A hA
  exact ⟨P, hf, by omega, hc⟩

/-- Top sets of odd-set probabilities exist for every law and every `r`. -/
theorem exists_isTop_oddMass (μ : E → ℝ) (odd : E → Vec ι) (r : ℕ) :
    ∃ A : Finset (Vec ι), IsTop (oddMass μ odd) (2 ^ r) A :=
  exists_isTop _ _

end Main

end FirstBit

end SelectiveLookup

#print axioms SelectiveLookup.FirstBit.corr_le
#print axioms SelectiveLookup.FirstBit.exists_corr_ge
#print axioms SelectiveLookup.FirstBit.theorem11
#print axioms SelectiveLookup.FirstBit.theorem11_protocols
#print axioms SelectiveLookup.FirstBit.exists_isTop_oddMass
