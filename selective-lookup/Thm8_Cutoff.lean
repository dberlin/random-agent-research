module

public import Thm8_CutoffCover

/-!
# Theorem 8: the adaptive upper bound at the manuscript cutoff

Use `ℓ = ⌈4 log₂ b⌉`, `n = ⌈8B/b²⌉`, and the maximum over the list of
weights. The masks are chosen from a fixed cover *after* seeing the table
and the probes. Only the normalized polynomial maxima are averaged over
the table, not the choice of a path conditional on the table.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice.Cutoff

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B t n : ℕ}

/-- The sample size with `K = 8`, including when `b²` divides `8B`. -/
def samples (b B : ℕ) : ℕ := ⌈8 * (B : ℝ) / (b : ℝ) ^ 2⌉₊

theorem samples_spec (hb : 1 ≤ b) (B : ℕ) :
    8 * B ≤ samples b B * b ^ 2 ∧ samples b B ≤ nOf b B := by
  have hb' : 0 < (b : ℝ) ^ 2 := by positivity
  constructor
  · have h : 8 * (B : ℝ) ≤ (samples b B : ℝ) * (b : ℝ) ^ 2 :=
      (div_le_iff₀ hb').mp (Nat.le_ceil _)
    exact_mod_cast h
  · rw [samples, Nat.ceil_le, div_le_iff₀ hb']
    exact_mod_cast nOf_spec b B hb

/-- The common weight `W₀` is the maximum, rather than the sum used to
bound its mean. It depends neither on the mask nor on the table. -/
def weight (x : Tuple b B) : ℝ :=
  univ.sup' univ_nonempty fun κ : Fin (samples b B) → Cube b =>
    phiW (b : ℝ) (hfun b B (ell b) (samples b B) κ) x

theorem weight_pos (hb : 1 ≤ b) (x : Tuple b B) : 0 < weight x := by
  let κ : Fin (samples b B) → Cube b := fun _ _ => none
  have hp : 0 < phiW (b : ℝ) (hfun b B (ell b) (samples b B) κ) x :=
    mul_pos (pow_pos (by exact_mod_cast hb) _)
      (prod_pos fun z _ => zero_lt_one.trans_le (one_le_hfun _ _ _ _ _ z))
  exact hp.trans_le (le_sup' (fun c => phiW (b : ℝ) (hfun b B (ell b) (samples b B) c) x)
    (mem_univ κ))

/-- A single weight controls all cylinders of the exact dimension. -/
theorem cyl_atom_le (hb : 2 ≤ b) (hB : 1 ≤ B) {ω : Mask b B} (hω : ω.Exact (ell b))
    (x : Tuple b B) (T : Finset (Word b)) :
    fiberAtom (cyl ω x) ω.1 weight T ≤ exp ω.1.card / (b : ℝ) ^ ω.1.card := by
  have hb1 : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  obtain ⟨κ, hκ⟩ := exists_hfun_cover b B (ell b) (samples b B) hb1 hB (one_le_ell hb)
    (pow_ell hb1) (samples_spec hb1 B).1 ω.1 (fun i => cubeOf (ω.2 i) (x i))
  let p := cylLaw (ell b) ω x
  let H := hfun b B (ell b) (samples b B) κ
  have hdom (z) : max 1 ((b : ℝ) * load p ω.1 z) ≤ H z := by
    have hload : load p ω.1 z = ∑ i ∈ ω.1, cubeMass (ell b) (cubeOf (ω.2 i) (x i)) z :=
      sum_congr rfl fun i hi => by simp [p, cylLaw, hi]
    rw [hload]
    exact max_le (one_le_hfun _ _ _ _ _ _) (hκ z)
  have hweight (y : Tuple b B) : (b : ℝ) ^ (ω.1.card - (ω.1.image y).card) *
      ∏ z ∈ ω.1.image y, max 1 ((b : ℝ) * load p ω.1 z) ≤ weight y := by
    refine le_trans ?_ (le_sup' (fun c => phiW (b : ℝ) (hfun b B (ell b) (samples b B) c) y)
      (mem_univ κ))
    refine le_trans ?_ (phiW_ge (β := (b : ℝ)) (h := H) hbR
      (fun z => one_le_hfun _ _ _ _ _ z) ω.1 y)
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _))
      (fun z _ => hdom z)) (by positivity)
  rw [fiberAtom, expect_cyl hω]
  convert atom_le p (cylLaw_nonneg _ _ _) (cylLaw_sum hω x) ω.1 weight b hbR
    (fun y _ => hweight y) T

/-- Both polynomial hypotheses for the maximal inequality, before selection. -/
theorem cyl_zCoeff (hb : 2 ≤ b) (hB : 1 ≤ B) {ω : Mask b B} (hω : ω.Exact (ell b))
    (x : Tuple b B) {U : Type*} (enc : Tuple b B → U) (u : U) :
    (∀ T : Finset (Word b), ω.1.card < T.card → zCoeff (cyl ω x) ω.1 weight enc u T = 0) ∧
    ∑ T, zCoeff (cyl ω x) ω.1 weight enc u T ^ 2 ≤ exp ω.1.card / (b : ℝ) ^ ω.1.card :=
  ⟨fun T hT => zCoeff_degree _ _ _ _ _ T hT,
    zCoeff_sq_sum_le _ _ _ (weight_pos (by omega)) enc u (cyl_atom_le hb hB hω x)⟩

/-- Cost of the list of common weights. -/
theorem expect_weight_le (hb : 1 ≤ b) (hbB : b ≤ B) :
    (𝔼 x : Tuple b B, weight x) ≤
      exp (13 * (B : ℝ)) * (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B := by
  have hle (x : Tuple b B) : weight x ≤ weight0 b B (ell b) (samples b B) x := by
    unfold weight weight0
    refine sup'_le _ _ fun κ hκ => ?_
    exact single_le_sum (f := fun c => phiW (b : ℝ) (hfun b B (ell b) (samples b B) c) x)
      (fun _ _ => phiW_nonneg (Nat.cast_nonneg b)
        (fun z => zero_le_one.trans (one_le_hfun _ _ _ _ _ z)) x) hκ
  have hn := (Nat.mul_le_mul_left b (samples_spec hb B).2).trans (nOf_mul_le hb hbB)
  have hpow : (3 : ℝ) ^ (b * samples b B) ≤ exp (13 * (B : ℝ)) := by
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hn).trans ?_
    have h3 : Real.log 3 ≤ 13 / 9 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
      rw [Real.log_pow] at h
      norm_num at h
      linarith [Real.log_two_lt_d9]
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) B)]
  have hcard : ((univ : Finset (Tuple b B)).card : ℝ) = ((2 : ℝ) ^ b) ^ B := by
    simp [Tuple, Word]
  rw [expect_eq_sum_div_card, hcard, div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun x _ => hle x)).trans ((sum_weight0_le b B (ell b) (samples b B)).trans ?_)
  rw [mul_assoc (Real.exp _), ← mul_pow,
    show (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) * (2 : ℝ) ^ b = 2 ^ b + 3 * b * B by field_simp]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- The cost of a table-dependent selection of a cylinder. The pattern-to-mask
map is fixed before the table is sampled. The mask itself can depend on the table. -/
theorem corr_sq_le_family (hb : 2 ≤ b) (hB : 1 ≤ B) (F : ℕ → Finset (Mask b B))
    (hex : ∀ m, ∀ ω ∈ F m, ω.Exact (ell b) ∧ ω.1.card = m)
    (hcov : ∀ P : Finset (Pos b B), P.card ≤ t →
      ∃ m ∈ coverS b B t, ∃ ω ∈ F m, ∀ p ∈ P, ¬ ω.free p)
    (hsize : ∀ m, ((F m).card : ℝ) ≤ exp ((B : ℝ) * coverK b B t m))
    (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B))
    (hdepth : ∀ g u, (dec g u).depth ≤ t) :
    corr enc dec ^ 2 ≤ (𝔼 x : Tuple b B, weight x) *
      (n * ∑ m ∈ coverS b B t, exp B * (2 * (coverK b B t m : ℝ) - 1) ^ m *
        (exp m / (b : ℝ) ^ m)) := by
  let S := coverS b B t
  let k := coverK b B t
  have hk (m) : 1 ≤ k m := le_trans (by decide) (coverK_ge_two b B t m)
  have hchoose (P : Finset (Pos b B)) : ∃ ω : Mask b B, P.card ≤ t →
      ∃ m ∈ S, ω ∈ F m ∧ ∀ p ∈ P, ¬ ω.free p := by
    by_cases hP : P.card ≤ t
    · obtain ⟨m, hm, ω, hω, hav⟩ := hcov P hP
      exact ⟨ω, fun _ => ⟨m, hm, hω, hav⟩⟩
    · exact ⟨(∅, fun _ => ∅), fun h => absurd h hP⟩
  choose cm hcm using hchoose
  let μ (g : Table b) (u : Fin n) (x : Tuple b B) := cm ((dec g u).probes (bits x))
  have hμ (g u x) : ∃ m ∈ S, μ g u x ∈ F m ∧
      ∀ p ∈ (dec g u).probes (bits x), ¬ (μ g u x).free p :=
    hcm _ ((ProbeTree.probes_card_le _ _).trans (hdepth g u))
  have hinv (g u x y) (hy : y ∈ cyl (μ g u x) x) :
      μ g u y = μ g u x ∧ (dec g u).eval (bits y) = (dec g u).eval (bits x) := by
    obtain ⟨_, _, _, hav⟩ := hμ g u x
    have hag : ∀ p ∈ (dec g u).probes (bits x), bits y p = bits x p := fun p hp =>
      (mem_cyl.mp hy) p.1 p.2 (hav p hp)
    exact ⟨congrArg cm (ProbeTree.probes_congr _ _ _ hag), ProbeTree.eval_congr _ _ _ hag⟩
  let owner (g : Table b) (u : Fin n) (x : Tuple b B) := (μ g u x, canon (μ g u x) x)
  let C (j : Mask b B × Tuple b B) := cyl j.1 j.2
  have hown (g u x) : C (owner g u x) = cyl (μ g u x) x := cyl_eq_of_mem (canon_mem_cyl _ _)
  have hpart (g u j) (hj : j ∈ univ.image (owner g u)) (x) : x ∈ C j ↔ owner g u x = j := by
    obtain ⟨y, -, rfl⟩ := mem_image.mp hj
    rw [hown]
    constructor
    · intro hx
      simp only [owner, (hinv g u y x hx).1, canon_eq_of_mem hx]
    · intro hx
      rw [← hown, ← hx, hown]
      exact mem_cyl_self _ _
  have hpin (j : Mask b B × Tuple b B) (x) (hx : x ∈ C j) (i) (hi : i ∉ j.1.1) : x i = j.2 i :=
    funext fun l => (mem_cyl.mp hx) i l (fun h => hi h.1)
  let predict (g : Table b) (u : Fin n) (j : Mask b B × Tuple b B) := (dec g u).eval (bits j.2)
  have hpred (g x) : predict g (enc x) (owner g (enc x) x) = (dec g (enc x)).eval (bits x) :=
    (hinv g (enc x) x _ (canon_mem_cyl _ _)).2
  have hmain := selectedFiber_correlation_sq_le C (fun j => j.1.1) (fun j => j.2) hpin weight
    (weight_pos (by omega)) enc (fun g u => univ.image (owner g u)) owner
    (fun _ _ x => mem_image_of_mem _ (mem_univ x)) hpart predict
  simp only [hpred] at hmain
  have hleft : corr enc dec ^ 2 ≤ (𝔼 g, |𝔼 x, tableSign ((dec g (enc x)).eval (bits x)) *
      ∏ i, tableSign (g (x i))|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_expect_le _ _) 2
  let Z (g : Table b) (u : Fin n) (j : Mask b B × Tuple b B) := fiberZ (C j) j.1.1 weight enc u g ^ 2
  have hpiece (g u) : ∑ j ∈ univ.image (owner g u), fiberMass (C j) * Z g u j =
      𝔼 x, Z g u (owner g u x) := by
    have h := fiberPartition_expect C (univ.image (owner g u)) (owner g u)
      (fun x => mem_image_of_mem _ (mem_univ x)) (hpart g u) (fun j _ => Z g u j)
    have hne (j) (hj : j ∈ univ.image (owner g u)) : (C j).Nonempty := by
      obtain ⟨x, -, rfl⟩ := mem_image.mp hj
      exact ⟨x, (hpart g u _ hj x).mpr rfl⟩
    rw [sum_congr rfl fun j hj => by rw [expect_const (hne j hj)]] at h
    exact h
  let M (u : Fin n) (x : Tuple b B) (m : ℕ) := famMax (F m) (cylCoeff weight enc u x) (k m)
  have hdom (g u x) : Z g u (owner g u x) ≤ ∑ m ∈ S, M u x m g := by
    obtain ⟨m, hm, hω, -⟩ := hμ g u x
    refine le_trans ?_ (single_le_sum (f := fun m => M u x m g) (fun _ _ => famMax_nonneg _ _ _ g) hm)
    unfold Z
    rw [hown]
    exact fiberZ_sq_le_famMax (F m) (cylCoeff weight enc u x) (Nat.ne_of_gt (hk m)) hω _
      (fun g => fiberZ_eq_sum _ _ _ _ _ g) g
  have hfam (u x m) : 𝔼 g, M u x m g ≤ exp B * (2 * (k m : ℝ) - 1) ^ m * (exp m / (b : ℝ) ^ m) := by
    have hω (ω) (h : ω ∈ F m) :
        (∀ T : Finset (Word b), m < T.card → cylCoeff weight enc u x ω T = 0) ∧
        ∑ T, cylCoeff weight enc u x ω T ^ 2 ≤ exp m / (b : ℝ) ^ m := by
      have hc := cyl_zCoeff hb hB (hex m ω h).1 x enc u
      rw [(hex m ω h).2] at hc
      exact hc
    have h := expect_famMax_le (F m) (cylCoeff weight enc u x) m (k m) (hk m)
      (exp m / (b : ℝ) ^ m) B (by positivity) (fun ω h => (hω ω h).1)
      (fun ω h => (hω ω h).2) (hsize m)
    convert h using 2
    congr 1
    exact Subsingleton.elim _ _
  have hright : (𝔼 g, ∑ u, ∑ j ∈ univ.image (owner g u), fiberMass (C j) * Z g u j) ≤
      n * ∑ m ∈ S, exp B * (2 * (k m : ℝ) - 1) ^ m * (exp m / (b : ℝ) ^ m) := by
    simp only [hpiece]
    calc _ ≤ 𝔼 g, ∑ u : Fin n, 𝔼 x : Tuple b B, ∑ m ∈ S, M u x m g :=
            expect_le_expect fun g _ => sum_le_sum fun u _ => expect_le_expect fun x _ => hdom g u x
      _ = ∑ u : Fin n, 𝔼 x : Tuple b B, ∑ m ∈ S, 𝔼 g, M u x m g := by
            rw [expect_sum_comm]
            refine sum_congr rfl fun u _ => ?_
            rw [expect_comm]
            refine expect_congr rfl fun _ _ => ?_
            rw [expect_sum_comm]
      _ ≤ ∑ _u : Fin n, 𝔼 _x : Tuple b B, ∑ m ∈ S,
            exp B * (2 * (k m : ℝ) - 1) ^ m * (exp m / (b : ℝ) ^ m) :=
            sum_le_sum fun u _ => expect_le_expect fun x _ => sum_le_sum fun m _ => hfam u x m
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, expect_const univ_nonempty]
  have hW : 0 ≤ 𝔼 x : Tuple b B, weight x := expect_nonneg fun x _ => (weight_pos (by omega) x).le
  calc corr enc dec ^ 2 ≤ _ := hleft
    _ ≤ _ := by convert hmain
    _ ≤ _ := mul_le_mul_of_nonneg_left (by convert hright) hW

/-- The finite upper bound for every actual table-dependent adaptive tree,
under the numerical truncation condition with just one ceiling. -/
theorem corr_sq_le_upper (hb : 4 ≤ b) (hbB : b ≤ B) (ht : t ≤ B * b)
    (he : 4 * (ell b : ℝ) * lval b ≤ (b : ℝ))
    (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B))
    (hdepth : ∀ g u, (dec g u).depth ≤ t) :
    corr enc dec ^ 2 ≤ (n : ℝ) * (exp (27 * (B : ℝ)) *
      (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B * exp (-(aval b B t * Real.log b))) := by
  have hB : 1 ≤ B := by omega
  obtain ⟨F, hex, hcov, hsize⟩ := exists_cover hb hbB ht he
  have hmain := corr_sq_le_family (by omega) hB F hex hcov hsize enc dec hdepth
  have hW : 0 ≤ 𝔼 x : Tuple b B, weight x := expect_nonneg fun x _ => (weight_pos (by omega) x).le
  have hS := sum_term_bound (b := b) (B := B) (t := t) (by omega) hB
  refine hmain.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg n)) hW).trans ?_)
  refine (mul_le_mul_of_nonneg_right (expect_weight_le (by omega) hbB) (by positivity)).trans ?_
  rw [show (27 : ℝ) * B = 13 * (B : ℝ) + 14 * B by ring, Real.exp_add]
  exact le_of_eq (by ring)

/-- No auxiliary analytic hypotheses are needed from `b = 2048` onwards. -/
theorem corr_sq_le_large (hb : 2048 ≤ b) (hbB : b ≤ B) (ht : t ≤ B * b)
    (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B))
    (hdepth : ∀ g u, (dec g u).depth ≤ t) :
    corr enc dec ^ 2 ≤ (n : ℝ) * (exp (27 * (B : ℝ)) *
      (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b) ^ B * exp (-(aval b B t * Real.log b))) :=
  corr_sq_le_upper (by omega) hbB ht (truncation_le hb) enc dec hdepth

/-- The clipped logarithmic upper bound for the optimum over real message
budgets. For `b < 2048` the right-hand side already follows from `C* ≤ 1`;
no masks of the specified dimension are asserted to exist in that case. -/
theorem logb_Cstar_le {r : ℝ} (hr : 0 ≤ r) (hb : 1 ≤ b) (hbB : b ≤ B) (ht : t ≤ B * b) :
    Real.logb 2 (Cstar b B t r) + max 0 (aval b B t * lval b - r) / 2 ≤
      (27 + Real.log (1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b)) * B / (2 * Real.log 2) := by
  let U : ℝ := 1 + 3 * (b : ℝ) * B / (2 : ℝ) ^ b
  have hU : 1 ≤ U := le_add_of_nonneg_right (by positivity)
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hlogU := Real.log_nonneg hU
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnp := logb_Cstar_nonpos (b := b) (B := B) (t := t) hr ht
  rcases le_total (aval b B t * lval b - r) 0 with h | h
  · rw [max_eq_left h, zero_div, add_zero]
    exact hnp.trans (div_nonneg (mul_nonneg (by change 0 ≤ 27 + Real.log U; linarith)
      (Nat.cast_nonneg _)) (by positivity))
  rw [max_eq_right h]
  by_cases hlarge : 2048 ≤ b
  · let E := (r * Real.log 2 - aval b B t * Real.log b + (27 + Real.log U) * B) / 2
    have hopt : Cstar b B t r ≤ exp E := by
      refine Cstar_le hr ?_
      rintro c ⟨n, enc, dec, hn, hd, rfl⟩
      have hsq := corr_sq_le_large hlarge hbB ht enc dec hd
      have hcmp : corr enc dec ^ 2 ≤ exp E ^ 2 := by
        refine hsq.trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
        change (2 : ℝ) ^ r * (exp (27 * (B : ℝ)) * U ^ B * exp _) ≤ _
        rw [Real.rpow_def_of_pos (by norm_num), show U ^ B = exp ((B : ℝ) * Real.log U) by
          rw [Real.exp_nat_mul, Real.exp_log hU0], ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, sq, ← Real.exp_add]
        exact le_of_eq (by unfold E; congr 1; ring)
      nlinarith [Real.exp_pos E]
    have hlog := Real.log_le_log (Cstar_pos (b := b) (B := B) (t := t) hr ht) hopt
    rw [Real.log_exp] at hlog
    unfold E at hlog
    rw [log_eq_lval hb] at hlog
    rw [Real.logb, le_div_iff₀ (by positivity), add_mul]
    rw [show Real.log (Cstar b B t r) / Real.log 2 * (2 * Real.log 2) =
        2 * Real.log (Cstar b B t r) by field_simp]
    unfold U at hlog
    linarith
  · have hb' : (b : ℝ) ≤ (2 : ℝ) ^ 11 := by
      norm_num
      omega
    have hlog : Real.log b ≤ 27 := by
      have h' := Real.log_le_log (by positivity) hb'
      rw [Real.log_pow] at h'
      norm_num at h'
      linarith [Real.log_two_lt_d9]
    have hlog0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
    refine (add_le_add_left hnp _).trans ?_
    rw [zero_add, div_le_div_iff₀ (by norm_num) (by positivity)]
    change _ ≤ ((27 + Real.log U) * B) * 2
    have hmul := mul_le_mul (aval_le (b := b) (B := B) (t := t)) hlog hlog0 (Nat.cast_nonneg B)
    rw [log_eq_lval hb] at hmul
    linarith [mul_nonneg hr hl.le, mul_nonneg hlogU (Nat.cast_nonneg (α := ℝ) B)]

#print axioms logb_Cstar_le
#print axioms ell_le_iff
#print axioms ell_eq_clog
#print axioms compare_ellOf
#print axioms ell_fits_iff
#print axioms truncation_le
#print axioms strict_improvement
#print axioms exists_cover
#print axioms samples_spec
#print axioms cyl_atom_le
#print axioms cyl_zCoeff
#print axioms expect_weight_le
#print axioms corr_sq_le_family
#print axioms corr_sq_le_upper
#print axioms corr_sq_le_large

end

end SelectiveLookup.ReadPrice.Cutoff
