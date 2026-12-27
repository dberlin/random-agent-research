module

public import Model
public import Family
public import AuxStep
public import Separate
public import SepCircuit
public import VectorScores
public import Cube

@[expose] public section

/-!
Theorem 1 and Corollary 2 of the paper, assembled from the auxiliary fixing step, the
restriction to three separated words, the separated gate inequality and the estimates on the
cube.
-/

namespace VectorScores

/-! ### Arithmetic -/

private lemma bitv_inj {a b : Bool} (h : (bitv a : ZMod 2) = bitv b) : a = b := by
  revert h
  cases a <;> cases b <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))

private lemma aux_hG {k G : ℕ} (hk : 1 ≤ k) (hG : G ≤ 16 ^ k) :
    6 * G * 3 ^ (16 * k) ≤ 4 ^ (16 * k) := by
  have h6 : 6 ≤ 6 ^ k := Nat.le_self_pow (by omega) 6
  calc 6 * G * 3 ^ (16 * k) ≤ 6 ^ k * 16 ^ k * (3 ^ 16) ^ k := by
        rw [pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h6 hG)
    _ = (6 * 16 * 3 ^ 16) ^ k := by rw [mul_pow, mul_pow]
    _ ≤ (4 ^ 16) ^ k := Nat.pow_le_pow_left (by norm_num) k
    _ = 4 ^ (16 * k) := (pow_mul _ _ _).symm

private lemma exp_bound {s r : ℕ} (h1 : 128 * s ≤ r) (h2 : 400 ≤ r) :
    4 * (27 : ℝ) ^ s < Real.exp ((r : ℝ) / 32) := by
  have he : (13 / 8 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
    norm_num at this ⊢
    linarith
  have h7 : (27 : ℝ) ≤ Real.exp (7 / 2) := by
    have e : Real.exp (7 / 2) = Real.exp (1 / 2) ^ 7 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [e]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 7)
  have h3 : (4 : ℝ) < Real.exp (3 / 2) := by
    have e : Real.exp (3 / 2) = Real.exp (1 / 2) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [e]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) he 3)
  have h1' : (128 : ℝ) * s ≤ r := by exact_mod_cast h1
  have h2' : (400 : ℝ) ≤ r := by exact_mod_cast h2
  have hlin : (s : ℝ) * (7 / 2) + 3 / 2 ≤ (r : ℝ) / 32 := by linarith
  calc 4 * (27 : ℝ) ^ s < Real.exp (3 / 2) * Real.exp (7 / 2) ^ s :=
        mul_lt_mul h3 (pow_le_pow_left₀ (by norm_num) h7 s) (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((s : ℝ) * (7 / 2) + 3 / 2) := by
        rw [Real.exp_add, Real.exp_nat_mul]; ring
    _ ≤ Real.exp ((r : ℝ) / 32) := Real.exp_le_exp.mpr hlin

private lemma div_bound {x c : ℕ} (hc0 : 0 < c) (hc : 2 * c ≤ x) : x ≤ 2 * (c * (x / c)) := by
  have h1 := Nat.div_add_mod x c
  have h2 := Nat.mod_lt x hc0
  omega

private lemma final_arith {s r V S u : ℕ} (hs : 128 * s ≤ r) (hr : 400 ≤ r)
    (hV : V ^ 2 ≤ 2 ^ (11 * r)) (hu : 2 * (3 ^ s) ^ 3 * u ≤ 2 ^ (16 * r))
    (h : 2 ^ (16 * r) < (3 ^ s) ^ 3 * (u + 2 * V * (2 * S + 1))) : 2 ^ (10 * r) < S := by
  by_contra hS
  rw [not_lt] at hS
  have e : (3 ^ s) ^ 3 * (u + 2 * V * (2 * S + 1)) =
      (3 ^ s) ^ 3 * u + 2 * ((3 ^ s) ^ 3 * (V * (2 * S + 1))) := by ring
  have h1 : 2 ^ (16 * r) < 4 * ((3 ^ s) ^ 3 * (V * (2 * S + 1))) := by
    have e2 : 2 * (3 ^ s) ^ 3 * u = 2 * ((3 ^ s) ^ 3 * u) := by ring
    omega
  have hQ : ((3 ^ s) ^ 3) ^ 2 ≤ 2 ^ (10 * s) := by
    calc ((3 ^ s) ^ 3) ^ 2 = (3 ^ 6) ^ s := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ (2 ^ 10) ^ s := Nat.pow_le_pow_left (by norm_num) s
      _ = 2 ^ (10 * s) := (pow_mul _ _ _).symm
  have hS1 : 2 * S + 1 ≤ 2 ^ (10 * r + 2) := by
    have : 1 ≤ 2 ^ (10 * r) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have hS2 : (2 * S + 1) ^ 2 ≤ 2 ^ (20 * r + 4) := by
    calc (2 * S + 1) ^ 2 ≤ (2 ^ (10 * r + 2)) ^ 2 := Nat.pow_le_pow_left hS1 2
      _ = 2 ^ (20 * r + 4) := by rw [← pow_mul]; congr 1; ring
  have key : 2 ^ (16 * r * 2) < 2 ^ (4 + 10 * s + 11 * r + (20 * r + 4)) := by
    calc 2 ^ (16 * r * 2) = (2 ^ (16 * r)) ^ 2 := pow_mul _ _ _
      _ < (4 * ((3 ^ s) ^ 3 * (V * (2 * S + 1)))) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ 4 * ((3 ^ s) ^ 3) ^ 2 * V ^ 2 * (2 * S + 1) ^ 2 := by ring
      _ ≤ 2 ^ 4 * 2 ^ (10 * s) * 2 ^ (11 * r) * 2 ^ (20 * r + 4) := by gcongr
      _ = 2 ^ (4 + 10 * s + 11 * r + (20 * r + 4)) := by ring
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp key
  omega

/-! ### The tradeoff -/

/-- Theorem 1, tradeoff form, at one scale, for inputs embedded in any variable set. -/
theorem tradeoff_core {k d : ℕ} (hk : 400 ≤ k) (hd : 1 ≤ d) (hd2 : d ≤ 2 * k)
    {V Γ I D : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype I] [Fintype D]
    (R : Rep V Γ I Unit D) (ι : Var k (16 * (2 * k ^ 2)) (8 * k ^ 3) → V)
    (hι : Function.Injective ι) (hR : ∀ y, R.eval (ext ι y) = fam k (2 * k ^ 2) (8 * k ^ 3) y)
    (hs : 128 * Fintype.card D ≤ d * k) (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2) :
    (4 ^ k) ^ (5 * d) < (R.oddMid ()).card := by
  obtain ⟨r, hr⟩ : ∃ r, r = d * k := ⟨_, rfl⟩
  rw [← hr] at hs
  have hk1 : 1 ≤ k := by omega
  have hr400 : 400 ≤ r := by
    rw [hr]; exact le_trans hk (Nat.le_mul_of_pos_left k hd)
  have hrm : r ≤ 2 * k ^ 2 := by
    rw [hr, pow_two, ← mul_assoc]; exact Nat.mul_le_mul_right k hd2
  have hG16 : Fintype.card Γ ≤ 16 ^ k := by
    have h1 : Fintype.card Γ ≤ 10 ^ 7 * d * Fintype.card Γ :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : (4 ^ k) ^ 2 = 16 ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    omega
  -- Step 1: fix the auxiliary bits.
  have hD : 24 * (Fintype.card D * (16 * k)) < 8 * k ^ 3 := by
    have h1 : 128 * Fintype.card D * k ≤ 2 * k ^ 2 * k := Nat.mul_le_mul_right k (hs.trans hrm)
    have e1 : 24 * (Fintype.card D * (16 * k)) = 3 * (128 * Fintype.card D * k) := by ring
    have e2 : 2 * k ^ 2 * k = 2 * k ^ 3 := by ring
    have h3 : 0 < k ^ 3 := by positivity
    omega
  obtain ⟨σ, hσ⟩ := aux_fixing R ι hι hR (w := 16 * k) (by omega) (aux_hG hk1 hG16) hD
  -- Step 2: restrict to three words.
  have hdk : d ≤ 4 * k ^ 2 := by nlinarith
  obtain ⟨e, he1, he2, he3, he4⟩ :=
    three_words R.bottom ι hι (by omega) hd hdk hr hrm hG σ
  -- Step 3: the separated circuit.
  obtain ⟨_, P, _, _, hPw, _, hPs, hPp⟩ :=
    R.exists_circuit (fun x y z => ext ι (e x y z)) (fun g => he3 g) (fun v => he4 v)
  let table : (D → ZMod 3) → ZMod 2 → ZMod 2 := fun v p => bitv (R.table (fun _ => p) v)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ x y z, auxParity (e x y z) = c₀ :=
    ⟨decide ((Finset.univ.filter fun a => σ a = true).card % 2 = 1), fun x y z => by
      unfold auxParity; simp only [he1]⟩
  have hout : ∀ z x y, (P ()).output table z x y = bitv (R.eval (ext ι (e x y z))) := by
    intro z x y
    change bitv (R.table (fun _ => (P ()).parity z x y) ((P ()).score z x y)) = _
    rw [hPs, hPp]
    rfl
  have hex : ∀ z x y, (P ()).output table z x y = bitv c₀ + ballMode r z x y := by
    intro z x y
    have e1 : decide (xorWeight (e x y z) ≤ 2 * k ^ 2) =
        decide (hammingDist (wordXor x y) z ≤ r) := decide_eq_decide.mpr (he2 x y z)
    rw [hout, hR, fam, hc₀, e1]
    unfold ballMode
    by_cases hh : hammingDist (wordXor x y) z ≤ r
    · simp only [hh, decide_true, ite_true]
      cases c₀ <;> decide
    · simp only [hh, decide_false, ite_false]
      cases c₀ <;> decide
  have hnc : ∀ z x y, table ((P ()).score z x y) 0 ≠ table ((P ()).score z x y) 1 := by
    intro z x y h
    have h' : (bitv (R.table (fun _ => 0) ((P ()).score z x y)) : ZMod 2) =
        bitv (R.table (fun _ => 1) ((P ()).score z x y)) := h
    rw [hPs] at h'
    exact hσ (e x y z) (he1 x y z) (bitv_inj h')
  -- Step 5: the separated gate inequality.
  have hQ0 : 0 < (3 ^ Fintype.card D) ^ 3 := by positivity
  have hQle : 2 * (2 * (3 ^ Fintype.card D) ^ 3) ≤ 2 ^ (16 * r) := by
    calc 2 * (2 * (3 ^ Fintype.card D) ^ 3) = 2 ^ 2 * (3 ^ 3) ^ Fintype.card D := by
          rw [← pow_mul, ← pow_mul, mul_comm (Fintype.card D) 3]; ring
      _ ≤ 2 ^ 2 * (2 ^ 5) ^ Fintype.card D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ (2 + 5 * Fintype.card D) := by rw [pow_add, pow_mul]
      _ ≤ 2 ^ (16 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu2 : 2 ^ (16 * r) ≤
      2 * (2 * (3 ^ Fintype.card D) ^ 3 * (2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3))) :=
    div_bound (by positivity) hQle
  have h2Qu : 2 * (3 ^ Fintype.card D) ^ 3 * (2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3)) ≤
      2 ^ (16 * r) := Nat.mul_div_le _ _
  have hsize : (3 ^ Fintype.card D) ^ 3 * (2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3)) ≤
      2 ^ (16 * r) := by
    refine le_trans ?_ h2Qu
    rw [mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ (by norm_num)
  have hpack : 3 ^ Fintype.card D * hammingVolume (16 * r) (2 * r) < 2 ^ (16 * r) := by
    have h3 : 3 ^ Fintype.card D < 2 ^ (6 * r) := by
      calc 3 ^ Fintype.card D ≤ (2 ^ 2) ^ Fintype.card D := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (2 * Fintype.card D) := (pow_mul _ _ _).symm
        _ < 2 ^ (6 * r) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    calc 3 ^ Fintype.card D * hammingVolume (16 * r) (2 * r)
        ≤ 3 ^ Fintype.card D * 2 ^ (10 * r) := Nat.mul_le_mul_left _ (hammingVolume_eighth r)
      _ < 2 ^ (6 * r) * 2 ^ (10 * r) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
      _ = 2 ^ (16 * r) := by rw [← pow_add]; congr 1; omega
  have hureal : (2 : ℝ) ^ (16 * r) * Real.exp (-((16 * r : ℕ) : ℝ) / 512) <
      ((2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3) : ℕ) : ℝ) := by
    have hE := exp_bound hs hr400
    have hupos : 0 < 2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3) :=
      Nat.div_pos (by omega) (by positivity)
    have hupos' : (0 : ℝ) < ((2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3) : ℕ) : ℝ) := by
      exact_mod_cast hupos
    have hu2' : (2 : ℝ) ^ (16 * r) ≤
        2 * (2 * (3 ^ Fintype.card D) ^ 3 *
          ((2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3) : ℕ) : ℝ)) := by
      exact_mod_cast hu2
    have e27 : ((3 : ℝ) ^ Fintype.card D) ^ 3 = 27 ^ Fintype.card D := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e27] at hu2'
    have eexp : Real.exp (-((16 * r : ℕ) : ℝ) / 512) = (Real.exp ((r : ℝ) / 32))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [eexp, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    calc (2 : ℝ) ^ (16 * r) ≤ 2 * (2 * 27 ^ Fintype.card D *
          ((2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3) : ℕ) : ℝ)) := hu2'
      _ = ((2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3) : ℕ) : ℝ) *
          (4 * 27 ^ Fintype.card D) := by ring
      _ < _ := mul_lt_mul_of_pos_left hE hupos'
  have main := Circuit.separated_ball_bound (ℓ := 16 * r) (r := r)
    (m := 2 ^ (16 * r) / (2 * (3 ^ Fintype.card D) ^ 3)) (P ()) table (bitv c₀) hnc hex hpack
    hsize (fun z A B hA hB => ball_hit rfl hureal z A B hA hB)
  have hodd : (P ()).odd = R.oddMid () := by
    unfold Circuit.odd Rep.oddMid
    rw [hPw]
  rw [hodd] at main
  -- Step 6: arithmetic.
  have fin := final_arith hs hr400 (hammingVolume_sixteenth r) h2Qu main
  have e4 : (4 ^ k) ^ (5 * d) = 2 ^ (10 * r) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, hr]
    congr 1
    ring
  rw [e4]
  exact fin

/-- Theorem 1, tradeoff: `s ≤ d h/256` and `G ≤ 10⁻⁷ n²/d` imply `S_o > n^(5d)`. -/
theorem theorem1_tradeoff {k d N : ℕ} (hk : 400 ≤ k) (hd : 1 ≤ d) (hd2 : d ≤ 2 * k)
    (hN1 : spec1.len k ≤ N) (hN2 : N < spec1.len (k + 1))
    {Γ I D : Type} [Fintype Γ] [Fintype I] [Fintype D] (R : Rep (Fin N) Γ I Unit D)
    (hR : ∀ x, R.eval x = spec1.famN N x)
    (hs : 256 * Fintype.card D ≤ d * (2 * k)) (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2) :
    (4 ^ k) ^ (5 * d) < (R.oddMid ()).card := by
  have hk4 : 4 ≤ k := by omega
  have hsc := Spec.scale_eq spec1 spec1_strictMono hk4 hN1 hN2
  obtain ⟨ι, hι, hfam⟩ := Spec.famN_ext spec1 hk4 hsc hN1
  have hs' : 128 * Fintype.card D ≤ d * k := by
    have : d * (2 * k) = 2 * (d * k) := by ring
    omega
  exact tradeoff_core (k := k) hk hd hd2 R ι hι (fun y => (hR _).trans (hfam y)) hs' hG

/-! ### The asymptotic form -/

private lemma pow_bound : ∀ k, 20 ≤ k → 104 * (k + 1) ^ 3 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := by nlinarith [sq_nonneg (k : ℤ), hk]
    rw [pow_succ 2 k]
    omega

private lemma scale_exists {N k₁ : ℕ} (h : spec1.len k₁ ≤ N) :
    ∃ k, k₁ ≤ k ∧ spec1.len k ≤ N ∧ N < spec1.len (k + 1) := by
  have hk₁N : k₁ ≤ N := (spec1.le_len k₁).trans h
  refine ⟨Nat.findGreatest (fun j => spec1.len j ≤ N) N, Nat.le_findGreatest hk₁N h,
    Nat.findGreatest_spec (P := fun j => spec1.len j ≤ N) hk₁N h, ?_⟩
  by_contra hc
  rw [not_lt] at hc
  by_cases hb : Nat.findGreatest (fun j => spec1.len j ≤ N) N + 1 ≤ N
  · exact Nat.findGreatest_is_greatest (P := fun j => spec1.len j ≤ N) (Nat.lt_succ_self _) hb hc
  · have := spec1.le_len (Nat.findGreatest (fun j => spec1.len j ≤ N) N + 1)
    omega

private lemma size_bounds {k N : ℕ} (hk : 400 ≤ k) (h1 : spec1.len k ≤ N)
    (h2 : N < spec1.len (k + 1)) : 1 ≤ N ∧ N < 12 * 4 ^ k ∧ N ≤ 16 ^ k := by
  rw [spec1_len] at h1 h2
  have hp := pow_bound k (by omega)
  have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h4 : (4 : ℕ) ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
  have h16 : (4 : ℕ) ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e16 : (16 : ℕ) ^ k = 4 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
  have h12 : 12 * 4 ^ k ≤ 4 ^ k * 4 ^ k := Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, by omega, by omega⟩

/-- Theorem 1: for fixed a, c > 0 and all large N, `s ≤ c log N` and `S_o ≤ N^a` force
`G ≥ δ N²`. -/
theorem theorem1 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ (N0 : ℕ) (δ : ℝ), 0 < δ ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ {Γ I D : Type} [Fintype Γ] [Fintype I] [Fintype D] (R : Rep (Fin N) Γ I Unit D),
        (∀ x, R.eval x = spec1.famN N x) →
        (Fintype.card D : ℝ) ≤ c * Real.logb 2 N →
        ((R.oddMid ()).card : ℝ) ≤ (N : ℝ) ^ a →
        δ * (N : ℝ) ^ 2 ≤ Fintype.card Γ := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = max ⌈a⌉₊ ⌈512 * c⌉₊ := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by rw [hd_def]; exact (Nat.ceil_pos.mpr ha).trans_le (le_max_left _ _)
  have hda : a ≤ d := (Nat.le_ceil a).trans (by
    exact_mod_cast (show ⌈a⌉₊ ≤ d by
      rw [hd_def]; exact le_max_left _ _))
  have hdc : 512 * c ≤ d := (Nat.le_ceil (512 * c)).trans (by
    exact_mod_cast (show ⌈512 * c⌉₊ ≤ d by
      rw [hd_def]; exact le_max_right _ _))
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  refine ⟨spec1.len (max 400 d), 1 / (144 * 10 ^ 7 * d), by positivity, ?_⟩
  intro N hN Γ I D _ _ _ R hR hsD hSo
  obtain ⟨k, hk₁, hN1, hN2⟩ := scale_exists hN
  have hk : 400 ≤ k := (le_max_left _ _).trans hk₁
  have hdk : d ≤ k := (le_max_right _ _).trans hk₁
  obtain ⟨hN0, hN12, hN16⟩ := size_bounds hk hN1 hN2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hlog : Real.logb 2 N ≤ 4 * k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hNpos]
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (4 * k) := by
      exact_mod_cast (hN16.trans_eq (by rw [pow_mul]; norm_num))
    calc (N : ℝ) ≤ (2 : ℝ) ^ (4 * k) := h2
      _ = (2 : ℝ) ^ ((4 * k : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (2 : ℝ) ^ (4 * (k : ℝ)) := by push_cast; rfl
  have hs : 256 * Fintype.card D ≤ d * (2 * k) := by
    have h1 : (Fintype.card D : ℝ) ≤ c * (4 * k) :=
      hsD.trans (mul_le_mul_of_nonneg_left hlog hc.le)
    have h2 : 512 * c * k ≤ d * k := mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg k)
    have h3 : (256 * Fintype.card D : ℝ) ≤ d * (2 * k) := by linarith
    exact_mod_cast h3
  have hnot : ¬ (4 ^ k) ^ (5 * d) < (R.oddMid ()).card := by
    rw [not_lt]
    have h1 : ((R.oddMid ()).card : ℝ) ≤ (N : ℝ) ^ d := hSo.trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN0) hda)
    have h2 : (R.oddMid ()).card ≤ N ^ d := by exact_mod_cast h1
    calc (R.oddMid ()).card ≤ N ^ d := h2
      _ ≤ (16 ^ k) ^ d := Nat.pow_le_pow_left hN16 d
      _ = (4 ^ k) ^ (2 * d) := by
          rw [show (16 : ℕ) = 4 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ (4 ^ k) ^ (5 * d) := Nat.pow_le_pow_right (by positivity) (by omega)
  have hG : (4 ^ k) ^ 2 < 10 ^ 7 * d * Fintype.card Γ := by
    rw [← not_le]
    exact fun h => hnot (theorem1_tradeoff hk hd1 (by omega) hN1 hN2 R hR hs h)
  have hNsq : N ^ 2 ≤ 144 * (10 ^ 7 * d * Fintype.card Γ) := by
    have h1 : N ^ 2 ≤ (12 * 4 ^ k) ^ 2 := Nat.pow_le_pow_left hN12.le 2
    have h2 : (12 * 4 ^ k) ^ 2 = 144 * (4 ^ k) ^ 2 := by ring
    omega
  have hNsq' : (N : ℝ) ^ 2 ≤ 144 * (10 ^ 7 * d * Fintype.card Γ) := by exact_mod_cast hNsq
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

/-! ### Corollary 2 -/

private abbrev φ₂ : ZMod 6 →+* ZMod 2 := ZMod.castHom (show 2 ∣ 6 by norm_num) (ZMod 2)

private abbrev φ₃ : ZMod 6 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 6 by norm_num) (ZMod 3)

private def crt (p : ZMod 2) (t : ZMod 3) : ZMod 6 := 3 * (p.val : ZMod 6) + 4 * (t.val : ZMod 6)

private lemma crt_cast : ∀ z : ZMod 6, crt (φ₂ z) (φ₃ z) = z := by decide

private lemma cast_bitv {A : Type} [Semiring A] (f : ZMod 6 →+* A) (b : Bool) :
    f (bitv b) = bitv b := by
  cases b <;> simp [bitv]

/-- A weighted `MOD 6` output as one binary and one ternary score. -/
private def toRep {V Γ I : Type} (R : Rep6 V Γ I) : Rep V Γ I Unit Unit where
  bottom := R.bottom
  midBot := R.midBot
  midIn := R.midIn
  midOff := R.midOff
  midAcc := R.midAcc
  binMid _ i := φ₂ (R.outMid i)
  binBot _ g := φ₂ (R.outBot g)
  binIn _ v := φ₂ (R.outIn v)
  binOff _ := φ₂ R.outOff
  terMid _ i := φ₃ (R.outMid i)
  terBot _ g := φ₃ (R.outBot g)
  terIn _ v := φ₃ (R.outIn v)
  terOff _ := φ₃ R.outOff
  table p t := R.acc (crt (p ()) (t ()))

private lemma toRep_eval {V Γ I : Type} [Fintype V] [Fintype Γ] [Fintype I] (R : Rep6 V Γ I)
    (x : V → Bool) : (toRep R).eval x = R.eval x := by
  have hb : (toRep R).binScore () x = φ₂ (R.outArg x) := by
    simp only [Rep6.outArg, map_add, map_sum, map_mul, cast_bitv]
    rfl
  have ht : (toRep R).terScore () x = φ₃ (R.outArg x) := by
    simp only [Rep6.outArg, map_add, map_sum, map_mul, cast_bitv]
    rfl
  change R.acc (crt ((toRep R).binScore () x) ((toRep R).terScore () x)) = R.acc (R.outArg x)
  rw [hb, ht, crt_cast]

private lemma one_le_logb {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) ≤ Real.logb 2 N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact h2

/-- Corollary 2, total gates: one weighted MOD 6 output, any accepting set. -/
theorem corollary2 :
    ∃ (N0 : ℕ) (δ : ℝ), 0 < δ ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ {Γ I : Type} [Fintype Γ] [Fintype I] (R : Rep6 (Fin N) Γ I),
        (∀ x, R.eval x = spec1.famN N x) →
        δ * (N : ℝ) ^ 2 ≤ (Fintype.card Γ : ℝ) + Fintype.card I := by
  obtain ⟨N0, δ, hδ, h⟩ := theorem1 2 1 two_pos one_pos
  refine ⟨max N0 2, min δ 1, lt_min hδ one_pos, ?_⟩
  intro N hN Γ I _ _ R hR
  have hlog := one_le_logb ((le_max_right _ _).trans hN)
  have hN2nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hcardI : ((toRep R).oddMid ()).card ≤ Fintype.card I := Finset.card_le_univ _
  by_cases hS : (((toRep R).oddMid ()).card : ℝ) ≤ (N : ℝ) ^ (2 : ℝ)
  · have key := h N ((le_max_left _ _).trans hN) (toRep R)
      (fun x => (toRep_eval R x).trans (hR x))
      (by rw [Fintype.card_unit, Nat.cast_one, one_mul]; exact hlog) hS
    calc min δ 1 * (N : ℝ) ^ 2 ≤ δ * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hN2nn
      _ ≤ Fintype.card Γ := key
      _ ≤ (Fintype.card Γ : ℝ) + Fintype.card I := le_add_of_nonneg_right (Nat.cast_nonneg _)
  · rw [not_le, Real.rpow_two] at hS
    calc min δ 1 * (N : ℝ) ^ 2 ≤ 1 * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hN2nn
      _ = (N : ℝ) ^ 2 := one_mul _
      _ ≤ ((toRep R).oddMid ()).card := hS.le
      _ ≤ Fintype.card I := by exact_mod_cast hcardI
      _ ≤ (Fintype.card Γ : ℝ) + Fintype.card I := le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Corollary 2, bottom gates: polynomially many middle gates of odd output multiplicity. -/
theorem corollary2_bottom (a : ℝ) (ha : 0 < a) :
    ∃ (N0 : ℕ) (δ : ℝ), 0 < δ ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ {Γ I : Type} [Fintype Γ] [Fintype I] (R : Rep6 (Fin N) Γ I),
        (∀ x, R.eval x = spec1.famN N x) →
        ((Finset.univ.filter fun i => ZMod.castHom (show 2 ∣ 6 by norm_num) (ZMod 2) (R.outMid i) ≠ 0).card : ℝ)
          ≤ (N : ℝ) ^ a →
        δ * (N : ℝ) ^ 2 ≤ Fintype.card Γ := by
  obtain ⟨N0, δ, hδ, h⟩ := theorem1 a 1 ha one_pos
  refine ⟨max N0 2, δ, hδ, ?_⟩
  intro N hN Γ I _ _ R hR hS
  have hlog := one_le_logb ((le_max_right _ _).trans hN)
  exact h N ((le_max_left _ _).trans hN) (toRep R) (fun x => (toRep_eval R x).trans (hR x))
    (by rw [Fintype.card_unit, Nat.cast_one, one_mul]; exact hlog) hS

end VectorScores
