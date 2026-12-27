module

public import Model
public import Family
public import Separate
public import SepCircuit
public import SharedScores
public import IndependentCount
public import UnionBound

@[expose] public section

/-!
Theorem 7 (vectors of binary and ternary scores) and Corollary 8, assembled from the
separation of three words, the separated circuit form and the shared rank bound.
-/

namespace VectorScores

open Finset

private theorem bitv_xor (a : Bool) (p : Prop) [Decidable p] :
    (bitv (a ^^ decide p) : ZMod 2) = bitv a + if p then 1 else 0 := by
  by_cases h : p <;> cases a <;> simp [bitv, h, CharTwo.add_self_eq_zero]

open scoped Classical in
/-- Theorem 7 at one scale, any family parameters, inputs embedded in any variable set:
`2^b 3^(2s) min(I, B) ≥ (32/17)^(d h / 2)`. -/
theorem joint_core {k m' L d : ℕ} (hk : 200 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ 4 * k ^ 2)
    (hrm : d * k ≤ m')
    {V Γ I B D : Type} [Fintype V] [DecidableEq V] [Fintype Γ] [Fintype I] [Fintype B]
    [Fintype D] (R : Rep V Γ I B D) (ι : Var k (16 * m') L → V) (hι : Function.Injective ι)
    (hR : ∀ y, R.eval (ext ι y) = fam k m' L y)
    (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2) :
    (32 / 17 : ℝ) ^ (d * k) ≤ (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) *
      (min (independentCost fun i b => R.binMid b i) (∏ b, (2 * (R.oddMid b).card + 1)) : ℕ) := by
  obtain ⟨e, haux, hw, hbot, hin⟩ :=
    three_words R.bottom ι hι hk hd hdk rfl hrm hG (fun _ => false)
  obtain ⟨N, P, hraw, htest, hpw, hNs, -, hPp⟩ :=
    Rep.exists_circuit R (fun x y z => ext ι (e x y z)) hbot hin
  obtain ⟨c₀, hc⟩ : ∃ c₀ : Bool, ∀ x y z, auxParity (e x y z) = c₀ :=
    ⟨auxParity (e (fun _ => false) (fun _ => false) (fun _ => false)), fun x y z => by
      unfold auxParity
      simp only [haux]⟩
  have hpos : 0 < 16 * (d * k) := by
    have : 0 < d * k := Nat.mul_pos (by omega) (by omega)
    omega
  have hex : ∀ z x y, (bitv (R.table (N.jointColor P z x y).1 (N.jointColor P z x y).2) : ZMod 2) =
      bitv c₀ + ballMode (d * k) z x y := by
    intro z x y
    have h1 : N.jointColor P z x y = (fun b => R.binScore b (ext ι (e x y z)),
        fun d => R.terScore d (ext ι (e x y z))) :=
      Prod.ext (funext fun b => hPp b z x y) (hNs z x y)
    rw [h1]
    change (bitv (R.eval (ext ι (e x y z))) : ZMod 2) = _
    rw [hR, fam, hc, decide_eq_decide.mpr (hw x y z)]
    exact bitv_xor c₀ _
  have key := Circuit.shared_sixteenth_bound hpos rfl N P hraw htest
    (fun q => bitv (R.table q.1 q.2)) (bitv c₀) hex
  have e1 : Circuit.binaryWeights P = fun i b => R.binMid b i := by
    funext i b
    simp only [Circuit.binaryWeights, hpw]
  have e2 : ∀ b, (P b).odd = R.oddMid b := by
    intro b
    unfold Circuit.odd Rep.oddMid
    rw [hpw]
  rw [e1] at key
  simp only [e2] at key
  exact key

open scoped Classical in
/-- Theorem 7 for the first family on N inputs. -/
theorem theorem7 {k d N : ℕ} (hk : 200 ≤ k) (hd : 1 ≤ d) (hd2 : d ≤ 2 * k)
    (hN1 : spec1.len k ≤ N) (hN2 : N < spec1.len (k + 1))
    {Γ I B D : Type} [Fintype Γ] [Fintype I] [Fintype B] [Fintype D] (R : Rep (Fin N) Γ I B D)
    (hR : ∀ x, R.eval x = spec1.famN N x)
    (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2) :
    (32 / 17 : ℝ) ^ (d * k) ≤ (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) *
      (min (independentCost fun i b => R.binMid b i) (∏ b, (2 * (R.oddMid b).card + 1)) : ℕ) := by
  have hk4 : 4 ≤ k := by omega
  obtain ⟨ι, hι, hfam⟩ :=
    spec1.famN_ext hk4 (Spec.scale_eq spec1 spec1_strictMono hk4 hN1 hN2) hN1
  have hdk : d ≤ 4 * k ^ 2 := by nlinarith
  have hrm : d * k ≤ 2 * k ^ 2 := by nlinarith
  exact joint_core (m' := 2 * k ^ 2) (L := 8 * k ^ 3) hk hd hdk hrm R ι hι
    (fun y => by rw [hR]; exact hfam y) hG

/-- Theorem 7, consequence: `1 ≤ b ≤ d h/128`, `s ≤ d h/128` give `S_∪ > b n^(2d/(5b))`. -/
theorem theorem7_union {k d N : ℕ} (hk : 200 ≤ k) (hd : 1 ≤ d) (hd2 : d ≤ 2 * k)
    (hN1 : spec1.len k ≤ N) (hN2 : N < spec1.len (k + 1))
    {Γ I B D : Type} [Fintype Γ] [Fintype I] [Fintype B] [Fintype D] (R : Rep (Fin N) Γ I B D)
    (hR : ∀ x, R.eval x = spec1.famN N x)
    (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2)
    (hb : 1 ≤ Fintype.card B) (hbd : 128 * Fintype.card B ≤ d * (2 * k))
    (hsd : 128 * Fintype.card D ≤ d * (2 * k)) :
    (Fintype.card B : ℝ) * ((4 : ℝ) ^ k) ^ ((2 * d : ℝ) / (5 * Fintype.card B)) < R.unionMid.card := by
  have h := theorem7 hk hd hd2 hN1 hN2 R hR hG
  have e : d * (2 * k) = 2 * (d * k) := by ring
  have hU : (univ.filter fun i => (fun b => R.binMid b i) ≠ 0) = R.unionMid := by
    ext i
    simp [Rep.unionMid]
  refine union_bound_of_cost hb (by omega) (by omega) ?_ h
  rw [← hU]
  exact (min_le_left _ _).trans (independentCost_le_choose fun i b => R.binMid b i)

/-! ### Arithmetic of the scales -/

private theorem exists_scale (S : Spec) {k₁ N : ℕ} (h : S.len k₁ ≤ N) :
    ∃ k, k₁ ≤ k ∧ S.len k ≤ N ∧ N < S.len (k + 1) := by
  refine ⟨Nat.findGreatest (fun j => S.len j ≤ N) N,
    Nat.le_findGreatest ((S.le_len k₁).trans h) h,
    Nat.findGreatest_spec (P := fun j => S.len j ≤ N) ((S.le_len k₁).trans h) h, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have := Nat.le_findGreatest (P := fun j => S.len j ≤ N) ((S.le_len _).trans hcon) hcon
  omega

private theorem cube_le_two_pow {k : ℕ} (hk : 20 ≤ k) : 104 * (k + 1) ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private theorem quartic_le_two_pow {k : ℕ} (hk : 30 ≤ k) : 192 * (k + 1) ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1 + 1) ^ 4 ≤ 2 * (n + 1) ^ 4 := by
      have h30 : 30 ≤ n + 1 := by omega
      generalize n + 1 = m at h30 ⊢
      nlinarith [Nat.mul_le_mul h30 h30, Nat.mul_le_mul (Nat.mul_le_mul h30 h30) h30,
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h30 h30) h30) (le_refl m),
        Nat.mul_le_mul (Nat.mul_le_mul h30 (le_refl m)) (Nat.mul_le_mul (le_refl m) (le_refl m))]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private theorem scale_facts {k N : ℕ} (hk : 200 ≤ k) (h1 : 2 * 4 ^ k ≤ N) (h2 : N ≤ 9 * 4 ^ k) :
    (1 : ℝ) ≤ N ∧ (N : ℝ) ≤ (16 : ℝ) ^ k ∧ (N : ℝ) ^ 2 ≤ 144 * ((4 : ℝ) ^ k) ^ 2 ∧
      Real.logb 2 N ≤ 4 * k ∧ 2 * (k : ℝ) + 1 ≤ Real.logb 2 N := by
  have h4 : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h16 : (16 : ℕ) ^ k = 4 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
  have hN16 : N ≤ 16 ^ k := by rw [h16]; nlinarith
  have hN1 : 1 ≤ N := by omega
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hN16' : (N : ℝ) ≤ (16 : ℝ) ^ k := by exact_mod_cast hN16
  have h2' : (N : ℝ) ≤ 9 * (4 : ℝ) ^ k := by exact_mod_cast h2
  have h1' : 2 * (4 : ℝ) ^ k ≤ N := by exact_mod_cast h1
  refine ⟨hN1', hN16', ?_, ?_, ?_⟩
  · have hp : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    nlinarith
  · rw [Real.logb_le_iff_le_rpow one_lt_two hNpos]
    have : (2 : ℝ) ^ (4 * (k : ℝ)) = 16 ^ k := by
      rw [show (4 * (k : ℝ)) = ((4 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
      norm_num
    rw [this]
    exact hN16'
  · rw [Real.le_logb_iff_rpow_le one_lt_two hNpos]
    have : (2 : ℝ) ^ (2 * (k : ℝ) + 1) = 2 * 4 ^ k := by
      rw [show (2 * (k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_succ, pow_mul]
      norm_num
      ring
    rw [this]
    exact h1'

private theorem scale_facts1 {k N : ℕ} (hk : 200 ≤ k) (h1 : spec1.len k ≤ N)
    (h2 : N < spec1.len (k + 1)) :
    (1 : ℝ) ≤ N ∧ (N : ℝ) ≤ (16 : ℝ) ^ k ∧ (N : ℝ) ^ 2 ≤ 144 * ((4 : ℝ) ^ k) ^ 2 ∧
      Real.logb 2 N ≤ 4 * k ∧ 2 * (k : ℝ) + 1 ≤ Real.logb 2 N := by
  rw [spec1_len] at h1 h2
  have h3 := cube_le_two_pow (k := k) (by omega)
  have h4 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h5 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  exact scale_facts hk (by omega) (by omega)

private theorem scale_facts2 {k N : ℕ} (hk : 200 ≤ k) (h1 : spec2.len k ≤ N)
    (h2 : N < spec2.len (k + 1)) :
    (1 : ℝ) ≤ N ∧ (N : ℝ) ≤ (16 : ℝ) ^ k ∧ (N : ℝ) ^ 2 ≤ 144 * ((4 : ℝ) ^ k) ^ 2 ∧
      Real.logb 2 N ≤ 4 * k ∧ 2 * (k : ℝ) + 1 ≤ Real.logb 2 N := by
  rw [spec2_len] at h1 h2
  have h3 := quartic_le_two_pow (k := k) (by omega)
  have h4 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h5 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  exact scale_facts hk (by omega) (by omega)

/-- `(32/17)^64 > 9`: few ternary scores cannot pay for the rank. -/
private theorem pow_gap {s r : ℕ} (hr : 1 ≤ r) (hs : 64 * s ≤ r) :
    (3 : ℝ) ^ (2 * s) < (32 / 17 : ℝ) ^ r := by
  have h9 : (9 : ℝ) < (32 / 17 : ℝ) ^ 64 := by norm_num
  have h1 : (1 : ℝ) < 32 / 17 := by norm_num
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simpa using one_lt_pow₀ h1 (by omega : r ≠ 0)
  · calc (3 : ℝ) ^ (2 * s) = 9 ^ s := by rw [pow_mul]; norm_num
      _ < ((32 / 17 : ℝ) ^ 64) ^ s := pow_lt_pow_left₀ h9 (by norm_num) (by omega)
      _ = (32 / 17 : ℝ) ^ (64 * s) := by rw [pow_mul]
      _ ≤ (32 / 17 : ℝ) ^ r := pow_le_pow_right₀ h1.le hs

/-- The union size as a natural-number bound: `S_∪ ≤ N^a ≤ 16^(k A)`. -/
private theorem union_le_pow {N k A S : ℕ} {a : ℝ} (hN1 : (1 : ℝ) ≤ N)
    (hN16 : (N : ℝ) ≤ (16 : ℝ) ^ k) (hA : a ≤ A) (hU : (S : ℝ) ≤ (N : ℝ) ^ a) :
    (S : ℝ) ≤ ((16 : ℝ) ^ k) ^ A :=
  calc (S : ℝ) ≤ (N : ℝ) ^ a := hU
    _ ≤ (N : ℝ) ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hA
    _ = (N : ℝ) ^ A := Real.rpow_natCast _ _
    _ ≤ ((16 : ℝ) ^ k) ^ A := pow_le_pow_left₀ (by linarith) hN16 A

/-- Theorem 7, asymptotic form: fixed number b of binary scores, `s ≤ c log N`,
`S_∪ ≤ N^a` force `G ≥ δ N²`. -/
theorem theorem7_quadratic (b : ℕ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ (N0 : ℕ) (δ : ℝ), 0 < δ ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ {Γ I B D : Type} [Fintype Γ] [Fintype I] [Fintype B] [Fintype D]
        (R : Rep (Fin N) Γ I B D), Fintype.card B = b →
        (∀ x, R.eval x = spec1.famN N x) →
        (Fintype.card D : ℝ) ≤ c * Real.logb 2 N →
        (R.unionMid.card : ℝ) ≤ (N : ℝ) ^ a →
        δ * (N : ℝ) ^ 2 ≤ Fintype.card Γ := by
  -- positivity of `a` is not needed for the argument
  have _ := ha
  obtain ⟨A, hA⟩ : ∃ A : ℕ, a ≤ A := ⟨⌈a⌉₊, Nat.le_ceil a⟩
  obtain ⟨cN, hcN⟩ : ∃ cN : ℕ, c ≤ cN := ⟨⌈c⌉₊, Nat.le_ceil c⟩
  obtain ⟨d, hd1, hd5, hd256⟩ : ∃ d : ℕ, 1 ≤ d ∧ 5 * A * b ≤ d ∧ 256 * cN ≤ d :=
    ⟨1 + 5 * A * b + 256 * cN, by omega, by omega, by omega⟩
  obtain ⟨k₁, hk200, hkd, hkb⟩ : ∃ k₁ : ℕ, 200 ≤ k₁ ∧ d ≤ k₁ ∧ 64 * b ≤ k₁ :=
    ⟨200 + d + 64 * b, by omega, by omega, by omega⟩
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  refine ⟨spec1.len k₁, 1 / (144 * 10 ^ 7 * d), by positivity, ?_⟩
  intro N hN Γ I B D _ _ _ _ R hB hR hD hU
  obtain ⟨k, hkk, hN1, hN2⟩ := exists_scale spec1 hN
  have hk : 200 ≤ k := hk200.trans hkk
  obtain ⟨hNpos, hN16, hNsq, hlog, -⟩ := scale_facts1 hk hN1 hN2
  by_contra hcon
  rw [not_le] at hcon
  have hX : (0 : ℝ) < 144 * 10 ^ 7 * d := by positivity
  have hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2 := by
    have h1 : (Fintype.card Γ : ℝ) * (144 * 10 ^ 7 * d) < (N : ℝ) ^ 2 := by
      rw [show 1 / (144 * 10 ^ 7 * (d : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 / (144 * 10 ^ 7 * d) by
        ring] at hcon
      exact (lt_div_iff₀ hX).mp hcon
    have h2 : (10 ^ 7 * d * Fintype.card Γ : ℝ) ≤ ((4 : ℝ) ^ k) ^ 2 := by nlinarith
    exact_mod_cast h2
  have hsD : Fintype.card D ≤ 4 * cN * k := by
    have h1 : (Fintype.card D : ℝ) ≤ 4 * cN * k :=
      calc (Fintype.card D : ℝ) ≤ c * Real.logb 2 N := hD
        _ ≤ c * (4 * k) := mul_le_mul_of_nonneg_left hlog hc.le
        _ ≤ cN * (4 * k) := mul_le_mul_of_nonneg_right hcN (by positivity)
        _ = 4 * cN * k := by ring
    exact_mod_cast h1
  have hsd : 128 * Fintype.card D ≤ d * (2 * k) := by
    nlinarith [Nat.mul_le_mul_right k hd256]
  have hd2 : d ≤ 2 * k := by omega
  have hdk1 : 1 ≤ d * k := Nat.mul_pos (by omega) (by omega)
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · -- no binary score
    have h := theorem7 hk hd1 hd2 hN1 hN2 R hR hG
    have hBe : IsEmpty B := Fintype.card_eq_zero_iff.mp (hB.trans hb0)
    have hmin : min (independentCost fun i b => R.binMid b i)
        (∏ b, (2 * (R.oddMid b).card + 1)) ≤ 1 := by
      refine (min_le_right _ _).trans ?_
      rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hmin' : ((min (independentCost fun i b => R.binMid b i)
        (∏ b, (2 * (R.oddMid b).card + 1)) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmin
    rw [hB, hb0, pow_zero, one_mul] at h
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * Fintype.card D) := by positivity
    have hgap := pow_gap hdk1 (show 64 * Fintype.card D ≤ d * k by nlinarith)
    nlinarith
  · have hbB : 1 ≤ Fintype.card B := by omega
    have hbd : 128 * Fintype.card B ≤ d * (2 * k) := by
      rw [hB]
      nlinarith [Nat.mul_le_mul hd1 (hkb.trans hkk)]
    have hu := theorem7_union hk hd1 hd2 hN1 hN2 R hR hG hbB hbd hsd
    rw [hB] at hu
    have hbpos' : (0 : ℝ) < b := by exact_mod_cast hbpos
    have h4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hT : ((16 : ℝ) ^ k) ^ A ≤ ((4 : ℝ) ^ k) ^ ((2 * d : ℝ) / (5 * b)) := by
      have e1 : ((16 : ℝ) ^ k) ^ A = ((4 : ℝ) ^ k) ^ ((2 * A : ℕ) : ℝ) := by
        have e0 : (16 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [Real.rpow_natCast, pow_mul, e0]
      rw [e1]
      refine Real.rpow_le_rpow_of_exponent_le h4k ?_
      rw [le_div_iff₀ (by positivity)]
      have : ((5 * A * b : ℕ) : ℝ) ≤ d := by exact_mod_cast hd5
      push_cast at this ⊢
      linarith
    have hS := (union_le_pow hNpos hN16 hA hU).trans hT
    have hT0 : (0 : ℝ) ≤ ((4 : ℝ) ^ k) ^ ((2 * d : ℝ) / (5 * b)) := by positivity
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hbpos
    have hbT := mul_le_mul_of_nonneg_right hb1 hT0
    linarith

open scoped Classical in
private theorem oddMid_subset_unionMid {V Γ I B D : Type} [Fintype I] (R : Rep V Γ I B D)
    (β : B) : R.oddMid β ⊆ R.unionMid := by
  intro i hi
  have hne : R.binMid β i ≠ 0 := (Finset.mem_filter.mp hi).2
  unfold Rep.unionMid
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne (congrFun h0 β)⟩

/-- Corollary 8: the second family; `b ≤ c log N`, `s ≤ c (log N)²`, `S_∪ ≤ N^a` force
`G ≥ δ N² / log N`. -/
theorem corollary8 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ (N0 : ℕ) (δ : ℝ), 0 < δ ∧ ∀ N : ℕ, N0 ≤ N →
      ∀ {Γ I B D : Type} [Fintype Γ] [Fintype I] [Fintype B] [Fintype D]
        (R : Rep (Fin N) Γ I B D),
        (∀ x, R.eval x = spec2.famN N x) →
        (Fintype.card B : ℝ) ≤ c * Real.logb 2 N →
        (Fintype.card D : ℝ) ≤ c * (Real.logb 2 N) ^ 2 →
        (R.unionMid.card : ℝ) ≤ (N : ℝ) ^ a →
        δ * (N : ℝ) ^ 2 / Real.logb 2 N ≤ Fintype.card Γ := by
  -- positivity of `a` is not needed for the argument
  have _ := ha
  obtain ⟨A, hA⟩ : ∃ A : ℕ, a ≤ A := ⟨⌈a⌉₊, Nat.le_ceil a⟩
  obtain ⟨cN, hcN⟩ : ∃ cN : ℕ, c ≤ cN := ⟨⌈c⌉₊, Nat.le_ceil c⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = cN * (76 + 16 * A) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * E + 2 := ⟨_, rfl⟩
  have hCpos : (0 : ℝ) < C := by
    have : 0 < C := by omega
    exact_mod_cast this
  refine ⟨spec2.len (200 + C), 2 / (144 * 10 ^ 7 * C), by positivity, ?_⟩
  intro N hN Γ I B D _ _ _ _ R hR hBc hDc hU
  obtain ⟨k, hkk, hN1, hN2⟩ := exists_scale spec2 hN
  have hk : 200 ≤ k := by omega
  have hCk : C ≤ k := by omega
  obtain ⟨hNpos, hN16, hNsq, hlog, hlog2⟩ := scale_facts2 hk hN1 hN2
  have hkpos : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hL : (0 : ℝ) < Real.logb 2 N := by linarith
  by_contra hcon
  rw [not_le] at hcon
  have hX : (0 : ℝ) < 144 * 10 ^ 7 * C := by positivity
  have hG : 10 ^ 7 * (C * k) * Fintype.card Γ ≤ (4 ^ k) ^ 2 := by
    have h1 : (Fintype.card Γ : ℝ) * Real.logb 2 N < 2 / (144 * 10 ^ 7 * C) * (N : ℝ) ^ 2 :=
      (lt_div_iff₀ hL).mp hcon
    have h2 : (Fintype.card Γ : ℝ) * Real.logb 2 N * (144 * 10 ^ 7 * C) < 2 * (N : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_right h1 hX
      rwa [show 2 / (144 * 10 ^ 7 * (C : ℝ)) * (N : ℝ) ^ 2 * (144 * 10 ^ 7 * C) =
        2 * (N : ℝ) ^ 2 by field_simp] at this
    have h3 : (Fintype.card Γ : ℝ) * (2 * k) * (144 * 10 ^ 7 * C) ≤
        (Fintype.card Γ : ℝ) * Real.logb 2 N * (144 * 10 ^ 7 * C) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hX.le
    have h4 : (10 ^ 7 * (C * k) * Fintype.card Γ : ℝ) ≤ ((4 : ℝ) ^ k) ^ 2 := by nlinarith
    exact_mod_cast h4
  have hk4 : 4 ≤ k := by omega
  obtain ⟨ι, hι, hfam⟩ :=
    spec2.famN_ext hk4 (Spec.scale_eq spec2 spec2_strictMono hk4 hN1 hN2) hN1
  have hkk2 : k * k ≤ k * k * k := Nat.le_mul_of_pos_right _ (by omega)
  have hCkk : C * k ≤ k * k := Nat.mul_le_mul_right k hCk
  have hd1 : 1 ≤ C * k := Nat.mul_pos (by omega) (by omega)
  have hdk : C * k ≤ 4 * k ^ 2 := by nlinarith
  have hrm : C * k * k ≤ 4 * k ^ 3 := by nlinarith [Nat.mul_le_mul_right k hCkk]
  have h := joint_core (m' := 4 * k ^ 3) (L := 0) hk hd1 hdk hrm R ι hι
    (fun y => by rw [hR]; exact hfam y) hG
  -- sizes of the score vectors
  have hbB : Fintype.card B ≤ 4 * cN * k := by
    have h1 : (Fintype.card B : ℝ) ≤ 4 * cN * k :=
      calc (Fintype.card B : ℝ) ≤ c * Real.logb 2 N := hBc
        _ ≤ c * (4 * k) := mul_le_mul_of_nonneg_left hlog hc.le
        _ ≤ cN * (4 * k) := mul_le_mul_of_nonneg_right hcN (by positivity)
        _ = 4 * cN * k := by ring
    exact_mod_cast h1
  have hsD : Fintype.card D ≤ 16 * cN * k ^ 2 := by
    have h1 : (Fintype.card D : ℝ) ≤ 16 * cN * (k : ℝ) ^ 2 :=
      calc (Fintype.card D : ℝ) ≤ c * (Real.logb 2 N) ^ 2 := hDc
        _ ≤ c * (4 * k) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hlog 2) hc.le
        _ ≤ cN * (4 * k) ^ 2 := mul_le_mul_of_nonneg_right hcN (by positivity)
        _ = 16 * cN * (k : ℝ) ^ 2 := by ring
    exact_mod_cast h1
  -- every odd set is inside the union
  have hS : R.unionMid.card ≤ 2 ^ (4 * k * A) := by
    have h1 : (R.unionMid.card : ℝ) ≤ ((16 : ℝ) ^ k) ^ A := union_le_pow hNpos hN16 hA hU
    have h2 : R.unionMid.card ≤ (16 ^ k) ^ A := by exact_mod_cast h1
    have h3 : (16 ^ k) ^ A = 2 ^ (4 * k * A) := by
      rw [pow_mul, pow_mul]
      norm_num
    omega
  have hodd : ∀ β, 2 * (R.oddMid β).card + 1 ≤ 2 ^ (4 * k * A + 2) := by
    intro β
    have hc1 := Finset.card_le_card (oddMid_subset_unionMid R β)
    have hp1 : 1 ≤ 2 ^ (4 * k * A) := Nat.one_le_two_pow
    have hp2 : 2 ^ (4 * k * A + 2) = 4 * 2 ^ (4 * k * A) := by ring
    omega
  have hprod : ∏ β, (2 * (R.oddMid β).card + 1) ≤ 2 ^ ((4 * k * A + 2) * Fintype.card B) := by
    rw [pow_mul]
    exact Finset.prod_le_pow_card _ _ _ fun β _ => hodd β
  have hexp : Fintype.card B + 4 * Fintype.card D + (4 * k * A + 2) * Fintype.card B ≤
      E * k ^ 2 := by
    have hk2 : k ≤ k ^ 2 := by nlinarith
    have h1 := Nat.mul_le_mul_left (4 * k * A + 2) hbB
    have h2 := Nat.mul_le_mul_left (12 * cN) hk2
    rw [hE]
    linarith
  have hrhs : (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) *
      (min (independentCost fun i b => R.binMid b i) (∏ b, (2 * (R.oddMid b).card + 1)) : ℕ) ≤
      (2 : ℝ) ^ (E * k ^ 2) := by
    have hm : ((min (independentCost fun i b => R.binMid b i)
        (∏ b, (2 * (R.oddMid b).card + 1)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((4 * k * A + 2) * Fintype.card B) := by
      exact_mod_cast (min_le_right _ _).trans hprod
    have h3 : (3 : ℝ) ^ (2 * Fintype.card D) ≤ (2 : ℝ) ^ (4 * Fintype.card D) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc (2 : ℝ) ^ Fintype.card B * 3 ^ (2 * Fintype.card D) *
          (min (independentCost fun i b => R.binMid b i)
            (∏ b, (2 * (R.oddMid b).card + 1)) : ℕ)
        ≤ (2 : ℝ) ^ Fintype.card B * 2 ^ (4 * Fintype.card D) *
          2 ^ ((4 * k * A + 2) * Fintype.card B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hm (Nat.cast_nonneg _)
            (by positivity)
      _ = (2 : ℝ) ^ (Fintype.card B + 4 * Fintype.card D +
          (4 * k * A + 2) * Fintype.card B) := by rw [pow_add, pow_add]
      _ ≤ (2 : ℝ) ^ (E * k ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
  have hlhs : (2 : ℝ) ^ ((E + 1) * k ^ 2) ≤ (32 / 17 : ℝ) ^ (C * k * k) := by
    have e : (32 / 17 : ℝ) ^ (C * k * k) = ((32 / 17 : ℝ) ^ 2) ^ ((E + 1) * k ^ 2) := by
      rw [← pow_mul]
      congr 1
      rw [hC]
      ring
    rw [e]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ (32 / 17) ^ 2) _
  have hlt : (2 : ℝ) ^ (E * k ^ 2) < (2 : ℝ) ^ ((E + 1) * k ^ 2) := by
    refine pow_lt_pow_right₀ (by norm_num) ?_
    have : 0 < k ^ 2 := by positivity
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self E) this
  linarith

end VectorScores
