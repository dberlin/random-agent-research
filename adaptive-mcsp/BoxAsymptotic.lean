module

public import CircuitCount
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical Filter
noncomputable section

/-!
# Asymptotic Theorem 2: Sharp `p`-Box Cover Lower and Upper Bounds

This file formalizes the asymptotic Theorem 2 of `Paper.typ` end-to-end by combining:
- `BoxTheorem.box_lower_charged_balanced` (finite `p`-box lower bound from Lemma 3 witnesses),
- `CircuitCount.circuit_count_addressBank_le` (circuit-counting upper bound on `|A_a|`), and
- `CircuitCount.shared_prefix_box_cover` + `CircuitCount.selector_cost_of_indicators`
  (shared-prefix `p`-box cover upper bound on a single balanced partition of `Fin (2 ^ n)`).
-/

/-! ## Section 1: Standard `n`-Bit Bank, Equivalence Transport, and Counting -/

/-- The standard `n`-bit input bank on `Fin (2 ^ n)`: constants `false`, `true` and
the `n` coordinate projections `x ↦ x.val.testBit i`. -/
def bitBankFinset (n : ℕ) : Finset (Wire (Fin (2 ^ n))) :=
  {fun _ => false, fun _ => true} ∪
    univ.image (fun i : Fin n => fun x : Fin (2 ^ n) => x.val.testBit i.val)

/-- The `Set`-valued standard `n`-bit input bank on `Fin (2 ^ n)`. -/
def bitBank (n : ℕ) : Bank (Fin (2 ^ n)) := (bitBankFinset n : Set (Wire (Fin (2 ^ n))))

theorem card_bitBankFinset_le (n : ℕ) : (bitBankFinset n).card ≤ n + 2 := by
  have h1 : ({fun _ => false, fun _ => true} : Finset (Wire (Fin (2 ^ n)))).card ≤ 2 :=
    card_le_two
  have h2 : (univ.image (fun i : Fin n => fun x : Fin (2 ^ n) => x.val.testBit i.val)).card ≤ n :=
    card_image_le.trans (by simp)
  exact (card_union_le _ _).trans (by omega)

theorem false_mem_bitBank (n : ℕ) : (fun _ : Fin (2 ^ n) => false) ∈ bitBank n := by
  simp [bitBank, bitBankFinset]

theorem true_mem_bitBank (n : ℕ) : (fun _ : Fin (2 ^ n) => true) ∈ bitBank n := by
  simp [bitBank, bitBankFinset]

theorem testBit_mem_bitBank (n : ℕ) (i : Fin n) :
    (fun x : Fin (2 ^ n) => x.val.testBit i.val) ∈ bitBank n := by
  simp only [bitBank, bitBankFinset, coe_union, coe_image, coe_univ, Set.image_univ,
    Set.mem_union, Set.mem_range]
  exact Or.inr ⟨i, rfl⟩

/-- Pull back a truth table along a bijection `e : D₁ ≃ D₂`. -/
def pullWire {D₁ D₂ : Type} (e : D₁ ≃ D₂) (f : Wire D₂) : Wire D₁ := f ∘ e

theorem step_pullWire {D₁ D₂ : Type} (e : D₁ ≃ D₂) {S : Bank D₂} {f : Wire D₂}
    (h : Step S f) : Step (pullWire e '' S) (pullWire e f) := by
  cases h with
  | conj ha hb => exact .conj ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
  | disj ha hb => exact .disj ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
  | neg ha => exact .neg ⟨_, ha, rfl⟩

theorem builds_pullWire {D₁ D₂ : Type} (e : D₁ ≃ D₂) {S V : Bank D₂} {m : ℕ}
    (h : Builds S m V) : Builds (pullWire e '' S) m (pullWire e '' V) := by
  induction h with
  | start => exact .start
  | add _ hstep ih =>
    rw [Set.image_insert_eq]
    exact .add ih (step_pullWire e hstep)

theorem cost_pullWire {D₁ D₂ : Type} (e : D₁ ≃ D₂) {S T : Bank D₂} {a : ℕ}
    (h : Cost S a T) : Cost (pullWire e '' S) a (pullWire e '' T) := by
  intro U hU
  let U₂ : Bank D₂ := pullWire e.symm '' U
  have hSU₂ : S ⊆ U₂ := by
    intro g hg
    refine ⟨pullWire e g, hU ⟨g, hg, rfl⟩, ?_⟩
    funext x
    simp [pullWire]
  obtain ⟨m, hma, V, hbuild, hTV⟩ := h U₂ hSU₂
  have hbuild' := builds_pullWire e hbuild
  have hUeq : pullWire e '' U₂ = U := by
    ext f
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have : pullWire e (pullWire e.symm g) = g := by funext x; simp [pullWire]
      rwa [this]
    · intro hf
      refine ⟨pullWire e.symm f, ⟨f, hf, rfl⟩, ?_⟩
      funext x; simp [pullWire]
  rw [hUeq] at hbuild'
  exact ⟨m, hma, pullWire e '' V, hbuild', Set.image_mono hTV⟩

theorem cost_pullWire_singleton {D₁ D₂ : Type} (e : D₁ ≃ D₂) {S : Bank D₂} {a : ℕ} {f : Wire D₂}
    (h : Cost S a {f}) : Cost (pullWire e '' S) a {pullWire e f} := by
  simpa only [Set.image_singleton] using cost_pullWire e h

/-- Circuit-counting upper bound on `Fin (2 ^ n)` derived from `circuit_count_le`. -/
theorem circuit_count_bitBank_le (n a : ℕ) :
    Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} ≤
      3 * 3 ^ (n + 2) * 9 ^ a * (n + 2 + a) ^ (a + 1) := by
  have hcnt := circuit_count_le (bitBankFinset n) a
  refine hcnt.trans ?_
  have hc := card_bitBankFinset_le n
  have h1 : 3 ^ (bitBankFinset n).card ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by decide) hc
  have h2 : ((bitBankFinset n).card + a) ^ (a + 1) ≤ (n + 2 + a) ^ (a + 1) :=
    Nat.pow_le_pow_left (by omega) _
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h1)) h2

private theorem testBit_add_mul_two_pow_lt {a b k i : ℕ} (hi : i < k) :
    (a + 2 ^ k * b).testBit i = a.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hk : k = i + (k - i) := (Nat.add_sub_cancel' hi.le).symm
  have hsub : 1 ≤ k - i := by omega
  have h2k : 2 ^ k * b = 2 ^ i * (2 ^ (k - i) * b) := by
    conv_lhs => rw [hk, pow_add]
    ring
  rw [h2k, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  have heven : 2 ∣ 2 ^ (k - i) * b := by
    have : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsub, pow_succ']
    rw [this]
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) b
  rcases heven with ⟨m, hm⟩
  rw [hm, Nat.add_mul_mod_self_left]

private theorem testBit_add_mul_two_pow_ge {a b k j : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).testBit (k + j) = b.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ha, zero_add]

/-- Bit-packing equivalence between `Address (2 ^ w) (2 ^ u) (Fin (2 ^ (n - (w + u))))`
and `Fin (2 ^ n)` whenever `w + u ≤ n`. -/
def addressBitEquiv (n w u : ℕ) (hwu : w + u ≤ n) :
    Address (2 ^ w) (2 ^ u) (Fin (2 ^ (n - (w + u)))) ≃ Fin (2 ^ n) where
  toFun p :=
    ⟨p.1.1.val + 2 ^ w * p.1.2.val + 2 ^ (w + u) * p.2.val, by
      have hx : p.1.1.val < 2 ^ w := p.1.1.isLt
      have hy : p.1.2.val < 2 ^ u := p.1.2.isLt
      have hz : p.2.val < 2 ^ (n - (w + u)) := p.2.isLt
      have h1 : p.1.1.val + 2 ^ w * p.1.2.val < 2 ^ (w + u) := by
        rw [pow_add]
        calc
          p.1.1.val + 2 ^ w * p.1.2.val < 2 ^ w + 2 ^ w * p.1.2.val :=
            Nat.add_lt_add_right hx _
          _ = 2 ^ w * (p.1.2.val + 1) := by ring
          _ ≤ 2 ^ w * 2 ^ u := Nat.mul_le_mul_left _ hy
      have hpow : 2 ^ (w + u) * 2 ^ (n - (w + u)) = 2 ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hwu]
      calc
        p.1.1.val + 2 ^ w * p.1.2.val + 2 ^ (w + u) * p.2.val
          < 2 ^ (w + u) + 2 ^ (w + u) * p.2.val := Nat.add_lt_add_right h1 _
        _ = 2 ^ (w + u) * (p.2.val + 1) := by ring
        _ ≤ 2 ^ (w + u) * 2 ^ (n - (w + u)) := Nat.mul_le_mul_left _ hz
        _ = 2 ^ n := hpow⟩
  invFun x :=
    ((⟨x.val % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩,
      ⟨(x.val / 2 ^ w) % 2 ^ u, Nat.mod_lt _ (Nat.two_pow_pos u)⟩),
     ⟨x.val / 2 ^ (w + u), by
       rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (w + u))]
       have hpow : 2 ^ (n - (w + u)) * 2 ^ (w + u) = 2 ^ n := by
         rw [← pow_add, Nat.sub_add_cancel hwu]
       rw [hpow]
       exact x.isLt⟩)
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, z⟩
    have hx : x.val < 2 ^ w := x.isLt
    have hy : y.val < 2 ^ u := y.isLt
    have hxy : x.val + 2 ^ w * y.val < 2 ^ (w + u) := by
      rw [pow_add]
      calc
        x.val + 2 ^ w * y.val < 2 ^ w + 2 ^ w * y.val := Nat.add_lt_add_right hx _
        _ = 2 ^ w * (y.val + 1) := by ring
        _ ≤ 2 ^ w * 2 ^ u := Nat.mul_le_mul_left _ hy
    have h1 : (x.val + 2 ^ w * y.val + 2 ^ (w + u) * z.val) % 2 ^ w = x.val := by
      have hre : x.val + 2 ^ w * y.val + 2 ^ (w + u) * z.val =
          x.val + 2 ^ w * (y.val + 2 ^ u * z.val) := by rw [pow_add]; ring
      rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have h2 : ((x.val + 2 ^ w * y.val + 2 ^ (w + u) * z.val) / 2 ^ w) % 2 ^ u = y.val := by
      have hre : x.val + 2 ^ w * y.val + 2 ^ (w + u) * z.val =
          x.val + 2 ^ w * (y.val + 2 ^ u * z.val) := by rw [pow_add]; ring
      rw [hre, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hx, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    have h3 : (x.val + 2 ^ w * y.val + 2 ^ (w + u) * z.val) / 2 ^ (w + u) = z.val := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (w + u)), Nat.div_eq_of_lt hxy, zero_add]
    exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (Fin.ext h3)
  right_inv x := by
    apply Fin.ext
    dsimp only
    have h1 : x.val % 2 ^ w + 2 ^ w * ((x.val / 2 ^ w) % 2 ^ u) +
        2 ^ (w + u) * (x.val / 2 ^ (w + u)) = x.val := by
      have hdiv : x.val / 2 ^ (w + u) = (x.val / 2 ^ w) / 2 ^ u := by
        rw [pow_add, Nat.div_div_eq_div_mul]
      rw [hdiv, pow_add]
      have h2 := Nat.mod_add_div (x.val / 2 ^ w) (2 ^ u)
      have h3 := Nat.mod_add_div x.val (2 ^ w)
      calc
        x.val % 2 ^ w + 2 ^ w * (x.val / 2 ^ w % 2 ^ u) +
            2 ^ w * 2 ^ u * (x.val / 2 ^ w / 2 ^ u)
          = x.val % 2 ^ w + 2 ^ w * (x.val / 2 ^ w % 2 ^ u + 2 ^ u * (x.val / 2 ^ w / 2 ^ u)) := by
            ring
        _ = x.val % 2 ^ w + 2 ^ w * (x.val / 2 ^ w) := by rw [h2]
        _ = x.val := h3
    exact h1

theorem addressBank_subset_pullWire_bitBank (n w u : ℕ) (hwu : w + u ≤ n) :
    addressBank (2 ^ w) (2 ^ u) w u (Fin (2 ^ (n - (w + u)))) ⊆
      pullWire (addressBitEquiv n w u hwu) '' bitBank n := by
  intro f hf
  rcases hf with (rfl | rfl) | (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact ⟨fun _ => false, false_mem_bitBank n, rfl⟩
  · exact ⟨fun _ => true, true_mem_bitBank n, rfl⟩
  · refine ⟨fun x => x.val.testBit i.val, testBit_mem_bitBank n ⟨i.val, by omega⟩, ?_⟩
    funext p
    dsimp only [pullWire, Function.comp_apply, addressBitEquiv, Equiv.coe_fn_mk]
    have hre : p.1.1.val + 2 ^ w * p.1.2.val + 2 ^ (w + u) * p.2.val =
        p.1.1.val + 2 ^ w * (p.1.2.val + 2 ^ u * p.2.val) := by rw [pow_add]; ring
    rw [hre]
    exact testBit_add_mul_two_pow_lt i.isLt
  · refine ⟨fun x => x.val.testBit (w + j.val), testBit_mem_bitBank n ⟨w + j.val, by omega⟩, ?_⟩
    funext p
    dsimp only [pullWire, Function.comp_apply, addressBitEquiv, Equiv.coe_fn_mk]
    have hre : p.1.1.val + 2 ^ w * p.1.2.val + 2 ^ (w + u) * p.2.val =
        p.1.1.val + 2 ^ w * (p.1.2.val + 2 ^ u * p.2.val) := by rw [pow_add]; ring
    rw [hre, testBit_add_mul_two_pow_ge p.1.1.isLt]
    exact testBit_add_mul_two_pow_lt j.isLt

/-- Pull back a `Box D₂ V` along a bijection `e : D₁ ≃ D₂`. -/
def pullBox {D₁ D₂ V : Type} [Fintype D₁] [Fintype D₂] [Fintype V]
    (e : D₁ ≃ D₂) (B : Box D₂ V) : Box D₁ V where
  part v := (B.part v).map e.symm.toEmbedding
  disj i j hij := Finset.disjoint_map e.symm.toEmbedding |>.mpr (B.disj hij)
  cover := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : e x ∈ univ.biUnion B.part := B.cover ▸ mem_univ (e x)
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hx
    exact ⟨v, e x, hv, e.symm_apply_apply x⟩
  side v := {g : D₁ → Bool | pullWire e.symm g ∈ B.side v}

theorem pullBox_mem_iff {D₁ D₂ V : Type} [Fintype D₁] [Fintype D₂] [Fintype V]
    (e : D₁ ≃ D₂) (B : Box D₂ V) (g : D₁ → Bool) :
    (pullBox e B).mem g ↔ B.mem (pullWire e.symm g) := by
  constructor
  · intro h v
    obtain ⟨f, hf, hagree⟩ := h v
    refine ⟨pullWire e.symm f, hf, fun y hy => ?_⟩
    have hx : e.symm y ∈ (pullBox e B).part v :=
      Finset.mem_map.mpr ⟨y, hy, rfl⟩
    exact hagree (e.symm y) hx
  · intro h v
    obtain ⟨f, hf, hagree⟩ := h v
    refine ⟨pullWire e f, ?_, fun x hx => ?_⟩
    · show pullWire e.symm (pullWire e f) ∈ B.side v
      have : pullWire e.symm (pullWire e f) = f := by funext y; simp [pullWire]
      rwa [this]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      have := hagree y hy
      simpa [pullWire] using this

/-! ## Section 2: Elementary Growth and Logarithm Helpers -/

theorem sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | m + 5, _ => by
    have ih : (m + 4) ^ 2 ≤ 2 ^ (m + 4) := sq_le_two_pow (m + 4) (by omega)
    have hstep : (m + 5) ^ 2 ≤ 2 * (m + 4) ^ 2 := by nlinarith
    calc
      (m + 5) ^ 2 ≤ 2 * (m + 4) ^ 2 := hstep
      _ ≤ 2 * 2 ^ (m + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 5) := by rw [← pow_succ']

/-- Elementary exponential dominance: for any `a d : ℕ`, `a * k ^ d ≤ 2 ^ k` for all
sufficiently large `k`. -/
theorem exists_mul_pow_le_two_pow (a d : ℕ) : ∃ k₀, ∀ k ≥ k₀, a * k ^ d ≤ 2 ^ k := by
  let r := d + 1
  refine ⟨max (4 * r) (r * (a * (2 * r) ^ d)), fun k hk => ?_⟩
  let j := k / r
  have hr : 0 < r := Nat.succ_pos d
  have hj4 : 4 ≤ j := (Nat.le_div_iff_mul_le hr).mpr (by have := le_of_max_le_left hk; omega)
  have hja : a * (2 * r) ^ d ≤ j :=
    (Nat.le_div_iff_mul_le hr).mpr (by
      have := le_of_max_le_right hk
      simpa [mul_comm] using this)
  have hkj : k ≤ 2 * r * j := by
    have hdiv : k < r * (j + 1) := Nat.lt_mul_div_succ k hr
    have hj1 : 1 ≤ j := by omega
    nlinarith only [hdiv, hj1]
  have hrj : r * j ≤ k := Nat.mul_div_le k r
  have h2j : j ^ 2 ≤ 2 ^ j := sq_le_two_pow j hj4
  have hpow1 : j * j ^ d ≤ j ^ (2 * r) := by
    have h1 : j * j ^ d = j ^ (d + 1) := by rw [pow_succ']
    rw [h1]
    exact Nat.pow_le_pow_right (by omega) (by omega : d + 1 ≤ 2 * r)
  calc
    a * k ^ d ≤ a * (2 * r * j) ^ d := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hkj d)
    _ = (a * (2 * r) ^ d) * j ^ d := by rw [mul_pow]; ring
    _ ≤ j * j ^ d := Nat.mul_le_mul_right _ hja
    _ ≤ j ^ (2 * r) := hpow1
    _ = (j ^ 2) ^ r := by rw [← pow_mul]
    _ ≤ (2 ^ j) ^ r := Nat.pow_le_pow_left h2j r
    _ = 2 ^ (r * j) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hrj

theorem exists_mul_log_succ_le (c : ℕ) : ∃ k₀, ∀ k ≥ k₀, c * (Nat.log 2 k + 1) ≤ k := by
  refine ⟨2 ^ max 4 (2 * c), fun k hk => ?_⟩
  let m := Nat.log 2 k
  have hm_ge : max 4 (2 * c) ≤ m :=
    (Nat.le_log_iff_pow_le (by decide) (lt_of_lt_of_le (Nat.two_pow_pos _) hk).ne').mpr hk
  have hm4 : 4 ≤ m := le_of_max_le_left hm_ge
  have hmc : 2 * c ≤ m := le_of_max_le_right hm_ge
  have h2m : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by
    have := Nat.two_pow_pos (max 4 (2 * c)); omega)
  calc
    c * (m + 1) ≤ c * (2 * m) := Nat.mul_le_mul_left c (by omega)
    _ = (2 * c) * m := by ring
    _ ≤ m * m := Nat.mul_le_mul_right m hmc
    _ = m ^ 2 := (sq m).symm
    _ ≤ 2 ^ m := sq_le_two_pow m hm4
    _ ≤ k := h2m

theorem nat_log_le_logb {m : ℕ} (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hpow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m := by positivity
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos (by simpa using hpow)
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hle

theorem logb_le_nat_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 (m : ℝ) ≤ (Nat.log 2 m : ℝ) + 1 := by
  have hlt : (m : ℝ) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self (by decide) m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hm_pos (by simpa using hlt.le)
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hle

/-! ## Section 3: Explicit Lemma 3 Parameters and Asymptotic Theorem 2 Lower Bound -/

/-- For fixed `p ≥ 2`, any `δ > 0`, and any `s : ℕ → ℕ` with `n ≤ s n` and
`s n * logb 2 (s n) = o(2^n)`, eventually the explicit Lemma 3 parameters with `Q = 16 * p ^ 2`
satisfy all finite `Budget` and `witnessCost` constraints, fit in `n` address bits, and achieve
net witness entropy at least `(1 - δ) * s n * logb 2 (s n)`. -/
theorem exists_lemma3_params (p : ℕ) (hp : 2 ≤ p) (δ : ℝ) (hδ : 0 < δ)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) / (2 : ℝ) ^ n) atTop (nhds 0)) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ (g L r h X Y d w u t : ℕ),
        Budget g L r h X Y d (16 * p ^ 2) ∧
        X = 2 ^ w ∧ Y = 2 ^ u ∧ L ≤ 2 ^ t ∧
        2 * p * (2 * p + 2) < 16 * p ^ 2 ∧
        w + u ≤ n ∧
        witnessCost g L r h X Y w u t ≤ s n ∧
        (1 - δ) * ((s n : ℝ) * Real.logb 2 (s n)) ≤
          ((h * r * (g * L) : ℕ) : ℝ) - ((g * L + h * r * d : ℕ) : ℝ) := by
  let Q := 16 * p ^ 2
  let q := 4 * Q ^ 2
  have hQ_pos : 1 ≤ Q := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hQ_gt : 2 * p * (2 * p + 2) < Q := by
    dsimp only [Q]
    nlinarith
  have hq_pos : 1 ≤ q := by
    have : 1 ≤ Q ^ 2 := one_le_pow₀ hQ_pos
    omega
  -- Choose `δ₁` small enough that `(1 - δ₁)^4 - δ₁ ≥ 1 - δ`.
  let δ₁ : ℝ := min (1 / 4) (δ / 8)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_le_quarter : δ₁ ≤ 1 / 4 := min_le_left _ _
  have hδ₁_le_eigth : δ₁ ≤ δ / 8 := min_le_right _ _
  -- Integer threshold `M ≥ 1 / δ₁`.
  let M : ℕ := Nat.ceil (1 / δ₁) + 2
  have hM_pos : 0 < M := by omega
  -- Thresholds for `k = Nat.log 2 (s n)`.
  obtain ⟨k₁, hk₁⟩ := exists_mul_pow_le_two_pow (16384 * q ^ 6) 10
  obtain ⟨k₂, hk₂⟩ := exists_mul_pow_le_two_pow (8 * q ^ 2) 3
  obtain ⟨k₃, hk₃⟩ := exists_mul_pow_le_two_pow (q ^ 3) 6
  obtain ⟨k₄, hk₄⟩ := exists_mul_log_succ_le (20 * M)
  -- Threshold for `E = o(2^n)`.
  have h_small : ∀ᶠ n in atTop,
      (s n : ℝ) * Real.logb 2 (s n) / (2 : ℝ) ^ n < 1 / (256 * (q : ℝ) ^ 5) := by
    have hpos : (0 : ℝ) < 1 / (256 * (q : ℝ) ^ 5) := by positivity
    exact (ho.eventually (gt_mem_nhds hpos))
  rw [Filter.eventually_atTop] at h_small
  obtain ⟨n₁, hn₁⟩ := h_small
  let k₀ : ℕ := max (max (max 512 (4 * M)) (max (max k₁ k₂) (max k₃ k₄)))
    (8 * M * (Nat.log 2 q + 1) + 1)
  refine ⟨max n₁ (2 ^ k₀), fun n hn => ?_⟩
  have hn_n₁ : n₁ ≤ n := le_of_max_le_left hn
  have hn_2k : 2 ^ k₀ ≤ n := le_of_max_le_right hn
  have hsn_2k : 2 ^ k₀ ≤ s n := hn_2k.trans (hns n)
  let k := Nat.log 2 (s n)
  have hk_ge : k₀ ≤ k :=
    (Nat.le_log_iff_pow_le (by decide) (lt_of_lt_of_le (Nat.two_pow_pos _) hsn_2k).ne').mpr hsn_2k
  have hk_512 : 512 ≤ k := by omega
  have hk_4M : 4 * M ≤ k := by omega
  have hk_k₁ : k₁ ≤ k := by omega
  have hk_k₂ : k₂ ≤ k := by omega
  have hk_k₃ : k₃ ≤ k := by omega
  have hk_k₄ : k₄ ≤ k := by omega
  have hk_qlog : 8 * M * (Nat.log 2 q + 1) + 1 ≤ k := by omega
  have hsn_pos : 1 ≤ s n := le_trans (Nat.two_pow_pos k₀) hsn_2k
  have h2k_le_sn : 2 ^ k ≤ s n := Nat.pow_log_le_self 2 (by omega)
  -- Define the Lemma 3 parameters explicitly.
  let g := k ^ 2 * q
  let L := k ^ 3 * q ^ 2
  let d := k * L * q
  let t := Nat.log 2 L + 1
  let hdrop := 10 * (Nat.log 2 k + 1) + 4 * (Nat.log 2 q + 1)
  let h := k - hdrop
  let r := (s n - s n / k) / (g * L)
  let w := Nat.log 2 (2 * q ^ 2 * (g * r + 1)) + 1
  let u := Nat.log 2 (16 * L * h * q) + 1
  let X := 2 ^ w
  let Y := 2 ^ u
  -- Basic estimates on `hdrop` and `h`.
  have hdrop_le : M * hdrop ≤ k := by
    have h1 : 20 * M * (Nat.log 2 k + 1) ≤ k := hk₄ k hk_k₄
    have h2 : 8 * M * (Nat.log 2 q + 1) ≤ k := by omega
    have h3 : M * hdrop = 10 * M * (Nat.log 2 k + 1) + 4 * M * (Nat.log 2 q + 1) := by
      dsimp only [hdrop]; ring
    linarith only [h1, h2, h3]
  have hdrop_le_half : 2 * hdrop ≤ k := by
    have : 2 ≤ M := by omega
    nlinarith
  have hh_ge_half : k ≤ 2 * h := by omega
  have hh_pos : 0 < h := by omega
  have hh_le_k : h ≤ k := Nat.sub_le k hdrop
  have hL_pos : 0 < L := by positivity
  have hd_pos : 0 < d := by positivity
  have hg_pos : 0 < g := by positivity
  have hgL_pos : 0 < g * L := Nat.mul_pos hg_pos hL_pos
  have hgL_eq_kd : g * L = k * d := by dsimp only [g, L, d]; ring
  -- Bounds on `X` and `Y`.
  have hX_lb : 2 * q ^ 2 * (g * r + 1) ≤ X :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  have hX_ub : X ≤ 4 * q ^ 2 * (g * r + 1) := by
    have hne : 2 * q ^ 2 * (g * r + 1) ≠ 0 := by positivity
    have hle := Nat.pow_log_le_self 2 hne
    calc
      X = 2 * 2 ^ Nat.log 2 (2 * q ^ 2 * (g * r + 1)) := by dsimp only [X, w]; rw [pow_succ']
      _ ≤ 2 * (2 * q ^ 2 * (g * r + 1)) := Nat.mul_le_mul_left 2 hle
      _ = 4 * q ^ 2 * (g * r + 1) := by ring
  have hY_lb : 16 * L * h * q ≤ Y :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  have hY_ub : Y ≤ 32 * L * h * q := by
    have hne : 16 * L * h * q ≠ 0 := by positivity
    have hle := Nat.pow_log_le_self 2 hne
    calc
      Y = 2 * 2 ^ Nat.log 2 (16 * L * h * q) := by dsimp only [Y, u]; rw [pow_succ']
      _ ≤ 2 * (16 * L * h * q) := Nat.mul_le_mul_left 2 hle
      _ = 32 * L * h * q := by ring
  have hY_ub_k : Y ≤ 32 * k ^ 4 * q ^ 3 := by
    calc
      Y ≤ 32 * L * h * q := hY_ub
      _ ≤ 32 * (k ^ 3 * q ^ 2) * k * q := by
        dsimp only [L]
        exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hh_le_k)
      _ = 32 * k ^ 4 * q ^ 3 := by ring
  -- Verify `Budget`.
  have hBudget : Budget g L r h X Y d Q :=
    { positive := hQ_pos
      columns := hL_pos
      marks := Nat.mul_pos hh_pos hd_pos
      bits := by
        have h1 : g * L ≤ 2 * h * d := by
          rw [hgL_eq_kd]
          exact Nat.mul_le_mul_right d hh_ge_half
        have h2 : Y ≤ h * d := by
          calc
            Y ≤ 32 * L * h * q := hY_ub
            _ ≤ k * L * h * q := by
              have h32 : 32 ≤ k := by omega
              calc
                32 * L * h * q = 32 * (L * h * q) := by ring
                _ ≤ k * (L * h * q) := Nat.mul_le_mul_right _ h32
                _ = k * L * h * q := by ring
            _ = h * d := by dsimp only [d]; ring
        calc
          g * L + Y ≤ 2 * h * d + h * d := Nat.add_le_add h1 h2
          _ = 3 * (h * d) := by ring
          _ ≤ 6 * (h * d) := Nat.mul_le_mul_right _ (by decide)
          _ = 6 * h * d := by ring
      seeds := hY_lb
      windows := hX_lb }
  -- Verify `L ≤ 2 ^ t`.
  have hl : L ≤ 2 ^ t := (Nat.lt_pow_succ_log_self (by decide) L).le
  -- Bound `g * r * L ≤ s n - s n / k`.
  have hgrL_le : g * r * L ≤ s n - s n / k := by
    calc
      g * r * L = r * (g * L) := by ring
      _ ≤ s n - s n / k := Nat.div_mul_le_self _ _
  have hgrL_le_sn : g * r * L ≤ s n := hgrL_le.trans (Nat.sub_le _ _)
  have hgr_k3q2 : q ^ 2 * (g * r) * k ^ 3 ≤ s n := by
    calc
      q ^ 2 * (g * r) * k ^ 3 = g * r * L := by dsimp only [L]; ring
      _ ≤ s n := hgrL_le_sn
  -- Verify `w + u ≤ n`.
  have hwu : w + u ≤ n := by
    have hE_lt := hn₁ n hn_n₁
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hE_le : 256 * (q : ℝ) ^ 5 * ((s n : ℝ) * Real.logb 2 (s n)) ≤ (2 : ℝ) ^ n := by
      have h1 : (s n : ℝ) * Real.logb 2 (s n) < (1 / (256 * (q : ℝ) ^ 5)) * (2 : ℝ) ^ n :=
        (div_lt_iff₀ h2n_pos).mp hE_lt
      have hq5_pos : (0 : ℝ) < 256 * (q : ℝ) ^ 5 := by positivity
      have h2 := mul_lt_mul_of_pos_left h1 hq5_pos
      have hcancel : 256 * (q : ℝ) ^ 5 * (1 / (256 * (q : ℝ) ^ 5) * (2 : ℝ) ^ n) = (2 : ℝ) ^ n := by
        field_simp
      linarith
    have hk4_le_sn : k ^ 4 ≤ s n := by
      have h1 : 16384 * q ^ 6 * k ^ 10 ≤ 2 ^ k := hk₁ k hk_k₁
      have h2 : k ^ 4 ≤ 16384 * q ^ 6 * k ^ 10 := by
        have hk410 : k ^ 4 ≤ k ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
        have h16 : 1 ≤ 16384 * q ^ 6 := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc
          k ^ 4 = 1 * k ^ 4 := (one_mul _).symm
          _ ≤ (16384 * q ^ 6) * k ^ 10 := Nat.mul_le_mul h16 hk410
      exact h2.trans (h1.trans h2k_le_sn)
    have hXY_nat : X * Y * k ^ 3 ≤ (4 * s n + 4 * q ^ 2 * k ^ 3) * (32 * k ^ 4 * q ^ 3) := by
      have hXk3 : X * k ^ 3 ≤ 4 * s n + 4 * q ^ 2 * k ^ 3 := by
        calc
          X * k ^ 3 ≤ 4 * q ^ 2 * (g * r + 1) * k ^ 3 := Nat.mul_le_mul_right _ hX_ub
          _ = 4 * (q ^ 2 * (g * r) * k ^ 3) + 4 * q ^ 2 * k ^ 3 := by ring
          _ ≤ 4 * s n + 4 * q ^ 2 * k ^ 3 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hgr_k3q2) _
      calc
        X * Y * k ^ 3 = (X * k ^ 3) * Y := by ring
        _ ≤ (4 * s n + 4 * q ^ 2 * k ^ 3) * (32 * k ^ 4 * q ^ 3) :=
          Nat.mul_le_mul hXk3 hY_ub_k
    have hXY_le_real : ((X * Y : ℕ) : ℝ) ≤ 256 * (q : ℝ) ^ 5 * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
      have hXY_r : ((X * Y : ℕ) : ℝ) * (k : ℝ) ^ 3 ≤
          (4 * (s n : ℝ) + 4 * (q : ℝ) ^ 2 * (k : ℝ) ^ 3) * (32 * (k : ℝ) ^ 4 * (q : ℝ) ^ 3) := by
        exact_mod_cast hXY_nat
      have hXY_div : ((X * Y : ℕ) : ℝ) ≤
          128 * (q : ℝ) ^ 3 * (k : ℝ) * (s n : ℝ) + 128 * (q : ℝ) ^ 5 * (k : ℝ) ^ 4 := by
        rw [← mul_le_mul_iff_left₀ hk3_pos]
        calc
          ((X * Y : ℕ) : ℝ) * (k : ℝ) ^ 3
            ≤ (4 * (s n : ℝ) + 4 * (q : ℝ) ^ 2 * (k : ℝ) ^ 3) *
                (32 * (k : ℝ) ^ 4 * (q : ℝ) ^ 3) := hXY_r
          _ = (128 * (q : ℝ) ^ 3 * (k : ℝ) * (s n : ℝ) +
                128 * (q : ℝ) ^ 5 * (k : ℝ) ^ 4) * (k : ℝ) ^ 3 := by ring
      have hk_le_log : (k : ℝ) ≤ Real.logb 2 (s n) := nat_log_le_logb hsn_pos
      have hk4_r : (k : ℝ) ^ 4 ≤ (s n : ℝ) := by exact_mod_cast hk4_le_sn
      have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (s n) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      have hq3_le_q5 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 5 := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
        exact pow_le_pow_right₀ this (by decide)
      calc
        ((X * Y : ℕ) : ℝ)
          ≤ 128 * (q : ℝ) ^ 3 * (k : ℝ) * (s n : ℝ) + 128 * (q : ℝ) ^ 5 * (k : ℝ) ^ 4 := hXY_div
        _ ≤ 128 * (q : ℝ) ^ 5 * Real.logb 2 (s n) * (s n : ℝ) +
            128 * (q : ℝ) ^ 5 * (s n : ℝ) * Real.logb 2 (s n) := by
          have hterm1 : 128 * (q : ℝ) ^ 3 * (k : ℝ) * (s n : ℝ) ≤
              128 * (q : ℝ) ^ 5 * Real.logb 2 (s n) * (s n : ℝ) := by
            have h1 : (q : ℝ) ^ 3 * (k : ℝ) ≤ (q : ℝ) ^ 5 * Real.logb 2 (s n) :=
              mul_le_mul hq3_le_q5 hk_le_log (Nat.cast_nonneg k) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (s n))
            linarith only [h2]
          have hterm2 : 128 * (q : ℝ) ^ 5 * (k : ℝ) ^ 4 ≤
              128 * (q : ℝ) ^ 5 * (s n : ℝ) * Real.logb 2 (s n) := by
            have h1 : (k : ℝ) ^ 4 ≤ (s n : ℝ) * Real.logb 2 (s n) :=
              hk4_r.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_ge_one)
            have h2 := mul_le_mul_of_nonneg_left h1
              (show (0 : ℝ) ≤ 128 * (q : ℝ) ^ 5 by positivity)
            linarith only [h2]
          linarith only [hterm1, hterm2]
        _ = 256 * (q : ℝ) ^ 5 * ((s n : ℝ) * Real.logb 2 (s n)) := by ring
    have h2wu_le_2n : 2 ^ (w + u) ≤ 2 ^ n := by
      have hreal : ((2 ^ (w + u) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        have hpow_eq : 2 ^ (w + u) = X * Y := by dsimp only [X, Y]; rw [pow_add]
        rw [hpow_eq]
        exact hXY_le_real.trans (by simpa using hE_le)
      exact_mod_cast hreal
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2wu_le_2n
  -- Verify `witnessCost g L r h X Y w u t ≤ s n`.
  have hcost : witnessCost g L r h X Y w u t ≤ s n := by
    -- Helper: `2 ^ h * k ^ 10 * q ^ 4 ≤ s n`.
    have h2h_bound : 2 ^ h * k ^ 10 * q ^ 4 ≤ s n := by
      have hk10 : k ^ 10 ≤ 2 ^ (10 * (Nat.log 2 k + 1)) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le 10
      have hq4 : q ^ 4 ≤ 2 ^ (4 * (Nat.log 2 q + 1)) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) q).le 4
      have hdrop_le_k : hdrop ≤ k := by omega
      calc
        2 ^ h * k ^ 10 * q ^ 4
          ≤ 2 ^ h * 2 ^ (10 * (Nat.log 2 k + 1)) * 2 ^ (4 * (Nat.log 2 q + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hk10) hq4
        _ = 2 ^ (h + hdrop) := by rw [← pow_add, ← pow_add]; dsimp only [hdrop]; ring_nf
        _ = 2 ^ k := by rw [Nat.sub_add_cancel hdrop_le_k]
        _ ≤ s n := h2k_le_sn
    -- Bound `w ≤ 2 * k`.
    have hq2k3_le : 8 * q ^ 2 * k ^ 3 ≤ s n := (hk₂ k hk_k₂).trans h2k_le_sn
    have h2q2k3_le : 2 * q ^ 2 * k ^ 3 ≤ s n := by
      have : 2 * q ^ 2 * k ^ 3 ≤ 8 * q ^ 2 * k ^ 3 := by
        calc
          2 * q ^ 2 * k ^ 3 = 2 * (q ^ 2 * k ^ 3) := by ring
          _ ≤ 8 * (q ^ 2 * k ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 8 * q ^ 2 * k ^ 3 := by ring
      exact this.trans hq2k3_le
    have hq2k3_le1 : q ^ 2 * k ^ 3 ≤ s n := by
      have : q ^ 2 * k ^ 3 ≤ 2 * q ^ 2 * k ^ 3 := by
        calc
          q ^ 2 * k ^ 3 = 1 * (q ^ 2 * k ^ 3) := by ring
          _ ≤ 2 * (q ^ 2 * k ^ 3) := Nat.mul_le_mul_right _ (by decide)
          _ = 2 * q ^ 2 * k ^ 3 := by ring
      exact this.trans h2q2k3_le
    have hX_le_sn : 2 * q ^ 2 * (g * r + 1) ≤ s n := by
      have h1 : (2 * q ^ 2 * (g * r + 1)) * k ^ 3 ≤ s n * k ^ 3 := by
        calc
          (2 * q ^ 2 * (g * r + 1)) * k ^ 3
            = 2 * (q ^ 2 * (g * r) * k ^ 3) + 2 * q ^ 2 * k ^ 3 := by ring
          _ ≤ 2 * s n + s n := Nat.add_le_add (Nat.mul_le_mul_left 2 hgr_k3q2) h2q2k3_le
          _ = 3 * s n := by ring
          _ ≤ k ^ 3 * s n := by
            have hk3 : 3 ≤ k ^ 3 := by
              have : k ≤ k ^ 3 := by
                simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) (by decide : 1 ≤ 3)
              omega
            exact Nat.mul_le_mul_right (s n) hk3
          _ = s n * k ^ 3 := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    have hw_le : w ≤ 2 * k := by
      have hlog : Nat.log 2 (2 * q ^ 2 * (g * r + 1)) ≤ k := Nat.log_mono_right hX_le_sn
      omega
    -- Term 1: `8 * k * (w * (1 + (X + g * r) * 3)) ≤ s n`.
    have ht1 : 8 * k * (w * (1 + (X + g * r) * 3)) ≤ s n := by
      have hlin : 1 + (X + g * r) * 3 ≤ 16 * q ^ 2 * (g * r + 1) := by
        have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq_pos
        have hgr_le : g * r ≤ q ^ 2 * (g * r + 1) := by
          calc
            g * r = 1 * (g * r) := (one_mul _).symm
            _ ≤ q ^ 2 * (g * r + 1) := Nat.mul_le_mul hq2 (Nat.le_succ _)
        have h1_le : 1 ≤ q ^ 2 * (g * r + 1) := by
          calc
            1 = 1 * 1 := rfl
            _ ≤ q ^ 2 * (g * r + 1) := Nat.mul_le_mul hq2 (Nat.succ_pos _)
        have hX3 : X * 3 ≤ 12 * q ^ 2 * (g * r + 1) := by
          calc
            X * 3 ≤ 4 * q ^ 2 * (g * r + 1) * 3 := Nat.mul_le_mul_right 3 hX_ub
            _ = 12 * q ^ 2 * (g * r + 1) := by ring
        calc
          1 + (X + g * r) * 3 = 1 + X * 3 + 3 * (g * r) := by ring
          _ ≤ q ^ 2 * (g * r + 1) + 12 * q ^ 2 * (g * r + 1) + 3 * (q ^ 2 * (g * r + 1)) :=
              Nat.add_le_add (Nat.add_le_add h1_le hX3) (Nat.mul_le_mul_left 3 hgr_le)
          _ = 16 * q ^ 2 * (g * r + 1) := by ring
      have hmul : 8 * k * (w * (1 + (X + g * r) * 3)) * k ^ 3 ≤ s n * k ^ 3 := by
        calc
          8 * k * (w * (1 + (X + g * r) * 3)) * k ^ 3
            ≤ 8 * k * (2 * k * (16 * q ^ 2 * (g * r + 1))) * k ^ 3 := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw_le hlin))
          _ = 256 * k ^ 2 * (q ^ 2 * (g * r) * k ^ 3 + q ^ 2 * k ^ 3) := by ring
          _ ≤ 256 * k ^ 2 * (s n + s n) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hgr_k3q2 hq2k3_le1)
          _ = 512 * k ^ 2 * s n := by ring
          _ ≤ k ^ 3 * s n := by
              apply Nat.mul_le_mul_right
              have : 512 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk_512
              simpa [pow_succ'] using this
          _ = s n * k ^ 3 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    -- Term 2: `8 * k * (Y * (2 * u)) ≤ s n`.
    have hu_le_Y : u ≤ Y := by
      have : u < 2 ^ u := Nat.lt_two_pow_self
      exact this.le
    have ht2 : 8 * k * (Y * (2 * u)) ≤ s n := by
      calc
        8 * k * (Y * (2 * u)) ≤ 8 * k * (Y * (2 * Y)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hu_le_Y))
        _ = 16 * k * Y * Y := by ring
        _ ≤ 16 * k * (32 * k ^ 4 * q ^ 3) * (32 * k ^ 4 * q ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hY_ub_k) hY_ub_k
        _ = 16384 * q ^ 6 * k ^ 9 := by ring
        _ ≤ 16384 * q ^ 6 * k ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
        _ ≤ 2 ^ k := hk₁ k hk_k₁
        _ ≤ s n := h2k_le_sn
    -- Term 3: `8 * k * (g * (t + h) * (Y - 1)) ≤ s n`.
    have ht_le_L : t ≤ L := by
      have hlog : Nat.log 2 L < L := Nat.log_lt_self 2 (by omega)
      omega
    have ht3 : 8 * k * (g * (t + h) * (Y - 1)) ≤ s n := by
      have hth : t + h ≤ 2 * k ^ 3 * q ^ 2 := by
        have hk_le_L : h ≤ k ^ 3 * q ^ 2 := by
          have h1 : k ≤ k ^ 3 := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) (by decide : 1 ≤ 3)
          have h2 : 1 ≤ q ^ 2 := one_le_pow₀ hq_pos
          calc
            h ≤ k := hh_le_k
            _ = k * 1 := (mul_one k).symm
            _ ≤ k ^ 3 * q ^ 2 := Nat.mul_le_mul h1 h2
        dsimp only [L] at ht_le_L
        calc
          t + h ≤ k ^ 3 * q ^ 2 + k ^ 3 * q ^ 2 := Nat.add_le_add ht_le_L hk_le_L
          _ = 2 * k ^ 3 * q ^ 2 := by ring
      calc
        8 * k * (g * (t + h) * (Y - 1))
          ≤ 8 * k * ((k ^ 2 * q) * (2 * k ^ 3 * q ^ 2) * (32 * k ^ 4 * q ^ 3)) := by
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hth) ((Nat.sub_le Y 1).trans hY_ub_k)
        _ = 512 * (q ^ 6 * k ^ 10) := by ring
        _ ≤ 16384 * (q ^ 6 * k ^ 10) := Nat.mul_le_mul_right _ (by decide)
        _ = 16384 * q ^ 6 * k ^ 10 := by ring
        _ ≤ 2 ^ k := hk₁ k hk_k₁
        _ ≤ s n := h2k_le_sn
    -- Term 4: `8 * k * (g * ((2 ^ h - 1) * 4)) ≤ s n`.
    have ht4 : 8 * k * (g * ((2 ^ h - 1) * 4)) ≤ s n := by
      calc
        8 * k * (g * ((2 ^ h - 1) * 4))
          ≤ 8 * k * ((k ^ 2 * q) * (2 ^ h * 4)) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_right 4 (Nat.sub_le _ _)
        _ = 2 ^ h * (32 * k ^ 3 * q) := by ring
        _ ≤ 2 ^ h * (k ^ 10 * q ^ 4) := by
            apply Nat.mul_le_mul_left
            have h1 : 32 * k ^ 3 ≤ k ^ 10 := by
              have hk7 : 32 ≤ k ^ 7 := by
                have : k ≤ k ^ 7 := by
                  simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) (by decide : 1 ≤ 7)
                omega
              calc
                32 * k ^ 3 ≤ k ^ 7 * k ^ 3 := Nat.mul_le_mul_right _ hk7
                _ = k ^ 10 := by rw [← pow_add]
            have h2 : q ≤ q ^ 4 := by
              simpa using Nat.pow_le_pow_right hq_pos (by decide : 1 ≤ 4)
            exact Nat.mul_le_mul h1 h2
        _ = 2 ^ h * k ^ 10 * q ^ 4 := by ring
        _ ≤ s n := h2h_bound
    -- Term 5: `8 * k * (g * L * (2 * t)) ≤ s n`.
    have ht5 : 8 * k * (g * L * (2 * t)) ≤ s n := by
      calc
        8 * k * (g * L * (2 * t))
          ≤ 8 * k * ((k ^ 2 * q) * (k ^ 3 * q ^ 2) * (2 * (k ^ 3 * q ^ 2))) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_left
            exact Nat.mul_le_mul_left 2 ht_le_L
        _ = 16 * (q ^ 5 * k ^ 9) := by ring
        _ ≤ 16384 * (q ^ 6 * k ^ 10) := by
            have h1 : q ^ 5 ≤ q ^ 6 := Nat.pow_le_pow_right hq_pos (by decide)
            have h2 : k ^ 9 ≤ k ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
            exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul h1 h2)
        _ = 16384 * q ^ 6 * k ^ 10 := by ring
        _ ≤ 2 ^ k := hk₁ k hk_k₁
        _ ≤ s n := h2k_le_sn
    -- Term 6: `8 * k * (g * (L * 2 ^ h)) ≤ s n`.
    have ht6 : 8 * k * (g * (L * 2 ^ h)) ≤ s n := by
      calc
        8 * k * (g * (L * 2 ^ h)) = 2 ^ h * (8 * k ^ 6 * q ^ 3) := by dsimp only [g, L]; ring
        _ ≤ 2 ^ h * (k ^ 10 * q ^ 4) := by
            apply Nat.mul_le_mul_left
            have h1 : 8 * k ^ 6 ≤ k ^ 10 := by
              have hk4 : 8 ≤ k ^ 4 := by
                have : k ≤ k ^ 4 := by
                  simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) (by decide : 1 ≤ 4)
                omega
              calc
                8 * k ^ 6 ≤ k ^ 4 * k ^ 6 := Nat.mul_le_mul_right _ hk4
                _ = k ^ 10 := by rw [← pow_add]
            have h2 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq_pos (by decide)
            exact Nat.mul_le_mul h1 h2
        _ = 2 ^ h * k ^ 10 * q ^ 4 := by ring
        _ ≤ s n := h2h_bound
    -- Term 7: `8 * k * (5 * (g * r)) ≤ s n`.
    have ht7 : 8 * k * (5 * (g * r)) ≤ s n := by
      have h1 : 40 * k ≤ k ^ 3 * q ^ 2 := by
        have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq_pos
        have hk2_ge : 40 ≤ k ^ 2 := by
          have : k ≤ k ^ 2 := by
            simpa using Nat.pow_le_pow_right (by omega : 1 ≤ k) (by decide : 1 ≤ 2)
          omega
        have hk3_ge : 40 * k ≤ k ^ 3 := by
          calc
            40 * k ≤ k ^ 2 * k := Nat.mul_le_mul_right k hk2_ge
            _ = k ^ 3 := by rw [← pow_succ]
        calc
          40 * k = 40 * k * 1 := (mul_one _).symm
          _ ≤ k ^ 3 * q ^ 2 := Nat.mul_le_mul hk3_ge hq2
      calc
        8 * k * (5 * (g * r)) = (40 * k) * (g * r) := by ring
        _ ≤ (k ^ 3 * q ^ 2) * (g * r) := Nat.mul_le_mul_right _ h1
        _ = g * r * L := by dsimp only [L]; ring
        _ ≤ s n := hgrL_le_sn
    -- Sum all 7 overhead terms.
    let overhead := w * (1 + (X + g * r) * 3) + Y * (2 * u) + g * (t + h) * (Y - 1) +
      g * ((2 ^ h - 1) * 4) + g * L * (2 * t) + g * (L * 2 ^ h) + 5 * (g * r)
    have hover : overhead ≤ s n / k := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
      have h8 : 8 * (overhead * k) ≤ 8 * s n := by
        have hsum : 8 * (overhead * k) =
            8 * k * (w * (1 + (X + g * r) * 3)) + 8 * k * (Y * (2 * u)) +
            8 * k * (g * (t + h) * (Y - 1)) + 8 * k * (g * ((2 ^ h - 1) * 4)) +
            8 * k * (g * L * (2 * t)) + 8 * k * (g * (L * 2 ^ h)) +
            8 * k * (5 * (g * r)) := by dsimp only [overhead]; ring
        omega
      omega
    have hmain : g * r * (L - 1) ≤ s n - s n / k :=
      (Nat.mul_le_mul_left (g * r) (Nat.sub_le L 1)).trans hgrL_le
    have hwc : witnessCost g L r h X Y w u t = overhead + g * r * (L - 1) := by
      dsimp only [witnessCost, overhead]; ring
    rw [hwc]
    have hdiv_le : s n / k ≤ s n := Nat.div_le_self _ _
    omega
  -- Verify the net witness entropy lower bound.
  have hpop : (1 - δ) * ((s n : ℝ) * Real.logb 2 (s n)) ≤
      ((h * r * (g * L) : ℕ) : ℝ) - ((g * L + h * r * d : ℕ) : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hM_real : (1 : ℝ) / δ₁ ≤ (M : ℝ) := by
      have : 1 / δ₁ ≤ (Nat.ceil (1 / δ₁) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / δ₁) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / δ₁) ≤ M)
      linarith
    have h1_div_M : (1 : ℝ) / (M : ℝ) ≤ δ₁ := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_le_iff₀ hδ₁_pos).mp hM_real
      linarith
    -- `g * L ≤ s n / k`
    have hgL_le_div : g * L ≤ s n / k := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
      calc
        g * L * k = q ^ 3 * k ^ 6 := by dsimp only [g, L]; ring
        _ ≤ 2 ^ k := hk₃ k hk_k₃
        _ ≤ s n := h2k_le_sn
    -- `r * (g * L) ≥ (1 - 2 / k) * s n`
    have hrgL_lb : (1 - 2 / (k : ℝ)) * (s n : ℝ) ≤ ((r * (g * L) : ℕ) : ℝ) := by
      have hnat : s n - s n / k ≤ r * (g * L) + g * L :=
        (Nat.lt_div_mul_add (a := s n - s n / k) hgL_pos).le
      have hsn_div : (s n / k : ℕ) * k ≤ s n := Nat.div_mul_le_self (s n) k
      have hsn_div_r : ((s n / k : ℕ) : ℝ) ≤ (s n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        exact_mod_cast hsn_div
      have hgL_r : ((g * L : ℕ) : ℝ) ≤ (s n : ℝ) / (k : ℝ) :=
        (Nat.cast_le.mpr hgL_le_div).trans hsn_div_r
      have hnat_r : (s n : ℝ) - ((s n / k : ℕ) : ℝ) ≤
          ((r * (g * L) : ℕ) : ℝ) + ((g * L : ℕ) : ℝ) := by
        have hsub_le : s n / k ≤ s n := Nat.div_le_self _ _
        have := Nat.cast_le (α := ℝ).mpr hnat
        rw [Nat.cast_sub hsub_le, Nat.cast_add] at this
        exact this
      have hring : (1 - 2 / (k : ℝ)) * (s n : ℝ) = (s n : ℝ) - 2 * ((s n : ℝ) / (k : ℝ)) := by
        ring
      linarith only [hring, hsn_div_r, hgL_r, hnat_r]
    -- `(1 - δ₁) * k ≤ h`
    have hh_lb : (1 - δ₁) * (k : ℝ) ≤ (h : ℝ) := by
      have hdrop_r : (hdrop : ℝ) ≤ (k : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
        have : ((M * hdrop : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdrop_le
        simpa [mul_comm] using this
      have hh_eq : (h : ℝ) = (k : ℝ) - (hdrop : ℝ) := Nat.cast_sub (by omega)
      rw [hh_eq]
      have h1 : (k : ℝ) / (M : ℝ) ≤ δ₁ * (k : ℝ) := by
        rw [div_eq_mul_one_div]
        have h2 := mul_le_mul_of_nonneg_left h1_div_M (Nat.cast_nonneg (α := ℝ) k)
        linarith only [h2]
      linarith only [hdrop_r, h1]
    -- `(1 - δ₁) * logb 2 (s n) ≤ k`
    have hk_lb : (1 - δ₁) * Real.logb 2 (s n) ≤ (k : ℝ) := by
      have hlog_ub : Real.logb 2 (s n) ≤ (k : ℝ) + 1 := logb_le_nat_log_add_one hsn_pos
      have h1_le : (1 : ℝ) ≤ δ₁ * (k : ℝ) := by
        have hM_le_k : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : M ≤ k)
        have h1 : (1 : ℝ) ≤ δ₁ * (M : ℝ) :=
          (div_le_iff₀ hδ₁_pos).mp hM_real |>.trans_eq (mul_comm _ _)
        have h2 := mul_le_mul_of_nonneg_left hM_le_k hδ₁_pos.le
        linarith only [h1, h2]
      have hlog_ge_k : (k : ℝ) ≤ Real.logb 2 (s n) := nat_log_le_logb hsn_pos
      have h3 : δ₁ * (k : ℝ) ≤ δ₁ * Real.logb 2 (s n) :=
        mul_le_mul_of_nonneg_left hlog_ge_k hδ₁_pos.le
      linarith only [hlog_ub, h1_le, h3]
    -- `1 - 2 / k ≥ 1 - δ₁` and `1 - 1 / k ≥ 1 - δ₁`
    have h2_div_k : 2 / (k : ℝ) ≤ δ₁ := by
      have h4M : 4 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_4M
      have h1 : 2 / (k : ℝ) ≤ 1 / (M : ℝ) := by
        rw [div_le_div_iff₀ hk_pos (Nat.cast_pos.mpr hM_pos)]
        linarith
      exact h1.trans h1_div_M
    have h1_div_k : 1 / (k : ℝ) ≤ δ₁ := by
      have h12 : 1 / (k : ℝ) ≤ 2 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hk_pos.le
      linarith only [h12, h2_div_k]
    -- `g * L ≤ δ₁ * (s n * logb 2 (s n))`
    have hgL_small : ((g * L : ℕ) : ℝ) ≤ δ₁ * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hsn_div : (s n / k : ℕ) * k ≤ s n := Nat.div_mul_le_self (s n) k
      have hgL_r : ((g * L : ℕ) : ℝ) ≤ (s n : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        exact_mod_cast (Nat.mul_le_mul_right k hgL_le_div).trans hsn_div
      have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (s n) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        exact this.trans (nat_log_le_logb hsn_pos)
      calc
        ((g * L : ℕ) : ℝ) ≤ (s n : ℝ) * (1 / (k : ℝ)) := by rw [← div_eq_mul_one_div]; exact hgL_r
        _ ≤ (s n : ℝ) * δ₁ := mul_le_mul_of_nonneg_left h1_div_k (Nat.cast_nonneg _)
        _ = δ₁ * (s n : ℝ) := by ring
        _ ≤ δ₁ * ((s n : ℝ) * Real.logb 2 (s n)) := by
          apply mul_le_mul_of_nonneg_left _ hδ₁_pos.le
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_ge_one
    -- Combine: `h * r * (g * L) - h * r * d = (1 - 1 / k) * h * (r * g * L)`.
    have hdiff_eq : ((h * r * (g * L) : ℕ) : ℝ) - ((h * r * d : ℕ) : ℝ) =
        (1 - 1 / (k : ℝ)) * ((h : ℝ) * ((r * (g * L) : ℕ) : ℝ)) := by
      have hkd : ((h * r * (g * L) : ℕ) : ℝ) = (k : ℝ) * ((h * r * d : ℕ) : ℝ) := by
        have : h * r * (g * L) = k * (h * r * d) := by rw [hgL_eq_kd]; ring
        exact_mod_cast this
      have hfac : ((h * r * (g * L) : ℕ) : ℝ) = (h : ℝ) * ((r * (g * L) : ℕ) : ℝ) := by
        push_cast; ring
      rw [← hfac]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      rw [hkd]
      field_simp
    have hE_nonneg : 0 ≤ (s n : ℝ) * Real.logb 2 (s n) := by
      have hlog_nn : 0 ≤ Real.logb 2 (s n) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hsn_pos)
      exact mul_nonneg (Nat.cast_nonneg _) hlog_nn
    have hprod_lb : (1 - δ₁) ^ 4 * ((s n : ℝ) * Real.logb 2 (s n)) ≤
        (1 - 1 / (k : ℝ)) * ((h : ℝ) * ((r * (g * L) : ℕ) : ℝ)) := by
      have h1 : 0 ≤ 1 - δ₁ := by linarith
      have h2 : (1 - δ₁) * ((1 - δ₁) * Real.logb 2 (s n)) ≤ (h : ℝ) := by
        calc
          (1 - δ₁) * ((1 - δ₁) * Real.logb 2 (s n)) ≤ (1 - δ₁) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hk_lb h1
          _ ≤ (h : ℝ) := hh_lb
      have h3 : (1 - δ₁) * (s n : ℝ) ≤ ((r * (g * L) : ℕ) : ℝ) := by
        calc
          (1 - δ₁) * (s n : ℝ) ≤ (1 - 2 / (k : ℝ)) * (s n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          _ ≤ ((r * (g * L) : ℕ) : ℝ) := hrgL_lb
      have h4 : (1 - δ₁) ^ 3 * ((s n : ℝ) * Real.logb 2 (s n)) ≤
          (h : ℝ) * ((r * (g * L) : ℕ) : ℝ) := by
        have hmul := mul_le_mul h2 h3 (mul_nonneg h1 (Nat.cast_nonneg _)) (Nat.cast_nonneg h)
        linarith
      have h5 : (1 - δ₁) * ((1 - δ₁) ^ 3 * ((s n : ℝ) * Real.logb 2 (s n))) ≤
          (1 - 1 / (k : ℝ)) * ((h : ℝ) * ((r * (g * L) : ℕ) : ℝ)) :=
        mul_le_mul (by linarith) h4 (mul_nonneg (pow_nonneg h1 3) hE_nonneg) (by linarith)
      linarith
    -- Note `(1 - δ₁)^4 - δ₁ ≥ 1 - 5 * δ₁ ≥ 1 - δ`.
    have hpoly : 1 - δ ≤ (1 - δ₁) ^ 4 - δ₁ := by
      have h1 : 1 - 4 * δ₁ ≤ (1 - δ₁) ^ 4 := by
        have hsq : 1 - 2 * δ₁ ≤ (1 - δ₁) ^ 2 := by nlinarith only [sq_nonneg δ₁]
        have hsq_nn : 0 ≤ 1 - 2 * δ₁ := by linarith only [hδ₁_le_quarter]
        have h4 : (1 - 2 * δ₁) ^ 2 ≤ ((1 - δ₁) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hsq_nn hsq 2
        have h4' : 1 - 4 * δ₁ ≤ (1 - 2 * δ₁) ^ 2 := by nlinarith only [sq_nonneg (2 * δ₁)]
        have hpow4 : ((1 - δ₁) ^ 2) ^ 2 = (1 - δ₁) ^ 4 := by ring
        linarith only [h4, h4', hpow4]
      linarith only [h1, hδ₁_le_eigth, hδ₁_pos]
    have hsplit : ((g * L + h * r * d : ℕ) : ℝ) =
        ((g * L : ℕ) : ℝ) + ((h * r * d : ℕ) : ℝ) := Nat.cast_add _ _
    rw [hsplit]
    have hrearr : ((h * r * (g * L) : ℕ) : ℝ) - (((g * L : ℕ) : ℝ) + ((h * r * d : ℕ) : ℝ)) =
        (((h * r * (g * L) : ℕ) : ℝ) - ((h * r * d : ℕ) : ℝ)) - ((g * L : ℕ) : ℝ) := by ring
    rw [hrearr, hdiff_eq]
    have h6 : ((1 - δ₁) ^ 4 - δ₁) * ((s n : ℝ) * Real.logb 2 (s n)) ≤
        (1 - 1 / (k : ℝ)) * ((h : ℝ) * ((r * (g * L) : ℕ) : ℝ)) - ((g * L : ℕ) : ℝ) := by
      linarith only [hprod_lb, hgL_small]
    exact (mul_le_mul_of_nonneg_right hpoly hE_nonneg).trans h6
  exact ⟨g, L, r, h, X, Y, d, w, u, t, hBudget, rfl, rfl, hl, hQ_gt, hwu, hcost, hpop⟩

/-- Asymptotic Theorem 2 lower bound (`Paper.typ` Theorem 2):
for fixed `p ≥ 2`, fixed `lam ≥ 1`, any `ε > 0`, and any `s : ℕ → ℕ` with `n ≤ s n` and
`s n * log₂ (s n) = o(2^n)`, eventually every balanced `p`-box cover of `A_{s n}` inside
`A_{⌊lam * s n⌋}` requires `log₂ |G| ≥ (max(0, (p - lam) / (p - 1)) - ε) * s n * log₂ (s n)`. -/
theorem theorem2_box_lower (p : ℕ) (hp : 2 ≤ p) (lam : ℝ) (hlam : 1 ≤ lam)
    (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) / (2 : ℝ) ^ n) atTop (nhds 0)) :
    ∃ n₀, ∀ n ≥ n₀,
      ∀ (V G : Type) [Fintype V] [Fintype G], Fintype.card V = p →
      ∀ (boxes : G → Box (Fin (2 ^ n)) V),
        (∀ b v, 2 ^ n ≤ 2 * p * ((boxes b).part v).card) →
        (∀ b f, (boxes b).mem f → Cost (bitBank n) ⌊lam * (s n : ℝ)⌋₊ {f}) →
        (∀ f, Cost (bitBank n) (s n) {f} → ∃ b, (boxes b).mem f) →
        (max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) - ε) *
            ((s n : ℝ) * Real.logb 2 (s n)) ≤
          Real.logb 2 (Fintype.card G : ℝ) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  let δ : ℝ := ε * ((p : ℝ) - 1) / (4 * ((p : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_lemma3_params p hp δ hδ_pos s hns ho
  -- Constant overhead from `box_lower_charged_balanced` (depends only on `p`).
  let Q := 16 * p ^ 2
  let C_p : ℝ := (p : ℝ) * Real.logb 2 (2 * ((p : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1) +
    (p : ℝ) * Real.logb 2 (p : ℝ)
  -- Constant overhead from `circuit_count_bitBank_le` (depends only on `lam`).
  let C_lam : ℝ := 12 + 4 * lam + (lam + 1) * Real.logb 2 (lam + 2)
  have hClam_nn : 0 ≤ C_lam := by
    have hlog_nn : 0 ≤ Real.logb 2 (lam + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    nlinarith
  -- Choose `n₀` large enough so that `(C_lam + 1) / logb 2 (s n) + 1 / s n ≤ δ`
  -- and `C_p / E ≤ δ * (p + 1)`.
  let K_log : ℕ := Nat.ceil ((2 * C_lam + 4) / δ) + 4
  let K_cp : ℕ := Nat.ceil (max 0 C_p / (δ * ((p : ℝ) + 1))) + 4
  let n₀ : ℕ := max n₁ (max (2 ^ K_log) K_cp)
  refine ⟨n₀, fun n hn V G _ _ hcardV boxes hbal hsound hcov => ?_⟩
  have hn_n₁ : n₁ ≤ n := le_of_max_le_left hn
  have hn_Klog : 2 ^ K_log ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn_Kcp : K_cp ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_2 : 2 ≤ s n := by
    have : 2 ≤ 2 ^ K_log := by
      have : 1 ≤ K_log := by omega
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ K_log := Nat.pow_le_pow_right (by decide) this
    omega
  have hsn_pos : 1 ≤ s n := by omega
  have hlog_ge : (K_log : ℝ) ≤ Real.logb 2 (s n) := by
    have hpow : 2 ^ K_log ≤ s n := hn_Klog.trans hsn_ge_n
    have hlog : K_log ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
    exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
  have hlog_pos : 0 < Real.logb 2 (s n) := by
    have : (4 : ℝ) ≤ (K_log : ℝ) := by exact_mod_cast (by omega : 4 ≤ K_log)
    linarith
  have hE_pos : 0 < (s n : ℝ) * Real.logb 2 (s n) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hlog_pos
  -- First, `1 ≤ Fintype.card G` since `fun _ => false` is in `A_{s n}`.
  have hG_pos : 1 ≤ Fintype.card G := by
    have hfalse : Cost (bitBank n) (s n) {fun _ : Fin (2 ^ n) => false} :=
      Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
    obtain ⟨b₀, _⟩ := hcov _ hfalse
    exact Fintype.card_pos_iff.mpr ⟨b₀⟩
  have hlogG_nn : 0 ≤ Real.logb 2 (Fintype.card G : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hG_pos)
  -- The `0` branch of `max` is immediate.
  have hbranch0 : (0 - ε) * ((s n : ℝ) * Real.logb 2 (s n)) ≤
      Real.logb 2 (Fintype.card G : ℝ) := by
    have : (0 - ε) * ((s n : ℝ) * Real.logb 2 (s n)) ≤ 0 := by nlinarith
    linarith
  -- Now prove the `((p - lam) / (p - 1))` branch via `box_lower_charged_balanced`.
  have hbranch1 : (((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) *
      ((s n : ℝ) * Real.logb 2 (s n)) ≤ Real.logb 2 (Fintype.card G : ℝ) := by
    obtain ⟨g, L, r, h, X, Y, d, w, u, t, hBudget, hXeq, hYeq, hl, hQ', hwu, hcost, hpop⟩ :=
      hn₁ n hn_n₁
    subst hXeq
    subst hYeq
    let a := ⌊lam * (s n : ℝ)⌋₊
    let P := Fin (2 ^ (n - (w + u)))
    have hPne : Nonempty P := ⟨⟨0, Nat.two_pow_pos _⟩⟩
    let e : Address (2 ^ w) (2 ^ u) P ≃ Fin (2 ^ n) := addressBitEquiv n w u hwu
    let allowed : Finset (Address (2 ^ w) (2 ^ u) P → Bool) :=
      univ.filter (fun f => Cost (bitBank n) a {pullWire e.symm f})
    let boxes' : G → Box (Address (2 ^ w) (2 ^ u) P) V := fun b => pullBox e (boxes b)
    have hbal' : ∀ b v, Fintype.card (Address (2 ^ w) (2 ^ u) P) ≤
        2 * Fintype.card V * ((boxes' b).part v).card := by
      intro b v
      rw [hcardV, Fintype.card_congr e, Fintype.card_fin]
      simpa only [boxes', pullBox, Finset.card_map] using hbal b v
    have hsound' : ∀ b f, (boxes' b).mem f → f ∈ allowed := by
      intro b f hf
      rw [pullBox_mem_iff] at hf
      exact mem_filter.mpr ⟨mem_univ _, hsound b _ hf⟩
    have hcov' : ∀ f, Cost (addressBank (2 ^ w) (2 ^ u) w u P)
        (witnessCost g L r h (2 ^ w) (2 ^ u) w u t) {f} → ∃ b, (boxes' b).mem f := by
      intro f hf
      have hf1 : Cost (pullWire e '' bitBank n) (s n) {f} :=
        hf.mono (addressBank_subset_pullWire_bitBank n w u hwu) hcost Set.Subset.rfl
      have hf2 : Cost (bitBank n) (s n) {pullWire e.symm f} := by
        have hpull := cost_pullWire_singleton e.symm hf1
        have hbank_eq : pullWire e.symm '' (pullWire e '' bitBank n) = bitBank n := by
          ext g0
          constructor
          · rintro ⟨_, ⟨h0, hh0, rfl⟩, rfl⟩
            have : pullWire e.symm (pullWire e h0) = h0 := by funext x; simp [pullWire]
            rwa [this]
          · intro hg0
            refine ⟨pullWire e g0, ⟨g0, hg0, rfl⟩, ?_⟩
            funext x; simp [pullWire]
        rwa [hbank_eq] at hpull
      obtain ⟨b, hb⟩ := hcov _ hf2
      exact ⟨b, (pullBox_mem_iff e (boxes b) f).mpr hb⟩
    have hfin := box_lower_charged_balanced P V G hBudget le_rfl le_rfl hl
      (hcardV.symm ▸ hp) (hcardV.symm ▸ hQ') allowed boxes' hbal' hsound' hcov'
    rw [hcardV] at hfin
    -- Bound `allowed.card` via `circuit_count_bitBank_le`.
    have hallow_pos : 1 ≤ allowed.card := by
      have hmem : (fun _ : Address (2 ^ w) (2 ^ u) P => false) ∈ allowed := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    have hallow_le : allowed.card ≤ 3 * 3 ^ (n + 2) * 9 ^ a * (n + 2 + a) ^ (a + 1) := by
      let ι : {f : Address (2 ^ w) (2 ^ u) P → Bool // f ∈ allowed} →
          {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} :=
        fun x => ⟨pullWire e.symm x.1, (mem_filter.mp x.2).2⟩
      have hι : Function.Injective ι := by
        intro x y hxy
        have hfun : pullWire e.symm x.1 = pullWire e.symm y.1 := congrArg Subtype.val hxy
        apply Subtype.ext
        funext z
        have := congrFun hfun (e z)
        simpa [pullWire] using this
      calc
        allowed.card = Fintype.card {f : Address (2 ^ w) (2 ^ u) P → Bool // f ∈ allowed} :=
          (Fintype.card_coe allowed).symm
        _ ≤ Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} :=
          @Fintype.card_le_of_injective _ _ _ _ ι hι
        _ ≤ 3 * 3 ^ (n + 2) * 9 ^ a * (n + 2 + a) ^ (a + 1) := circuit_count_bitBank_le n a
    -- Take `Real.logb 2` of `hfin`.
    have hfin_r : ((2 : ℝ) ^ (h * r * (g * L) * p)) ≤
        ((2 * (p * (2 * Q ^ 2)) + 1 : ℕ) : ℝ) ^ p *
        ((Fintype.card G : ℝ) ^ (p - 1)) *
        (allowed.card : ℝ) *
        ((p : ℝ) ^ p) *
        ((2 : ℝ) ^ ((g * L + h * r * d) * p)) := by
      exact_mod_cast hfin
    have hlog_fin := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hfin_r
    have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hlhs_log : Real.logb 2 ((2 : ℝ) ^ (h * r * (g * L) * p)) =
        ((h * r * (g * L) * p : ℕ) : ℝ) := by
      rw [Real.logb_pow, hlog2_1, mul_one]
    have hpos1 : (0 : ℝ) < ((2 * (p * (2 * Q ^ 2)) + 1 : ℕ) : ℝ) ^ p := by positivity
    have hpos2 : (0 : ℝ) < (Fintype.card G : ℝ) ^ (p - 1) := by
      have : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hG_pos
      positivity
    have hpos3 : (0 : ℝ) < (allowed.card : ℝ) := Nat.cast_pos.mpr hallow_pos
    have hpos4 : (0 : ℝ) < (p : ℝ) ^ p := by positivity
    have hpos5 : (0 : ℝ) < (2 : ℝ) ^ ((g * L + h * r * d) * p) := by positivity
    have hrhs_log : Real.logb 2
        (((2 * (p * (2 * Q ^ 2)) + 1 : ℕ) : ℝ) ^ p *
          ((Fintype.card G : ℝ) ^ (p - 1)) *
          (allowed.card : ℝ) *
          ((p : ℝ) ^ p) *
          ((2 : ℝ) ^ ((g * L + h * r * d) * p))) =
        C_p + ((p - 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card G : ℝ) +
          Real.logb 2 (allowed.card : ℝ) + (((g * L + h * r * d) * p : ℕ) : ℝ) := by
      rw [Real.logb_mul (by positivity) hpos5.ne',
        Real.logb_mul (by positivity) hpos4.ne',
        Real.logb_mul (by positivity) hpos3.ne',
        Real.logb_mul hpos1.ne' hpos2.ne',
        Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow, hlog2_1, mul_one]
      have hcast : ((2 * (p * (2 * Q ^ 2)) + 1 : ℕ) : ℝ) =
          2 * ((p : ℝ) * (2 * (Q : ℝ) ^ 2)) + 1 := by push_cast; ring
      rw [hcast]
      dsimp only [C_p]
      ring
    rw [hlhs_log, hrhs_log] at hlog_fin
    -- Bound `Real.logb 2 (allowed.card : ℝ) ≤ (lam + δ) * E`.
    have hlog_allow : Real.logb 2 (allowed.card : ℝ) ≤
        (lam + δ) * ((s n : ℝ) * Real.logb 2 (s n)) := by
      have hallow_r : (allowed.card : ℝ) ≤
          3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ a * ((n + 2 + a : ℕ) : ℝ) ^ (a + 1) := by
        exact_mod_cast hallow_le
      have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos3 hallow_r
      have hlog3 : Real.logb 2 3 ≤ 2 := by
        have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h34
        simpa [Real.logb_pow, hlog2_1] using this
      have hlog9 : Real.logb 2 9 ≤ 4 := by
        have h916 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h916
        simpa [Real.logb_pow, hlog2_1] using this
      have ha_le : (a : ℝ) ≤ lam * (s n : ℝ) := Nat.floor_le (by positivity)
      have harg_pos : (0 : ℝ) < ((n + 2 + a : ℕ) : ℝ) := by positivity
      have harg_le : ((n + 2 + a : ℕ) : ℝ) ≤ (lam + 2) * (s n : ℝ) := by
        have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
        have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
        push_cast
        linarith
      have hlog_arg : Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
          Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
        rw [Real.logb_mul (by positivity) (Nat.cast_pos.mpr hsn_pos).ne'] at h1
        exact h1
      have hrhs_expand : Real.logb 2
          (3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ a * ((n + 2 + a : ℕ) : ℝ) ^ (a + 1)) =
          Real.logb 2 3 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 +
            (a : ℝ) * Real.logb 2 9 +
            ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) := by
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by norm_num) (by positivity),
          Real.logb_pow, Real.logb_pow, Real.logb_pow]
      rw [hrhs_expand] at hlog_le
      have h1 : Real.logb 2 (allowed.card : ℝ) ≤
          lam * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
            C_lam * (s n : ℝ) + Real.logb 2 (s n : ℝ) := by
        have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
        have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
        have h1_r : (1 : ℝ) ≤ (s n : ℝ) := by linarith
        have hlog_lam_nn : 0 ≤ Real.logb 2 (lam + 2) :=
          Real.logb_nonneg (by norm_num) (by linarith)
        have ha1_cast : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := Nat.cast_succ a
        have hn2_cast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := Nat.cast_add n 2
        have hprod_bound : ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
            (lam * (s n : ℝ) + 1) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) := by
          have hstep1 : ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
              ((a + 1 : ℕ) : ℝ) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_arg (Nat.cast_nonneg _)
          have hstep2 : ((a + 1 : ℕ) : ℝ) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) ≤
              (lam * (s n : ℝ) + 1) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          exact hstep1.trans hstep2
        have hterm_log3 : ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 ≤ 2 * (s n : ℝ) + 4 := by
          rw [hn2_cast]
          have h1 : ((n : ℝ) + 2) * Real.logb 2 3 ≤ ((n : ℝ) + 2) * 2 :=
            mul_le_mul_of_nonneg_left hlog3 (by positivity)
          linarith only [h1, hn_r]
        have hterm_log9 : (a : ℝ) * Real.logb 2 9 ≤ 4 * lam * (s n : ℝ) := by
          have h1 : (a : ℝ) * Real.logb 2 9 ≤ (a : ℝ) * 4 :=
            mul_le_mul_of_nonneg_left hlog9 (Nat.cast_nonneg a)
          linarith only [h1, ha_le]
        have hterm_const : Real.logb 2 (lam + 2) + 6 ≤
            (Real.logb 2 (lam + 2) + 6) * (s n : ℝ) := by
          have : 0 ≤ Real.logb 2 (lam + 2) + 6 := by linarith only [hlog_lam_nn]
          nlinarith only [this, h1_r]
        have hcomb_allow :
            Real.logb 2 3 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 + (a : ℝ) * Real.logb 2 9 +
              ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
            lam * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
              C_lam * (s n : ℝ) + Real.logb 2 (s n : ℝ) := by
          dsimp only [C_lam]
          have hexp : (lam * (s n : ℝ) + 1) * (Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ)) =
              lam * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
              lam * Real.logb 2 (lam + 2) * (s n : ℝ) +
              Real.logb 2 (lam + 2) + Real.logb 2 (s n : ℝ) := by ring
          linarith only [hlog3, hterm_log3, hterm_log9, hprod_bound, hexp, hterm_const]
        exact hlog_le.trans hcomb_allow
      -- Now show `C_lam * s n + logb 2 (s n) ≤ δ * (s n * logb 2 (s n))`.
      have hKlog_ge : (2 * C_lam + 4) / δ ≤ (K_log : ℝ) := by
        have h1 : (2 * C_lam + 4) / δ ≤ (Nat.ceil ((2 * C_lam + 4) / δ) : ℝ) := Nat.le_ceil _
        have hle : (Nat.ceil ((2 * C_lam + 4) / δ) : ℝ) ≤ (K_log : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((2 * C_lam + 4) / δ) ≤ K_log)
        linarith only [h1, hle]
      have hKlog_mul : 2 * C_lam + 4 ≤ δ * Real.logb 2 (s n : ℝ) := by
        have h := (div_le_iff₀ hδ_pos).mp (hKlog_ge.trans hlog_ge)
        linarith only [h]
      have hKlog_sn : (K_log : ℝ) ≤ (s n : ℝ) := by
        have hle : K_log ≤ 2 ^ K_log := (Nat.lt_two_pow_self).le
        exact_mod_cast (hle.trans (hn_Klog.trans hsn_ge_n))
      have hKlog_sn_mul : 2 ≤ δ * (s n : ℝ) := by
        have h := (div_le_iff₀ hδ_pos).mp (hKlog_ge.trans hKlog_sn)
        linarith only [h, hClam_nn]
      have hterm_a : C_lam * (s n : ℝ) ≤ (δ / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
        have h1 : C_lam ≤ (δ / 2) * Real.logb 2 (s n : ℝ) := by linarith only [hKlog_mul]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (s n))
        linarith only [h2]
      have hterm_b : Real.logb 2 (s n : ℝ) ≤ (δ / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
        have h1 : 1 ≤ (δ / 2) * (s n : ℝ) := by linarith only [hKlog_sn_mul]
        have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
        linarith only [h2]
      linarith only [h1, hterm_a, hterm_b]
    -- Bound `C_p ≤ δ * (p + 1) * E`.
    have hCp_bound : C_p ≤ δ * ((p : ℝ) + 1) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
      have hKcp_ge : max 0 C_p / (δ * ((p : ℝ) + 1)) ≤ (K_cp : ℝ) := by
        have h1 : max 0 C_p / (δ * ((p : ℝ) + 1)) ≤
            (Nat.ceil (max 0 C_p / (δ * ((p : ℝ) + 1))) : ℝ) := Nat.le_ceil _
        have hle : (Nat.ceil (max 0 C_p / (δ * ((p : ℝ) + 1))) : ℝ) ≤ (K_cp : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (max 0 C_p / (δ * ((p : ℝ) + 1))) ≤ K_cp)
        linarith only [h1, hle]
      have hKcp_sn : (K_cp : ℝ) ≤ (s n : ℝ) := by exact_mod_cast (hn_Kcp.trans hsn_ge_n)
      have h1 : max 0 C_p ≤ δ * ((p : ℝ) + 1) * (s n : ℝ) := by
        have h := (div_le_iff₀ (by positivity : 0 < δ * ((p : ℝ) + 1))).mp
          (hKcp_ge.trans hKcp_sn)
        linarith only [h]
      have hlog_ge_1 : (1 : ℝ) ≤ Real.logb 2 (s n : ℝ) := by
        have h4 : (4 : ℝ) ≤ (K_log : ℝ) := by exact_mod_cast (by omega : 4 ≤ K_log)
        linarith only [h4, hlog_ge]
      have h2 : C_p ≤ max 0 C_p := le_max_right 0 C_p
      have h3 : δ * ((p : ℝ) + 1) * (s n : ℝ) ≤
          δ * ((p : ℝ) + 1) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
        have hnn : 0 ≤ δ * ((p : ℝ) + 1) * (s n : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlog_ge_1 hnn
        linarith only [hmul]
      linarith only [h1, h2, h3]
    -- Put everything together and divide by `(p : ℝ) - 1 > 0`.
    have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
    rw [hp1_cast] at hlog_fin
    have hmul_p : ((h * r * (g * L) * p : ℕ) : ℝ) - (((g * L + h * r * d) * p : ℕ) : ℝ) =
        (p : ℝ) * (((h * r * (g * L) : ℕ) : ℝ) - ((g * L + h * r * d : ℕ) : ℝ)) := by
      push_cast; ring
    have hpop_p : (p : ℝ) * ((1 - δ) * ((s n : ℝ) * Real.logb 2 (s n : ℝ))) ≤
        ((h * r * (g * L) * p : ℕ) : ℝ) - (((g * L + h * r * d) * p : ℕ) : ℝ) := by
      rw [hmul_p]
      exact mul_le_mul_of_nonneg_left hpop (Nat.cast_nonneg p)
    have hcomb : (((p : ℝ) - lam) - 2 * ((p : ℝ) + 1) * δ) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) ≤
        ((p : ℝ) - 1) * Real.logb 2 (Fintype.card G : ℝ) := by
      linarith only [hlog_fin, hlog_allow, hCp_bound, hpop_p]
    have h2delta : 2 * ((p : ℝ) + 1) * δ = (ε / 2) * ((p : ℝ) - 1) := by
      dsimp only [δ]
      have hp_ne : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h2delta] at hcomb
    have hfinal : (((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) * ((p : ℝ) - 1) ≤
        ((p : ℝ) - lam) - (ε / 2) * ((p : ℝ) - 1) := by
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
      have h1 : (((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) * ((p : ℝ) - 1) =
          ((p : ℝ) - lam) - ε * ((p : ℝ) - 1) := by field_simp
      rw [h1]
      nlinarith
    have hmul_final : ((((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) *
        ((s n : ℝ) * Real.logb 2 (s n : ℝ))) * ((p : ℝ) - 1) ≤
        Real.logb 2 (Fintype.card G : ℝ) * ((p : ℝ) - 1) := by
      calc
        ((((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) * ((s n : ℝ) * Real.logb 2 (s n : ℝ))) *
            ((p : ℝ) - 1)
          = ((((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) * ((p : ℝ) - 1)) *
              ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by ring
        _ ≤ (((p : ℝ) - lam) - (ε / 2) * ((p : ℝ) - 1)) *
              ((s n : ℝ) * Real.logb 2 (s n : ℝ)) :=
            mul_le_mul_of_nonneg_right hfinal hE_pos.le
        _ ≤ ((p : ℝ) - 1) * Real.logb 2 (Fintype.card G : ℝ) := hcomb
        _ = Real.logb 2 (Fintype.card G : ℝ) * ((p : ℝ) - 1) := by ring
    exact le_of_mul_le_mul_right hmul_final hp1_pos
  rw [show max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) - ε =
      max (0 - ε) (((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) by
    rcases le_total (0 : ℝ) (((p : ℝ) - lam) / ((p : ℝ) - 1)) with h | h <;> simp [h]]
  rcases le_total (0 - ε) (((p : ℝ) - lam) / ((p : ℝ) - 1) - ε) with h | h
  · rw [max_eq_right h]; exact hbranch1
  · rw [max_eq_left h]; exact hbranch0

/-! ## Section 4: Balanced `p`-Partition, Selector Cost, and Asymptotic Theorem 2 Upper Bound -/

/-- Balanced `p`-partition of `Fin (2 ^ n)` using the first `⌈log₂ p⌉` address bits,
grouping the `2 ^ ⌈log₂ p⌉` patterns modulo `p`. -/
def balancedPart (p n : ℕ) (v : Fin p) : Finset (Fin (2 ^ n)) :=
  univ.filter (fun x : Fin (2 ^ n) => (x.val % 2 ^ Nat.clog 2 p) % p = v.val)

theorem balancedPart_disj (p n : ℕ) :
    Pairwise (fun i j : Fin p => Disjoint (balancedPart p n i) (balancedPart p n j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro x hi hj
  simp only [balancedPart, mem_filter, mem_univ, true_and] at hi hj
  exact hij (Fin.ext (hi.symm.trans hj))

theorem balancedPart_cover (p n : ℕ) (hp : 0 < p) :
    @Finset.biUnion (Fin p) (Fin (2 ^ n)) (Classical.decEq _) univ (balancedPart p n) = univ := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, balancedPart, mem_filter, iff_true]
  exact ⟨⟨(x.val % 2 ^ Nat.clog 2 p) % p, Nat.mod_lt _ hp⟩, rfl⟩

theorem two_pow_clog_lt_two_mul (p : ℕ) (hp : 2 ≤ p) : 2 ^ Nat.clog 2 p < 2 * p := by
  let m := Nat.clog 2 p
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hle : p ≤ 2 ^ m := Nat.le_pow_clog (by decide) p
    rw [hm0, pow_zero] at hle
    omega
  have hlt : 2 ^ (m - 1) < p := by
    by_contra hge
    push Not at hge
    have : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
    omega
  calc
    2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
    _ < 2 * p := Nat.mul_lt_mul_of_pos_left hlt (by decide)

theorem balancedPart_balanced (p n : ℕ) (hp : 2 ≤ p) (hmn : Nat.clog 2 p ≤ n) (v : Fin p) :
    2 ^ n ≤ 2 * p * (balancedPart p n v).card := by
  let m := Nat.clog 2 p
  have hp_le : p ≤ 2 ^ m := Nat.le_pow_clog (by decide) p
  have hM_lt : 2 ^ m < 2 * p := two_pow_clog_lt_two_mul p hp
  -- Inject `Fin (2 ^ (n - m))` into `balancedPart p n v` via `q ↦ v + 2^m * q`.
  let ι : Fin (2 ^ (n - m)) → Fin (2 ^ n) := fun q =>
    ⟨v.val + 2 ^ m * q.val, by
      have hv : v.val < 2 ^ m := lt_of_lt_of_le v.isLt hp_le
      have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hmn]
      calc
        v.val + 2 ^ m * q.val < 2 ^ m + 2 ^ m * q.val := Nat.add_lt_add_right hv _
        _ = 2 ^ m * (q.val + 1) := by ring
        _ ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_left _ q.isLt
        _ = 2 ^ n := hpow⟩
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ h
    have hval : v.val + 2 ^ m * q₁.val = v.val + 2 ^ m * q₂.val := congrArg Fin.val h
    have hmul : 2 ^ m * q₁.val = 2 ^ m * q₂.val := Nat.add_left_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos m) hmul)
  have hι_mem : ∀ q : Fin (2 ^ (n - m)), ι q ∈ balancedPart p n v := by
    intro q
    simp only [balancedPart, mem_filter, mem_univ, true_and, ι]
    have hv : v.val < 2 ^ m := lt_of_lt_of_le v.isLt hp_le
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt v.isLt]
  have hcard : 2 ^ (n - m) ≤ (balancedPart p n v).card := by
    have hsub : univ.image ι ⊆ balancedPart p n v := by
      intro x hx
      obtain ⟨q, _, rfl⟩ := mem_image.mp hx
      exact hι_mem q
    calc
      2 ^ (n - m) = (univ : Finset (Fin (2 ^ (n - m)))).card := by simp
      _ = (univ.image ι).card := (card_image_of_injective _ hι_inj).symm
      _ ≤ (balancedPart p n v).card := card_le_card hsub
  have hpow : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  calc
    2 ^ n = 2 ^ m * 2 ^ (n - m) := hpow
    _ ≤ (2 * p) * (balancedPart p n v).card := Nat.mul_le_mul hM_lt.le hcard

/-- The `k`-bit pattern indicator `x ↦ decide (x % 2^k = r % 2^k)`. -/
def patInd (n k r : ℕ) : Wire (Fin (2 ^ n)) :=
  fun x => decide (x.val % 2 ^ k = r % 2 ^ k)

private theorem mod_two_pow_succ_eq_iff (a b k : ℕ) :
    a % 2 ^ (k + 1) = b % 2 ^ (k + 1) ↔
      a % 2 ^ k = b % 2 ^ k ∧ a.testBit k = b.testBit k := by
  have hdecomp : ∀ x : ℕ, x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
    intro x
    have h1 : x = x % 2 ^ k + 2 ^ k * (x / 2 ^ k) := (Nat.mod_add_div x (2 ^ k)).symm
    have h2 : x / 2 ^ k = (x / 2 ^ k) % 2 + 2 * ((x / 2 ^ k) / 2) :=
      (Nat.mod_add_div (x / 2 ^ k) 2).symm
    have h3 : x = (x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2)) + 2 ^ (k + 1) * ((x / 2 ^ k) / 2) := by
      conv_lhs => rw [h1, h2]
      rw [pow_succ']
      ring
    have hlt : x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) < 2 ^ (k + 1) := by
      have hm1 : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
      have hm2 : 2 ^ k * ((x / 2 ^ k) % 2) ≤ 2 ^ k * 1 :=
        Nat.mul_le_mul_left _ (by omega : (x / 2 ^ k) % 2 ≤ 1)
      rw [pow_succ']
      omega
    conv_lhs => rw [h3]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have htb : ∀ x y : ℕ, x.testBit k = y.testBit k ↔ (x / 2 ^ k) % 2 = (y / 2 ^ k) % 2 := by
    intro x y
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hx : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
    have hy : (y / 2 ^ k) % 2 = 0 ∨ (y / 2 ^ k) % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]
  rw [hdecomp a, hdecomp b, htb]
  constructor
  · intro h
    have hmod : a % 2 ^ k = b % 2 ^ k := by
      have ha : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.two_pow_pos k)
      have hb : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
      have h1 := congrArg (· % 2 ^ k) h
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
    rw [hmod] at h
    have hdiv := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) (Nat.add_left_cancel h)
    exact ⟨hmod, hdiv⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Every `k`-bit pattern indicator costs at most `2 * k` gates from `bitBank n`. -/
theorem patInd_cost (n k r : ℕ) (hkn : k ≤ n) :
    Cost (bitBank n) (2 * k) {patInd n k r} := by
  induction k with
  | zero =>
    apply Cost.free
    have hEq : patInd n 0 r = fun _ => true := by
      funext x
      simp [patInd, Nat.mod_one]
    rw [hEq, Set.singleton_subset_iff]
    exact true_mem_bitBank n
  | succ k ih =>
    have hprev := ih (by omega)
    let lit : Wire (Fin (2 ^ n)) := fun x => (x.val.testBit k == r.testBit k)
    have hlit : Cost (bitBank n) 1 {lit} := by
      cases hr : r.testBit k
      · have hEq : lit = fun x => !(x.val.testBit k) := by
          funext x; simp [lit, hr]
        rw [hEq]
        exact (Step.neg (testBit_mem_bitBank n ⟨k, hkn⟩)).cost
      · have hEq : lit = fun x => x.val.testBit k := by
          funext x; simp [lit, hr]
        rw [hEq]
        exact Cost.free (Set.singleton_subset_iff.mpr (testBit_mem_bitBank n ⟨k, hkn⟩))
    have hboth := hprev.join hlit
    have hcomb : Cost ({patInd n k r} ∪ {lit}) 1 {patInd n (k + 1) r} := by
      have hEq : patInd n (k + 1) r = fun x => patInd n k r x && lit x := by
        funext x
        simp only [patInd, lit]
        exact Bool.eq_iff_iff.mpr (by
          simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
          exact mod_two_pow_succ_eq_iff x.val r k)
      rw [hEq]
      exact (Step.conj (Or.inl rfl) (Or.inr rfl)).cost
    exact (hboth.trans hcomb).mono Set.Subset.rfl (by omega) Set.Subset.rfl

/-- Each part indicator of `balancedPart p n` costs at most `4 * Nat.clog 2 p + 1` gates. -/
theorem balancedPart_ind_cost (p n : ℕ) (hp : 2 ≤ p) (hmn : Nat.clog 2 p ≤ n) (v : Fin p) :
    Cost (bitBank n) (4 * Nat.clog 2 p + 1) {fun x => decide (x ∈ balancedPart p n v)} := by
  let m := Nat.clog 2 p
  have hp_le : p ≤ 2 ^ m := Nat.le_pow_clog (by decide) p
  have hM_lt : 2 ^ m < 2 * p := two_pow_clog_lt_two_mul p hp
  by_cases hvp : v.val + p < 2 ^ m
  · have hEq : (fun x : Fin (2 ^ n) => decide (x ∈ balancedPart p n v)) =
        fun x => patInd n m v.val x || patInd n m (v.val + p) x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [balancedPart, mem_filter, mem_univ, true_and, patInd,
        Bool.or_eq_true, decide_eq_true_eq]
      have hv_lt : v.val < 2 ^ m := lt_of_lt_of_le v.isLt hp_le
      rw [Nat.mod_eq_of_lt hv_lt, Nat.mod_eq_of_lt hvp]
      have hxm : x.val % 2 ^ m < 2 * p := lt_trans (Nat.mod_lt _ (Nat.two_pow_pos m)) hM_lt
      constructor
      · intro h
        have hq : (x.val % 2 ^ m) / p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hxm
        have hdiv := Nat.mod_add_div (x.val % 2 ^ m) p
        rw [h] at hdiv
        cases hq' : (x.val % 2 ^ m) / p with
        | zero => left; rw [hq', mul_zero, add_zero] at hdiv; exact hdiv.symm
        | succ k =>
          cases k with
          | zero => right; rw [hq', zero_add, mul_one] at hdiv; exact hdiv.symm
          | succ _ => omega
      · rintro (h | h)
        · rw [h, Nat.mod_eq_of_lt v.isLt]
        · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    rw [hEq]
    have h1 := patInd_cost n m v.val hmn
    have h2 := patInd_cost n m (v.val + p) hmn
    have hjoin := h1.join h2
    have hor : Cost ({patInd n m v.val} ∪ {patInd n m (v.val + p)}) 1
        {fun x => patInd n m v.val x || patInd n m (v.val + p) x} :=
      (Step.disj (Or.inl rfl) (Or.inr rfl)).cost
    exact (hjoin.trans hor).mono Set.Subset.rfl (by omega) Set.Subset.rfl
  · have hEq : (fun x : Fin (2 ^ n) => decide (x ∈ balancedPart p n v)) = patInd n m v.val := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [balancedPart, mem_filter, mem_univ, true_and, patInd, decide_eq_true_eq]
      have hv_lt : v.val < 2 ^ m := lt_of_lt_of_le v.isLt hp_le
      rw [Nat.mod_eq_of_lt hv_lt]
      have hxm_lt : x.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
      have hxm : x.val % 2 ^ m < 2 * p := lt_trans hxm_lt hM_lt
      constructor
      · intro h
        have hq : (x.val % 2 ^ m) / p < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hxm
        have hdiv := Nat.mod_add_div (x.val % 2 ^ m) p
        rw [h] at hdiv
        cases hq' : (x.val % 2 ^ m) / p with
        | zero => rw [hq', mul_zero, add_zero] at hdiv; exact hdiv.symm
        | succ k =>
          cases k with
          | zero => rw [hq', zero_add, mul_one] at hdiv; omega
          | succ _ => omega
      · intro h
        rw [h, Nat.mod_eq_of_lt v.isLt]
    rw [hEq]
    exact (patInd_cost n m v.val hmn).mono Set.Subset.rfl (by omega) Set.Subset.rfl

/-- Explicit selector cost for `balancedPart p n` via `selector_cost_of_indicators`. -/
def balancedSelectorCost (p : ℕ) : ℕ :=
  p * (4 * Nat.clog 2 p + 1) + 2 * p

theorem balancedPart_selector_cost (p n : ℕ) (hp : 2 ≤ p) (hmn : Nat.clog 2 p ≤ n)
    (w : Fin p → Wire (Fin (2 ^ n))) :
    Cost (bitBank n ∪ Set.range w) (balancedSelectorCost p)
      {Box.splice ⟨balancedPart p n, balancedPart_disj p n,
        balancedPart_cover p n (by omega), fun _ => Set.univ⟩ w} := by
  have h := selector_cost_of_indicators (bitBank n) (false_mem_bitBank n)
    (balancedPart p n) (balancedPart_disj p n) (balancedPart_cover p n (by omega))
    (4 * Nat.clog 2 p + 1) (fun v => by convert balancedPart_ind_cost p n hp hmn v) w
  simpa only [Fintype.card_fin, balancedSelectorCost] using h

private theorem div_factorial_bound (b j : ℕ) (hj : 1 ≤ j) :
    (3 * (b + j) ^ 2) ^ j / j.factorial ≤ 3 ^ b * 9 ^ j * (b + j) ^ j := by
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.factorial_pos j)]
  have hadd := add_pow_le_three_pow_mul b j hj
  have hfac := pow_self_le_three_pow_mul_factorial j
  have hle : (3 * (b + j) ^ 2) ^ j ≤ (3 ^ b * 9 ^ j * (b + j) ^ j) * j.factorial := by
    calc
      (3 * (b + j) ^ 2) ^ j = 3 ^ j * (b + j) ^ j * (b + j) ^ j := by
        rw [mul_pow, sq, mul_pow, mul_assoc]
      _ ≤ 3 ^ j * (b + j) ^ j * (3 ^ b * j ^ j) := Nat.mul_le_mul_left _ hadd
      _ ≤ 3 ^ j * (b + j) ^ j * (3 ^ b * (3 ^ j * j.factorial)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
      _ = (3 ^ b * (3 ^ j * 3 ^ j) * (b + j) ^ j) * j.factorial := by ring
      _ = (3 ^ b * 9 ^ j * (b + j) ^ j) * j.factorial := by
        have : 3 ^ j * 3 ^ j = 9 ^ j := by rw [← mul_pow]; norm_num
        rw [this]
  rw [mul_comm _ j.factorial] at hle
  exact hle.trans (Nat.le_add_right _ _)

/-- Asymptotic Theorem 2 upper bound (`Paper.typ` Theorem 2):
for fixed `p ≥ 2`, fixed `lam ≥ 1`, any `ε > 0`, and any `s : ℕ → ℕ` with `n ≤ s n`,
eventually there is a balanced `p`-box cover of `A_{s n}` inside `A_{⌊lam * s n⌋}`
(all boxes using the same balanced partition `balancedPart p n`) with
`log₂ |G| ≤ (max(0, (p - lam) / (p - 1)) + ε) * s n * log₂ (s n)`. -/
theorem theorem2_box_upper (p : ℕ) (hp : 2 ≤ p) (lam : ℝ) (hlam : 1 ≤ lam)
    (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ (G : Type) (_ : Fintype G) (boxes : G → Box (Fin (2 ^ n)) (Fin p)),
        (∀ b v, 2 ^ n ≤ 2 * p * ((boxes b).part v).card) ∧
        (∀ b f, (boxes b).mem f → Cost (bitBank n) ⌊lam * (s n : ℝ)⌋₊ {f}) ∧
        (∀ f, Cost (bitBank n) (s n) {f} → ∃ b, (boxes b).mem f) ∧
        Real.logb 2 (Fintype.card G : ℝ) ≤
          (max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) + ε) *
            ((s n : ℝ) * Real.logb 2 (s n)) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog3 : Real.logb 2 3 ≤ 2 := by
    have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h34
    simpa [Real.logb_pow, hlog2_1] using this
  have hlog9 : Real.logb 2 9 ≤ 4 := by
    have h916 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h916
    simpa [Real.logb_pow, hlog2_1] using this
  -- Split into `lam = 1` (singleton boxes) and `1 < lam` (shared-prefix boxes).
  rcases eq_or_lt_of_le hlam with rfl | hlam_gt
  · -- Case `lam = 1`: singleton boxes on `balancedPart p n`.
    let K : ℕ := Nat.ceil (40 / ε) + 4
    refine ⟨max (Nat.clog 2 p) (2 ^ K), fun n hn => ?_⟩
    have hmn : Nat.clog 2 p ≤ n := le_of_max_le_left hn
    have hn_2K : 2 ^ K ≤ n := le_of_max_le_right hn
    have hsn_ge_n : n ≤ s n := hns n
    have hsn_2 : 2 ≤ s n := by
      have : 2 ≤ 2 ^ K := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsn_pos : 1 ≤ s n := by omega
    have hlog_ge : (K : ℝ) ≤ Real.logb 2 (s n) := by
      have hpow : 2 ^ K ≤ s n := hn_2K.trans hsn_ge_n
      have hlog : K ≤ Nat.log 2 (s n) :=
        (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
      exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
    have hlog_pos : 0 < Real.logb 2 (s n) := by
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 4 ≤ K)
      linarith only [this, hlog_ge]
    let G := {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) (s n) {f}}
    let boxes : G → Box (Fin (2 ^ n)) (Fin p) := fun f =>
      { part := balancedPart p n
        disj := balancedPart_disj p n
        cover := balancedPart_cover p n (by omega)
        side := fun _ => {f.1} }
    refine ⟨G, inferInstance, boxes, ?_, ?_, ?_, ?_⟩
    · intro _ v; exact balancedPart_balanced p n hp hmn v
    · intro b f hf
      have heq : f = b.1 := by
        ext x
        have hx : x ∈ balancedPart p n ((boxes b).partOf x) := (boxes b).mem_partOf x
        obtain ⟨g, hg, hagree⟩ := hf ((boxes b).partOf x)
        have : g = b.1 := hg
        rw [← this]
        exact hagree x hx
      rw [heq]
      simpa using b.2
    · intro f hf
      exact ⟨⟨f, hf⟩, fun _ => ⟨f, rfl, fun _ _ => rfl⟩⟩
    · have hG_pos : 1 ≤ Fintype.card G := by
        have hf : Cost (bitBank n) (s n) {fun _ : Fin (2 ^ n) => false} :=
          Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
        exact Fintype.card_pos_iff.mpr ⟨⟨_, hf⟩⟩
      have hG_le : (Fintype.card G : ℝ) ≤
          3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ (s n) * ((n + 2 + s n : ℕ) : ℝ) ^ (s n + 1) := by
        exact_mod_cast circuit_count_bitBank_le n (s n)
      have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Nat.cast_pos.mpr hG_pos) hG_le
      have hrhs_expand : Real.logb 2
          (3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ (s n) * ((n + 2 + s n : ℕ) : ℝ) ^ (s n + 1)) =
          Real.logb 2 3 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 +
            (s n : ℝ) * Real.logb 2 9 +
            ((s n + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + s n : ℕ) : ℝ) := by
        rw [Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by norm_num) (by positivity),
          Real.logb_pow, Real.logb_pow, Real.logb_pow]
      rw [hrhs_expand] at hlog_le
      have harg_le : ((n + 2 + s n : ℕ) : ℝ) ≤ 4 * (s n : ℝ) := by
        have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
        have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
        push_cast; linarith only [hn_r, h2_r]
      have hlog_arg : Real.logb 2 ((n + 2 + s n : ℕ) : ℝ) ≤ 2 + Real.logb 2 (s n : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg_le
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.logb_pow, hlog2_1]; ring
        rw [Real.logb_mul (by norm_num) (Nat.cast_pos.mpr hsn_pos).ne', h4] at h1
        exact h1
      have hbound1 : Real.logb 2 (Fintype.card G : ℝ) ≤
          (s n : ℝ) * Real.logb 2 (s n : ℝ) + 18 * (s n : ℝ) + Real.logb 2 (s n : ℝ) := by
        have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
        have h1_r : (1 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_pos
        have hn2 : ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 ≤ 2 * (s n : ℝ) + 4 := by
          have h1 : ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 ≤ ((n + 2 : ℕ) : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
          have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := Nat.cast_add n 2
          linarith only [h1, hcast, hn_r]
        have hs9 : (s n : ℝ) * Real.logb 2 9 ≤ 4 * (s n : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog9 (Nat.cast_nonneg (α := ℝ) (s n))
          linarith only [this]
        have hprod : ((s n + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + s n : ℕ) : ℝ) ≤
            (s n : ℝ) * Real.logb 2 (s n : ℝ) + 2 * (s n : ℝ) + 2 + Real.logb 2 (s n : ℝ) := by
          have h1 : ((s n + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + s n : ℕ) : ℝ) ≤
              ((s n + 1 : ℕ) : ℝ) * (2 + Real.logb 2 (s n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_arg (Nat.cast_nonneg _)
          have hcast : ((s n + 1 : ℕ) : ℝ) = (s n : ℝ) + 1 := Nat.cast_succ (s n)
          rw [hcast] at h1 ⊢
          linarith only [h1]
        linarith only [hlog_le, hlog3, hn2, hs9, hprod, h1_r]
      have hK_ge : 40 / ε ≤ (K : ℝ) := by
        have h1 : 40 / ε ≤ (Nat.ceil (40 / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (40 / ε) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (40 / ε) ≤ K)
        linarith only [h1, h2]
      have hK_log : 40 ≤ ε * Real.logb 2 (s n : ℝ) := by
        have h := (div_le_iff₀ hε).mp (hK_ge.trans hlog_ge)
        linarith only [h]
      have hK_sn : (K : ℝ) ≤ (s n : ℝ) := by
        have hle : K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
        exact_mod_cast (hle.trans (hn_2K.trans hsn_ge_n))
      have hK_sn_mul : 40 ≤ ε * (s n : ℝ) := by
        have h := (div_le_iff₀ hε).mp (hK_ge.trans hK_sn)
        linarith only [h]
      have hterm1 : 18 * (s n : ℝ) ≤ (ε / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
        have h1 : 18 ≤ (ε / 2) * Real.logb 2 (s n : ℝ) := by linarith only [hK_log]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (s n))
        linarith only [h2]
      have hterm2 : Real.logb 2 (s n : ℝ) ≤ (ε / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
        have h1 : 1 ≤ (ε / 2) * (s n : ℝ) := by linarith only [hK_sn_mul]
        have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
        linarith only [h2]
      have hmax1 : max 0 (((p : ℝ) - 1) / ((p : ℝ) - 1)) = 1 := by
        rw [div_self hp1_pos.ne']
        norm_num
      rw [hmax1]
      linarith only [hbound1, hterm1, hterm2]
  · -- Case `1 < lam`: shared-prefix `p`-box cover on `balancedPart p n`.
    let c_p := balancedSelectorCost p
    let C_j : ℝ := ((c_p : ℝ) + (p : ℝ)) / ((p : ℝ) - 1)
    have hCj_nn : 0 ≤ C_j := by positivity
    let K_lam : ℕ := Nat.ceil (((c_p : ℝ) + 2) / (lam - 1)) + 2
    let K_log : ℕ := Nat.ceil (40 / ε) + 4
    let K_sn : ℕ := Nat.ceil ((2 * C_j + 2) / ε) + 4
    let n₀ : ℕ := max (max (Nat.clog 2 p) K_lam) (max (2 ^ K_log) K_sn)
    refine ⟨n₀, fun n hn => ?_⟩
    have hmn : Nat.clog 2 p ≤ n := le_of_max_le_left (le_of_max_le_left hn)
    have hn_Klam : K_lam ≤ n := le_of_max_le_right (le_of_max_le_left hn)
    have hn_2K : 2 ^ K_log ≤ n := le_of_max_le_left (le_of_max_le_right hn)
    have hn_Ksn : K_sn ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    have hsn_ge_n : n ≤ s n := hns n
    have hsn_2 : 2 ≤ s n := by
      have : 2 ≤ 2 ^ K_log := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ K_log := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsn_pos : 1 ≤ s n := by omega
    have hlog_ge : (K_log : ℝ) ≤ Real.logb 2 (s n) := by
      have hpow : 2 ^ K_log ≤ s n := hn_2K.trans hsn_ge_n
      have hlog : K_log ≤ Nat.log 2 (s n) :=
        (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
      exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
    have hlog_pos : 0 < Real.logb 2 (s n) := by
      have : (4 : ℝ) ≤ (K_log : ℝ) := by exact_mod_cast (by omega : 4 ≤ K_log)
      linarith only [this, hlog_ge]
    let a := ⌊lam * (s n : ℝ)⌋₊
    -- Show `s n + c_p ≤ a`.
    have hsc_le_a : s n + c_p ≤ a := by
      have h1 : ((c_p : ℝ) + 2) / (lam - 1) ≤ (s n : ℝ) := by
        have hceil : ((c_p : ℝ) + 2) / (lam - 1) ≤ (Nat.ceil (((c_p : ℝ) + 2) / (lam - 1)) : ℝ) :=
          Nat.le_ceil _
        have hle : (Nat.ceil (((c_p : ℝ) + 2) / (lam - 1)) : ℝ) ≤ (s n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (((c_p : ℝ) + 2) / (lam - 1)) ≤ s n)
        linarith only [hceil, hle]
      have h2 : (c_p : ℝ) + 2 ≤ (lam - 1) * (s n : ℝ) := by
        have h := (div_le_iff₀ (by linarith only [hlam_gt] : 0 < lam - 1)).mp h1
        linarith only [h]
      have h3 : ((s n + c_p : ℕ) : ℝ) ≤ lam * (s n : ℝ) := by
        push_cast; linarith only [h2]
      exact Nat.le_floor h3
    -- Define the prefix length `j`.
    let j : ℕ := if p * s n + c_p ≤ a then 0 else (p * s n + c_p - a + (p - 2)) / (p - 1)
    have hj_le_sn : j ≤ s n := by
      dsimp only [j]
      split_ifs with hpa
      · exact Nat.zero_le _
      · rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p - 1)]
        have hsub : p * s n + c_p - a ≤ (p - 1) * s n := by
          have : p * s n = s n + (p - 1) * s n := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
            ring
          omega
        omega
    have hbudget_j : j + p * (s n - j) + c_p ≤ a := by
      have hrew : j + p * (s n - j) + c_p = p * s n + c_p - (p - 1) * j := by
        have h1 : p * (s n - j) = p * s n - p * j := Nat.mul_sub_left_distrib p (s n) j
        have h2 : p * j = j + (p - 1) * j := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
          ring
        have h3 : p * j ≤ p * s n := Nat.mul_le_mul_left p hj_le_sn
        omega
      rw [hrew]
      dsimp only [j]
      split_ifs with hpa
      · simp [hpa]
      · have hmul : p * s n + c_p - a ≤
            (p - 1) * ((p * s n + c_p - a + (p - 2)) / (p - 1)) := by
          have hlt := Nat.lt_div_mul_add (a := p * s n + c_p - a + (p - 2)) (by omega : 0 < p - 1)
          rw [mul_comm _ (p - 1)] at hlt
          omega
        omega
    -- Apply `shared_prefix_box_cover`.
    obtain ⟨G, hGfin, boxes, hpart, hcov, hsound, hcardG⟩ :=
      shared_prefix_box_cover (bitBankFinset n) (balancedPart p n)
        (balancedPart_disj p n) (balancedPart_cover p n (by omega))
        c_p (balancedPart_selector_cost p n hp hmn) (s n) j
    refine ⟨G, hGfin, boxes, ?_, ?_, ?_, ?_⟩
    · intro b v
      rw [hpart b]
      exact balancedPart_balanced p n hp hmn v
    · intro b f hf
      have h1 := hsound b f hf
      rw [Fintype.card_fin] at h1
      exact h1.mono Set.Subset.rfl hbudget_j Set.Subset.rfl
    · exact hcov
    · -- Bound `Real.logb 2 (Fintype.card G : ℝ)`.
      rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · -- Case `j = 0`: `Fintype.card G ≤ 1`, so `logb 2 |G| ≤ 0`.
        simp only [hj0, pow_zero, Nat.factorial_zero, Nat.div_one, ↓reduceIte, add_zero] at hcardG
        have hlog_le0 : Real.logb 2 (Fintype.card G : ℝ) ≤ 0 := by
          rcases Nat.eq_zero_or_pos (Fintype.card G) with hG0 | hGpos
          · simp [hG0]
          · have hG1 : Fintype.card G = 1 := by omega
            simp [hG1]
        have hrhs_nn : 0 ≤ (max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) + ε) *
            ((s n : ℝ) * Real.logb 2 (s n)) := by
          have h1 : 0 ≤ max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) + ε := by
            linarith only [le_max_left 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)), hε]
          exact mul_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)
        exact hlog_le0.trans hrhs_nn
      · -- Case `1 ≤ j`: combine both terms in `hcardG`.
        have hG_pos : 1 ≤ Fintype.card G := by
          have hf : Cost (bitBank n) (s n) {fun _ : Fin (2 ^ n) => false} :=
            Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
          obtain ⟨b₀, _⟩ := hcov _ hf
          exact Fintype.card_pos_iff.mpr ⟨b₀⟩
        have hb_le : (bitBankFinset n).card ≤ n + 2 := card_bitBankFinset_le n
        have hcardG_le : Fintype.card G ≤ 4 * 3 ^ (n + 2) * 9 ^ j * (n + 2 + j) ^ j := by
          have hj_ne : j ≠ 0 := by omega
          simp only [hj_ne, ↓reduceIte] at hcardG
          have ht1 : (3 * ((bitBankFinset n).card + j) ^ 2) ^ j / j.factorial ≤
              3 ^ (n + 2) * 9 ^ j * (n + 2 + j) ^ j := by
            refine (div_factorial_bound (bitBankFinset n).card j hj_pos).trans ?_
            have h3 : 3 ^ (bitBankFinset n).card ≤ 3 ^ (n + 2) :=
              Nat.pow_le_pow_right (by decide) hb_le
            have hbj : ((bitBankFinset n).card + j) ^ j ≤ (n + 2 + j) ^ j :=
              Nat.pow_le_pow_left (by omega) j
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) hbj
          have ht2 : 3 * 3 ^ (bitBankFinset n).card * 9 ^ (j - 1) *
              ((bitBankFinset n).card + (j - 1)) ^ j ≤
              3 * 3 ^ (n + 2) * 9 ^ j * (n + 2 + j) ^ j := by
            have h3 : 3 ^ (bitBankFinset n).card ≤ 3 ^ (n + 2) :=
              Nat.pow_le_pow_right (by decide) hb_le
            have h9 : 9 ^ (j - 1) ≤ 9 ^ j := Nat.pow_le_pow_right (by decide) (Nat.sub_le j 1)
            have hbj : ((bitBankFinset n).card + (j - 1)) ^ j ≤ (n + 2 + j) ^ j :=
              Nat.pow_le_pow_left (by omega) j
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h3) h9) hbj
          calc
            Fintype.card G
              ≤ 3 ^ (n + 2) * 9 ^ j * (n + 2 + j) ^ j +
                  3 * 3 ^ (n + 2) * 9 ^ j * (n + 2 + j) ^ j :=
                hcardG.trans (Nat.add_le_add ht1 ht2)
            _ = 4 * 3 ^ (n + 2) * 9 ^ j * (n + 2 + j) ^ j := by ring
        have hG_r : (Fintype.card G : ℝ) ≤
            4 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ j * ((n + 2 + j : ℕ) : ℝ) ^ j := by
          exact_mod_cast hcardG_le
        have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num)
          (Nat.cast_pos.mpr hG_pos) hG_r
        have h4 : Real.logb 2 (4 : ℝ) = 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.logb_pow, hlog2_1]; ring
        have hrhs_expand : Real.logb 2
            (4 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ j * ((n + 2 + j : ℕ) : ℝ) ^ j) =
            2 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 +
              (j : ℝ) * Real.logb 2 9 +
              (j : ℝ) * Real.logb 2 ((n + 2 + j : ℕ) : ℝ) := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by norm_num) (by positivity),
            Real.logb_pow, Real.logb_pow, Real.logb_pow, h4]
        rw [hrhs_expand] at hlog_le
        have harg_le : ((n + 2 + j : ℕ) : ℝ) ≤ 4 * (s n : ℝ) := by
          have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
          have hj_r : (j : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hj_le_sn
          have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
          push_cast; linarith only [hn_r, hj_r, h2_r]
        have hlog_arg : Real.logb 2 ((n + 2 + j : ℕ) : ℝ) ≤ 2 + Real.logb 2 (s n : ℝ) := by
          have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg_le
          rw [Real.logb_mul (by norm_num) (Nat.cast_pos.mpr hsn_pos).ne', h4] at h1
          exact h1
        -- Bound `(j : ℝ) ≤ max 0 ((p - lam) / (p - 1)) * s n + C_j`.
        have hj_real_ub : (j : ℝ) ≤
            max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) * (s n : ℝ) + C_j := by
          have hj_not_le : ¬ (p * s n + c_p ≤ a) := by
            intro hpa
            have : j = 0 := by simp [j, hpa]
            omega
          have hj_eq : j = (p * s n + c_p - a + (p - 2)) / (p - 1) := by
            simp [j, hj_not_le]
          have hj_mul : (p - 1) * j ≤ p * s n + c_p - a + (p - 2) := by
            rw [hj_eq, mul_comm]
            exact Nat.div_mul_le_self _ _
          have ha_gt : lam * (s n : ℝ) - 1 < (a : ℝ) := by
            have := Nat.lt_floor_add_one (lam * (s n : ℝ))
            linarith only [this]
          have hj_mul_r : ((p : ℝ) - 1) * (j : ℝ) ≤
              ((p : ℝ) - lam) * (s n : ℝ) + ((c_p : ℝ) + (p : ℝ)) := by
            have hle_r : ((p - 1 : ℕ) : ℝ) * (j : ℝ) ≤
                ((p * s n + c_p - a : ℕ) : ℝ) + ((p - 2 : ℕ) : ℝ) := by
              exact_mod_cast hj_mul
            have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
            have hp2_cast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
              simpa using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ p)
            have hsub_cast : ((p * s n + c_p - a : ℕ) : ℝ) =
                (p : ℝ) * (s n : ℝ) + (c_p : ℝ) - (a : ℝ) := by
              have hle : a ≤ p * s n + c_p := by omega
              have := Nat.cast_sub (R := ℝ) hle
              push_cast at this
              exact this
            rw [hp1_cast, hp2_cast, hsub_cast] at hle_r
            linarith only [hle_r, ha_gt]
          have hj_div : (j : ℝ) ≤
              (((p : ℝ) - lam) / ((p : ℝ) - 1)) * (s n : ℝ) + C_j := by
            have h1 : (j : ℝ) * ((p : ℝ) - 1) ≤
                ((((p : ℝ) - lam) / ((p : ℝ) - 1)) * (s n : ℝ) + C_j) * ((p : ℝ) - 1) := by
              have hcancel : ((((p : ℝ) - lam) / ((p : ℝ) - 1)) * (s n : ℝ) + C_j) *
                  ((p : ℝ) - 1) = ((p : ℝ) - lam) * (s n : ℝ) + ((c_p : ℝ) + (p : ℝ)) := by
                dsimp only [C_j]
                have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
                field_simp
              linarith only [hj_mul_r, hcancel]
            exact le_of_mul_le_mul_right h1 hp1_pos
          have hmax_le : (((p : ℝ) - lam) / ((p : ℝ) - 1)) * (s n : ℝ) ≤
              max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) * (s n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
          linarith only [hj_div, hmax_le]
        -- Combine into the final log bound.
        have hbound1 : Real.logb 2 (Fintype.card G : ℝ) ≤
            max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
            14 * (s n : ℝ) + C_j * Real.logb 2 (s n : ℝ) := by
          have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
          have hj_r : (j : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hj_le_sn
          have h1_r : (1 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_pos
          have hn2 : ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 ≤ 2 * (s n : ℝ) + 4 := by
            have h1 : ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 ≤ ((n + 2 : ℕ) : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
            have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := Nat.cast_add n 2
            linarith only [h1, hcast, hn_r]
          have hj9 : (j : ℝ) * Real.logb 2 9 ≤ 4 * (s n : ℝ) := by
            have h1 : (j : ℝ) * Real.logb 2 9 ≤ (j : ℝ) * 4 :=
              mul_le_mul_of_nonneg_left hlog9 (Nat.cast_nonneg j)
            linarith only [h1, hj_r]
          have hprod : (j : ℝ) * Real.logb 2 ((n + 2 + j : ℕ) : ℝ) ≤
              2 * (s n : ℝ) +
              max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) +
              C_j * Real.logb 2 (s n : ℝ) := by
            have h1 : (j : ℝ) * Real.logb 2 ((n + 2 + j : ℕ) : ℝ) ≤
                (j : ℝ) * (2 + Real.logb 2 (s n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_arg (Nat.cast_nonneg j)
            have h2 : (j : ℝ) * Real.logb 2 (s n : ℝ) ≤
                (max 0 (((p : ℝ) - lam) / ((p : ℝ) - 1)) * (s n : ℝ) + C_j) *
                  Real.logb 2 (s n : ℝ) :=
              mul_le_mul_of_nonneg_right hj_real_ub hlog_pos.le
            linarith only [h1, h2, hj_r]
          linarith only [hlog_le, hn2, hj9, hprod, h1_r]
        have hKlog_ge : 40 / ε ≤ (K_log : ℝ) := by
          have h1 : 40 / ε ≤ (Nat.ceil (40 / ε) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (40 / ε) : ℝ) ≤ (K_log : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (40 / ε) ≤ K_log)
          linarith only [h1, h2]
        have hKlog_mul : 40 ≤ ε * Real.logb 2 (s n : ℝ) := by
          have h := (div_le_iff₀ hε).mp (hKlog_ge.trans hlog_ge)
          linarith only [h]
        have hKsn_ge : (2 * C_j + 2) / ε ≤ (K_sn : ℝ) := by
          have h1 : (2 * C_j + 2) / ε ≤ (Nat.ceil ((2 * C_j + 2) / ε) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil ((2 * C_j + 2) / ε) : ℝ) ≤ (K_sn : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil ((2 * C_j + 2) / ε) ≤ K_sn)
          linarith only [h1, h2]
        have hKsn_sn : (K_sn : ℝ) ≤ (s n : ℝ) := by exact_mod_cast (hn_Ksn.trans hsn_ge_n)
        have hKsn_mul : 2 * C_j + 2 ≤ ε * (s n : ℝ) := by
          have h := (div_le_iff₀ hε).mp (hKsn_ge.trans hKsn_sn)
          linarith only [h]
        have hterm1 : 14 * (s n : ℝ) ≤ (ε / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
          have h1 : 14 ≤ (ε / 2) * Real.logb 2 (s n : ℝ) := by linarith only [hKlog_mul]
          have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (s n))
          linarith only [h2]
        have hterm2 : C_j * Real.logb 2 (s n : ℝ) ≤
            (ε / 2) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
          have h1 : C_j ≤ (ε / 2) * (s n : ℝ) := by linarith only [hKsn_mul]
          have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
          linarith only [h2]
        linarith only [hbound1, hterm1, hterm2]

#check exists_lemma3_params
#check theorem2_box_lower
#check theorem2_box_upper
#print axioms exists_lemma3_params
#print axioms theorem2_box_lower
#print axioms theorem2_box_upper

end
end AdaptiveMCSP
