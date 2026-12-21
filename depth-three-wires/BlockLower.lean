import Mathlib
import Rectangle
import BlockFn
import Local
import Kinds
import Restrict

/-!
# The block function needs nearly quadratically many wires at depth three

`block_core` is the finite statement, obtained from `local_core` by restricting the block
function: the switch is set to the negation bit of the circuit, one row bit per block carries the
label, and the column bits are the buffers.  `block_lower` is the asymptotic statement for the
block function on `N` bits.
-/

namespace DepthThree

open Finset

namespace BlockLow

/-! ### The restriction -/

/-- The kind of a variable of the block function. -/
def cls (h k b : ℕ) : BVar h k b → PKind h k b
  | Sum.inl () => PKind.const
  | Sum.inr (Sum.inl (_, j)) => PKind.row j.1
  | Sum.inr (Sum.inr (l, i, j)) => PKind.bit l i j

/-- The restricted input: the switch is `neg`, the row bit in place `r` of block `i` is `x i`,
the other row bits are zero, and the column bits are the buffers `y`. -/
def W (h k b : ℕ) (neg : Bool) (r : ℕ) (x : Fin k → Bool) (y : Fin h → Fin k → Fin b → Bool) :
    BVar h k b → Bool
  | Sum.inl () => neg
  | Sum.inr (Sum.inl (i, j)) => decide (j.1 = r) && x i
  | Sum.inr (Sum.inr (l, i, j)) => y l i j

theorem parity_row {b : ℕ} (r : ℕ) (hr : r < b) (c : Bool) :
    parity (fun j : Fin b => decide (j.1 = r) && c) = c := by
  unfold parity
  cases c
  · simp
  · have e : (univ.filter (fun j : Fin b => (decide (j.1 = r) && true) = true)) = {⟨r, hr⟩} := by
      ext j
      simp [Fin.ext_iff]
    rw [e]
    simp

theorem parity_glabel {h k b : ℕ} (y : Fin h → Fin k → Fin b → Bool) (i : Fin k) :
    parity (fun j : Fin b => decide (∀ l : Fin h, y l i j = true)) =
      glabel (fun _ _ => true) y i := by
  simp only [parity, glabel, decide_eq_true_eq, true_and]

theorem blockFn_W (h k b : ℕ) (neg : Bool) (r : ℕ) (hr : r < b) (x : Fin k → Bool)
    (y : Fin h → Fin k → Fin b → Bool) :
    blockFn h k b (W h k b neg r x y) = xor neg (decide (x = glabel (fun _ _ => true) y)) := by
  show xor neg (decide (∀ i : Fin k, parity (fun j : Fin b => decide (j.1 = r) && x i) =
    parity (fun j : Fin b => decide (∀ l : Fin h, y l i j = true)))) = _
  congr 1
  simp only [parity_row r hr, parity_glabel]
  rw [decide_eq_decide]
  exact funext_iff.symm

/-! ### Counting -/

theorem smallSets_one_le (k a : ℕ) : 1 ≤ smallSets k a := by
  unfold smallSets
  exact Finset.card_pos.2 ⟨∅, by simp⟩

/-- Entropy-type bound on the number of small sets. -/
theorem smallSets_le (lam k a : ℕ) (hl : 1 ≤ lam) :
    lam ^ k * smallSets k a ≤ lam ^ a * (lam + 1) ^ k := by
  unfold smallSets
  have h4 : ∑ S : Finset (Fin k), (1 : ℕ) ^ S.card * lam ^ (Fintype.card (Fin k) - S.card) =
      (1 + lam) ^ Fintype.card (Fin k) := Fintype.sum_pow_mul_eq_add_pow (Fin k) 1 lam
  simp only [Fintype.card_fin, one_pow, one_mul] at h4
  rw [Finset.card_eq_sum_ones, Finset.mul_sum]
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ a), lam ^ k * 1
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ a),
          lam ^ a * lam ^ (k - S.card) := by
        apply Finset.sum_le_sum
        intro S hS
        have hS' : S.card ≤ a := (Finset.mem_filter.mp hS).2
        rw [mul_one, ← pow_add]
        exact Nat.pow_le_pow_right hl (by omega)
    _ ≤ ∑ S : Finset (Fin k), lam ^ a * lam ^ (k - S.card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = lam ^ a * (lam + 1) ^ k := by rw [← Finset.mul_sum, h4, add_comm]

set_option exponentiation.threshold 2000 in
/-- The counting contradiction with threshold `k / 128`. -/
theorem no_small128 (k s X : ℕ) (h1 : 2 ^ k ≤ (s + 1) * X) (hs : 1 ≤ s)
    (h2 : 127 ^ k * s ≤ 127 ^ (k / 128) * 128 ^ k) : 2 ^ (119 * k) ≤ (2 * X) ^ 128 := by
  have hA : 2 ^ k ≤ 2 * X * s := by
    calc 2 ^ k ≤ (s + 1) * X := h1
      _ ≤ (s + s) * X := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * X * s := by ring
  have hB : 254 ^ k ≤ 2 * X * (127 ^ (k / 128) * 128 ^ k) := by
    calc 254 ^ k = 127 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 127 ^ k * (2 * X * s) := Nat.mul_le_mul_left _ hA
      _ = 2 * X * (127 ^ k * s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have e3 : (127 ^ (k / 128)) ^ 128 ≤ 127 ^ k := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC : (254 ^ k) ^ 128 ≤ (2 * X) ^ 128 * (127 ^ k * (128 ^ k) ^ 128) := by
    calc (254 ^ k) ^ 128 ≤ (2 * X * (127 ^ (k / 128) * 128 ^ k)) ^ 128 :=
          Nat.pow_le_pow_left hB 128
      _ = (2 * X) ^ 128 * ((127 ^ (k / 128)) ^ 128 * (128 ^ k) ^ 128) := by
          rw [mul_pow (2 * X), mul_pow (127 ^ (k / 128))]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e3)
  have e254 : (254 ^ k) ^ 128 = 127 ^ k * ((127 ^ 127) ^ k * (2 ^ 128) ^ k) := by
    rw [pow_right_comm, ← mul_pow, ← mul_pow]
    norm_num
  have e128 : (128 ^ k) ^ 128 = (2 ^ 896) ^ k := by
    rw [pow_right_comm]
    norm_num
  have hD : (127 ^ 127) ^ k * (2 ^ 128) ^ k ≤ (2 * X) ^ 128 * (2 ^ 896) ^ k := by
    have h : 127 ^ k * ((127 ^ 127) ^ k * (2 ^ 128) ^ k) ≤
        127 ^ k * ((2 * X) ^ 128 * (2 ^ 896) ^ k) := by
      calc 127 ^ k * ((127 ^ 127) ^ k * (2 ^ 128) ^ k) = (254 ^ k) ^ 128 := e254.symm
        _ ≤ (2 * X) ^ 128 * (127 ^ k * (128 ^ k) ^ 128) := hC
        _ = _ := by rw [e128]; ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have e887 : (2 : ℕ) ^ 887 ≤ 127 ^ 127 := by norm_num
  have hE : (2 ^ 119) ^ k * (2 ^ 896) ^ k ≤ (2 * X) ^ 128 * (2 ^ 896) ^ k := by
    calc (2 ^ 119) ^ k * (2 ^ 896) ^ k = (2 ^ 887) ^ k * (2 ^ 128) ^ k := by
          rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add]
      _ ≤ (127 ^ 127) ^ k * (2 ^ 128) ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e887 k)
      _ ≤ _ := hD
  have hF := Nat.le_of_mul_le_mul_right hE (by positivity)
  rwa [← pow_mul] at hF

/-- A multiple of `⌈log₂ N⌉` is eventually at most `N`. -/
theorem clog_small (K : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, K * Nat.clog 2 N + 2 ≤ N := by
  refine ⟨2 * (2 * K + 2) * K + 2, fun N hN => ?_⟩
  have hN1 : 1 < N := by omega
  have hlt : 2 ^ (Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self 2 hN1
  generalize Nat.clog 2 N = L at hlt ⊢
  by_cases hL : L < 2 * (2 * K + 2)
  · have h1 : K * L ≤ K * (2 * (2 * K + 2)) := Nat.mul_le_mul_left _ hL.le
    have e : K * (2 * (2 * K + 2)) = 2 * (2 * K + 2) * K := by ring
    omega
  · push Not at hL
    obtain ⟨t, ht⟩ : ∃ t, L - 1 = (2 * K + 2) + t := ⟨L - 1 - (2 * K + 2), by omega⟩
    have h1 : 2 * K + 2 ≤ 2 ^ (2 * K + 2) := Nat.lt_two_pow_self.le
    have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    have h3 : (2 * K + 2) * (t + 1) ≤ 2 ^ (L - 1) := by
      rw [ht, pow_add]
      exact Nat.mul_le_mul h1 h2
    have h4 : 2 * K + 2 ≤ t + 1 := by omega
    have h6 : (K + 2) * (2 * K + 2) ≤ (K + 2) * (t + 1) := Nat.mul_le_mul_left _ h4
    have hLe : L = (2 * K + 2) + t + 1 := by omega
    have h5 : K * L + 2 ≤ (2 * K + 2) * (t + 1) := by
      rw [hLe]
      nlinarith [h6]
    omega

/-! ### Positions -/

theorem mul_add_lt {i k j b : ℕ} (hi : i < k) (hj : j < b) : i * b + j < k * b := by
  calc i * b + j < i * b + b := by omega
    _ = (i + 1) * b := by ring
    _ ≤ k * b := Nat.mul_le_mul_right _ hi

theorem mul_add_inj {i i' j j' b : ℕ} (hj : j < b) (hj' : j' < b)
    (h : i * b + j = i' * b + j') : i = i' ∧ j = j' := by
  have hb : 0 < b := by omega
  have h1 : (i * b + j) / b = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hj, zero_add]
  have h2 : (i' * b + j') / b = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hj', zero_add]
  have hi : i = i' := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

theorem pos_injective (h k b : ℕ) : Function.Injective (BVar.pos : BVar h k b → ℕ) := by
  rintro (⟨⟩ | ⟨i, j⟩ | ⟨l, i, j⟩) (⟨⟩ | ⟨i', j'⟩ | ⟨l', i', j'⟩) hv
  · rfl
  · simp only [BVar.pos] at hv
    omega
  · simp only [BVar.pos] at hv
    omega
  · simp only [BVar.pos] at hv
    omega
  · simp only [BVar.pos] at hv
    obtain ⟨h1, h2⟩ := mul_add_inj j.2 j'.2 (by omega : i.1 * b + j.1 = i'.1 * b + j'.1)
    have e1 := Fin.ext h1
    have e2 := Fin.ext h2
    subst e1 e2
    rfl
  · simp only [BVar.pos] at hv
    have := mul_add_lt i.2 j.2
    omega
  · simp only [BVar.pos] at hv
    omega
  · simp only [BVar.pos] at hv
    have := mul_add_lt i'.2 j'.2
    omega
  · simp only [BVar.pos] at hv
    obtain ⟨h1, h2⟩ := mul_add_inj j.2 j'.2
      (by omega : (l.1 * k + i.1) * b + j.1 = (l'.1 * k + i'.1) * b + j'.1)
    obtain ⟨h3, h4⟩ := mul_add_inj i.2 i'.2 h1
    have e1 := Fin.ext h2
    have e2 := Fin.ext h3
    have e3 := Fin.ext h4
    subst e1 e2 e3
    rfl

theorem pos_lt_total (h k b : ℕ) (v : BVar h k b) : v.pos < 1 + (h + 1) * k * b := by
  have e : (h + 1) * k * b = h * k * b + k * b := by ring
  rcases v with ⟨⟩ | ⟨i, j⟩ | ⟨l, i, j⟩
  · simp only [BVar.pos]
    omega
  · simp only [BVar.pos]
    have := mul_add_lt i.2 j.2
    omega
  · simp only [BVar.pos]
    have h1 := mul_add_lt l.2 i.2
    have h2 := mul_add_lt h1 j.2
    omega

theorem xor_cancel {n a c : Bool} (h : xor n a = xor n c) : a = c := by
  cases n <;> cases a <;> cases c <;> simp_all

end BlockLow

/-! ### The finite core -/

/-- Finite core for the block function with `d + 1` parties against circuits of depth at most
three whose input wires read at most `d` bits. -/
theorem block_core {m : ℕ} (hm : 2 ≤ m) {d k b a : ℕ} (hd : 1 ≤ d) (hb : 0 < b)
    (Γ : GCircuit m (BVar (d + 1) k b → Bool)) (hloc : Γ.Local d)
    (hΓ : ∀ y, Γ.out y = blockFn (d + 1) k b y)
    (hnum : ∀ L, b * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + k) + d * L ≤ (a + 1) * b) :
    2 ^ k ≤ (smallSets k a + 1) * (Nat.clog 2 m * (m * Γ.nMW + 2)) := by
  refine local_core hm Γ hd hb hloc (BlockLow.cls (d + 1) k b)
    (BlockLow.W (d + 1) k b Γ.negate) ?_ ?_ ?_ ?_ ?_ hnum
  · intro p hp r x y x' y'
    rcases p with ⟨⟩ | ⟨i, j⟩ | ⟨l, i, j⟩
    · rfl
    · simp [BlockLow.cls] at hp
    · simp [BlockLow.cls] at hp
  · intro p τ hp r x y y'
    rcases p with ⟨⟩ | ⟨i, j⟩ | ⟨l, i, j⟩
    · rfl
    · rfl
    · simp [BlockLow.cls] at hp
  · intro p τ hp r hτ x y x' y'
    rcases p with ⟨⟩ | ⟨i, j⟩ | ⟨l, i, j⟩
    · rfl
    · simp only [BlockLow.cls, PKind.row.injEq] at hp
      have hne : ¬ j.1 = r := by rw [hp]; exact hτ
      simp [BlockLow.W, hne]
    · simp [BlockLow.cls] at hp
  · intro p l i j hp r x y x' y' hy
    rcases p with ⟨⟩ | ⟨i', j'⟩ | ⟨l', i', j'⟩
    · simp [BlockLow.cls] at hp
    · simp [BlockLow.cls] at hp
    · simp only [BlockLow.cls, PKind.bit.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      exact hy
  · intro r hr x y
    have hout := hΓ (BlockLow.W (d + 1) k b Γ.negate r x y)
    rw [BlockLow.blockFn_W _ _ _ _ r hr] at hout
    unfold GCircuit.out at hout
    exact decide_eq_decide.1 (BlockLow.xor_cancel hout)

/-! ### The block function on `N` bits -/

-- The proof handles powers with exponents up to 1071 symbolically; the option only silences a
-- warning of the unifier about not evaluating them.
set_option exponentiation.threshold 2000 in
/-- The natural-number form of the bound. -/
theorem block_lower_nat {m : ℕ} (hm : 2 ≤ m) {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN2 : 2 ≤ N)
    (hNm : (6 * m) ^ 11 ≤ N) (hbig : 256 * 4 ^ d ≤ blockLen (d + 1) N)
    (Γ : GCircuit m (Fin N → Bool)) (hloc : Γ.Local d)
    (hΓ : ∀ y, Γ.out y = blockFnN (d + 1) N y) :
    blockLen (d + 1) N ^ 2 * numBlocks N <
      256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d * Γ.wires := by
  classical
  by_contra hcon
  push Not at hcon
  have h4d : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hb : 0 < blockLen (d + 1) N := by omega
  have hfit : (d + 1 + 1) * numBlocks N * blockLen (d + 1) N ≤ N - 1 := by
    unfold blockLen
    exact Nat.mul_div_le _ _
  have hk4 : 9 * Nat.clog 2 N ≤ 4 * numBlocks N := by
    unfold numBlocks quarterBlocks
    omega
  have hNL : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  generalize hkdef : numBlocks N = k at hcon hfit hk4
  generalize hbdef : blockLen (d + 1) N = b at hcon hfit hb hbig
  have hpos : ∀ v : BVar (d + 1) k b, v.pos < N := by
    intro v
    have := BlockLow.pos_lt_total (d + 1) k b v
    omega
  -- pull the circuit back to the structured variables
  let emb : BVar (d + 1) k b → Fin N := fun v => ⟨v.pos, hpos v⟩
  have hinj : Function.Injective emb := by
    intro v v' hvv
    exact BlockLow.pos_injective _ _ _ (congrArg Fin.val hvv)
  let Φ : (BVar (d + 1) k b → Bool) → Fin N → Bool :=
    fun val => Function.extend emb val (fun _ => false)
  have hΦ : ∀ val v, Φ val (emb v) = val v := fun val v => hinj.extend_apply val _ v
  have hloc' : (Γ.comap Φ).Local d := by
    refine GCircuit.comap_local_of Γ hloc Φ
      (fun p => if h : ∃ v, emb v = p then some (Classical.choose h) else none) ?_
    intro p w w' hww
    show Function.extend emb w (fun _ => false) p = Function.extend emb w' (fun _ => false) p
    unfold Function.extend
    by_cases hex : ∃ v, emb v = p
    · rw [dite_eq_left hex, dite_eq_left hex]
      exact hww _ (dite_eq_left hex)
    · rw [dite_eq_right hex, dite_eq_right hex]
  have hΓ' : ∀ y, (Γ.comap Φ).out y = blockFn (d + 1) k b y := by
    intro y
    rw [GCircuit.comap_out, hΓ]
    unfold blockFnN
    rw [hkdef, hbdef]
    congr 1
    funext v
    rw [dite_eq_left (hpos v)]
    exact hΦ y v
  -- the numerical condition of the core
  have hW : Γ.nIW ≤ Γ.wires := by unfold GCircuit.wires; omega
  have hMW : Γ.nMW ≤ Γ.wires := by unfold GCircuit.wires; omega
  have hcore := block_core hm hd hb (Γ.comap Φ) hloc' hΓ' (a := k / 128) (by
    intro L₀ hL₀
    have hL₀' : b * L₀ ≤ d * Γ.wires := hL₀.trans (Nat.mul_le_mul_left _ hW)
    have hpp : 2 ^ d * (2 ^ d - 1) ≤ 4 ^ d := by
      calc 2 ^ d * (2 ^ d - 1) ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 4 ^ d := by rw [← mul_pow]; norm_num
    have s1 : 2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L₀) + k) + d * L₀ ≤
        4 ^ d * (Nat.clog 2 m * ((d + 1) * L₀) + k) + 4 ^ d * (d * L₀) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hpp) (Nat.le_mul_of_pos_left _ h4d)
    have s2 : 4 ^ d * (Nat.clog 2 m * ((d + 1) * L₀) + k) + 4 ^ d * (d * L₀) =
        4 ^ d * (Nat.clog 2 m * (d + 1) + d) * L₀ + 4 ^ d * k := by ring
    have s3 : 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d) * L₀) ≤ b * k := by
      have h : b * (256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d) * L₀)) ≤ b * (b * k) := by
        calc b * (256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d) * L₀))
            = 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * (b * L₀) := by ring
          _ ≤ 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * (d * Γ.wires) :=
              Nat.mul_le_mul_left _ hL₀'
          _ = 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d * Γ.wires := by ring
          _ ≤ b ^ 2 * k := hcon
          _ = b * (b * k) := by ring
      exact Nat.le_of_mul_le_mul_left h hb
    have s4 : 256 * (4 ^ d * k) ≤ b * k := by
      calc 256 * (4 ^ d * k) = (256 * 4 ^ d) * k := by ring
        _ ≤ b * k := Nat.mul_le_mul_right _ hbig
    have s5 : b * k ≤ 128 * ((k / 128 + 1) * b) := by
      have h : k ≤ 128 * (k / 128 + 1) := by omega
      calc b * k ≤ b * (128 * (k / 128 + 1)) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    rw [s2] at s1
    omega)
  have hsm := BlockLow.no_small128 k _ _ hcore (BlockLow.smallSets_one_le _ _)
    (BlockLow.smallSets_le 127 k (k / 128) (by norm_num))
  -- the contradiction
  have hℓm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hN0 : 0 < N := by omega
  have hbN : b ≤ N := by
    have h1 : b ≤ (d + 1 + 1) * k * b := by
      by_cases hk0 : k = 0
      · subst hk0
        exfalso
        have : Nat.clog 2 N = 0 := by omega
        have h2 := Nat.clog_pos (b := 2) (by norm_num) (by omega : 1 < N)
        omega
      · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hk0))
    omega
  have hbkN : b * k ≤ N := by
    have h1 : b * k ≤ (d + 1 + 1) * k * b := by
      calc b * k = 1 * (k * b) := by ring
        _ ≤ (d + 1 + 1) * (k * b) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    omega
  have hb2k : b ^ 2 * k ≤ N ^ 2 := by
    calc b ^ 2 * k = b * (b * k) := by ring
      _ ≤ N * N := Nat.mul_le_mul hbN hbkN
      _ = N ^ 2 := by ring
  have hℓ' : Nat.clog 2 m ≤ 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d := by
    calc Nat.clog 2 m ≤ Nat.clog 2 m * (d + 1) + d :=
          Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (by omega))
      _ = 1 * (1 * (Nat.clog 2 m * (d + 1) + d)) * 1 := by ring
      _ ≤ 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul_right _ h4d)) hd
  have hℓW : Nat.clog 2 m * Γ.nMW ≤ N ^ 2 :=
    (Nat.mul_le_mul hℓ' hMW).trans (hcon.trans hb2k)
  have hN2' : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN0
  have hX : 2 * (Nat.clog 2 m * (m * (Γ.comap Φ).nMW + 2)) ≤ 6 * m * N ^ 2 := by
    have e1 : (Γ.comap Φ).nMW = Γ.nMW := rfl
    rw [e1]
    have h1 : m * (Nat.clog 2 m * Γ.nMW) ≤ m * N ^ 2 := Nat.mul_le_mul_left _ hℓW
    have h2 : 2 * Nat.clog 2 m ≤ 2 * m * N ^ 2 := by
      calc 2 * Nat.clog 2 m ≤ 2 * m * 1 := by omega
        _ ≤ 2 * m * N ^ 2 := Nat.mul_le_mul_left _ hN2'
    calc 2 * (Nat.clog 2 m * (m * Γ.nMW + 2))
        = 2 * (m * (Nat.clog 2 m * Γ.nMW)) + 2 * (2 * Nat.clog 2 m) := by ring
      _ ≤ 2 * (m * N ^ 2) + 2 * (2 * m * N ^ 2) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = 6 * m * N ^ 2 := by ring
  have hup : N ^ 1071 ≤ (6 * m) ^ 512 * N ^ 1024 := by
    calc N ^ 1071 ≤ (2 ^ Nat.clog 2 N) ^ 1071 := Nat.pow_le_pow_left hNL _
      _ = 2 ^ (119 * (9 * Nat.clog 2 N)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (119 * (4 * k)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk4)
      _ = (2 ^ (119 * k)) ^ 4 := by rw [← pow_mul]; congr 1; ring
      _ ≤ ((2 * (Nat.clog 2 m * (m * (Γ.comap Φ).nMW + 2))) ^ 128) ^ 4 :=
          Nat.pow_le_pow_left hsm 4
      _ = (2 * (Nat.clog 2 m * (m * (Γ.comap Φ).nMW + 2))) ^ 512 := by rw [← pow_mul]
      _ ≤ (6 * m * N ^ 2) ^ 512 := Nat.pow_le_pow_left hX 512
      _ = (6 * m) ^ 512 * N ^ 1024 := by rw [mul_pow, ← pow_mul]
  have a1 : ((6 * m) ^ 11) ^ 47 ≤ N ^ 47 := Nat.pow_le_pow_left hNm 47
  have a2 : (6 * m) ^ 512 * 2 ≤ ((6 * m) ^ 11) ^ 47 := by
    rw [← pow_mul]
    calc (6 * m) ^ 512 * 2 ≤ (6 * m) ^ 512 * (6 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = (6 * m) ^ 513 := (pow_succ _ _).symm
      _ ≤ (6 * m) ^ (11 * 47) := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a3 : N ^ 1024 * ((6 * m) ^ 512 * 2) ≤ N ^ 1071 := by
    calc N ^ 1024 * ((6 * m) ^ 512 * 2) ≤ N ^ 1024 * N ^ 47 :=
          Nat.mul_le_mul_left _ (a2.trans a1)
      _ = N ^ 1071 := by rw [← pow_add]
  have a4 : 0 < (6 * m) ^ 512 * N ^ 1024 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hN0)
  have a5 : ∀ A B : ℕ, A * (B * 2) = 2 * (B * A) := fun A B => by ring
  rw [a5] at a3
  have a6 := a3.trans hup
  generalize (6 * m) ^ 512 * N ^ 1024 = P at a4 a6
  omega

/-- The block function on `N` bits needs `Ω(N² / log N)` wires at depth three, even when every
input wire carries an arbitrary function of `d` bits.  The constant is
`c = 1 / (48 (d + 2)² ℓ')` with `ℓ' = 256 · 4 ^ d · (⌈log₂ m⌉ (d + 1) + d) · d`. -/
theorem block_lower (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Γ : GCircuit m (Fin N → Bool), Γ.Local d →
      (∀ y, Γ.out y = blockFnN (d + 1) N y) →
        c * (N : ℝ) ^ 2 / Real.logb 2 N ≤ (Γ.wires : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := BlockLow.clog_small (6 * (256 * 4 ^ d) * (d + 2))
  have h4d : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hℓ : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  have hℓ'pos : 0 < 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d := by positivity
  refine ⟨1 / (48 * ((d : ℝ) + 2) ^ 2 *
    ((256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d : ℕ) : ℝ)), by positivity,
    max N₁ (max ((6 * m) ^ 11) 2), ?_⟩
  intro N hN Γ hloc hΓ
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNm : (6 * m) ^ 11 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hbigN := hN₁ N hNN₁
  have hL1 : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
  have hlt : 2 ^ (Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hk6 : numBlocks N ≤ 6 * Nat.clog 2 N := by
    unfold numBlocks quarterBlocks
    omega
  have hk1 : 1 ≤ numBlocks N := by
    unfold numBlocks quarterBlocks
    omega
  -- the block length is large
  have hD : (d + 1 + 1) * numBlocks N ≤ 6 * (d + 2) * Nat.clog 2 N := by
    calc (d + 1 + 1) * numBlocks N ≤ (d + 2) * (6 * Nat.clog 2 N) := Nat.mul_le_mul_left _ hk6
      _ = _ := by ring
  have hDpos : 0 < (d + 1 + 1) * numBlocks N := Nat.mul_pos (by omega) hk1
  have hbig : 256 * 4 ^ d ≤ blockLen (d + 1) N := by
    unfold blockLen
    rw [Nat.le_div_iff_mul_le hDpos]
    have h1 : 256 * 4 ^ d * ((d + 1 + 1) * numBlocks N) ≤
        256 * 4 ^ d * (6 * (d + 2) * Nat.clog 2 N) := Nat.mul_le_mul_left _ hD
    have e : 256 * 4 ^ d * (6 * (d + 2) * Nat.clog 2 N) =
        6 * (256 * 4 ^ d) * (d + 2) * Nat.clog 2 N := by ring
    omega
  have hNle : N ≤ 2 * ((d + 1 + 1) * numBlocks N * blockLen (d + 1) N) := by
    show N ≤ 2 * ((d + 1 + 1) * numBlocks N * ((N - 1) / ((d + 1 + 1) * numBlocks N)))
    have h1 := Nat.div_add_mod (N - 1) ((d + 1 + 1) * numBlocks N)
    have h2 := Nat.mod_lt (N - 1) hDpos
    have h4 : 2 * (6 * (d + 2) * Nat.clog 2 N) ≤
        6 * (256 * 4 ^ d) * (d + 2) * Nat.clog 2 N := by
      calc 2 * (6 * (d + 2) * Nat.clog 2 N) = 6 * 2 * (d + 2) * Nat.clog 2 N := by ring
        _ ≤ 6 * (256 * 4 ^ d) * (d + 2) * Nat.clog 2 N :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    generalize (N - 1) / ((d + 1 + 1) * numBlocks N) = bq at h1 ⊢
    generalize (N - 1) % ((d + 1 + 1) * numBlocks N) = rm at h1 h2
    generalize 6 * (256 * 4 ^ d) * (d + 2) * Nat.clog 2 N = Y at hbigN h4
    generalize 6 * (d + 2) * Nat.clog 2 N = X at hD h4
    generalize (d + 1 + 1) * numBlocks N = D at h1 h2 hD ⊢
    generalize D * bq = Db at h1 ⊢
    omega
  have hnat := block_lower_nat hm hd hN2 hNm hbig Γ hloc hΓ
  -- real estimates
  generalize hkdef : numBlocks N = k at hk6 hk1 hNle hnat
  generalize hbdef : blockLen (d + 1) N = b at hNle hnat
  generalize hℓ'def : 256 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d = ℓ' at hℓ'pos hnat ⊢
  have hNsq : N ^ 2 ≤ 4 * (d + 2) ^ 2 * k * (ℓ' * Γ.wires) := by
    calc N ^ 2 ≤ (2 * ((d + 1 + 1) * k * b)) ^ 2 := Nat.pow_le_pow_left hNle 2
      _ = 4 * (d + 2) ^ 2 * k * (b ^ 2 * k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hnat.le
  have hNsqR : (N : ℝ) ^ 2 ≤ 4 * ((d : ℝ) + 2) ^ 2 * k * ((ℓ' : ℝ) * Γ.wires) := by
    exact_mod_cast hNsq
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog1 : 1 ≤ Real.logb 2 N := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hN2 : (2 : ℝ) ≤ N)
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hlogL : ((Nat.clog 2 N : ℕ) : ℝ) - 1 < Real.logb 2 N := by
    have h1 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hlt
    have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hL1] at h2
    simpa using h2
  have hkR : (k : ℝ) ≤ 12 * Real.logb 2 N := by
    have h1 : (k : ℝ) ≤ 6 * (Nat.clog 2 N : ℕ) := by exact_mod_cast hk6
    linarith
  have hlog0 : 0 < Real.logb 2 N := by linarith
  have hℓ'R : (0 : ℝ) < ℓ' := by exact_mod_cast hℓ'pos
  have hW0 : (0 : ℝ) ≤ Γ.wires := Nat.cast_nonneg _
  rw [div_le_iff₀ hlog0, one_div, inv_mul_le_iff₀ (by positivity)]
  calc (N : ℝ) ^ 2 ≤ 4 * ((d : ℝ) + 2) ^ 2 * k * ((ℓ' : ℝ) * Γ.wires) := hNsqR
    _ ≤ 4 * ((d : ℝ) + 2) ^ 2 * (12 * Real.logb 2 N) * ((ℓ' : ℝ) * Γ.wires) := by
        gcongr
    _ = _ := by ring

end DepthThree

#print axioms DepthThree.block_core
#print axioms DepthThree.block_lower
