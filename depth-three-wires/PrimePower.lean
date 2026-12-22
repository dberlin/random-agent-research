import Mathlib
import Words
import Numeric
import Local
import Core
import BlockFn
import Degree

/-!
# Proposition 18: prime-power moduli

For a prime power `m = p ^ e` and `d ≥ 1`, circuits of depth at most three over `ZMod m` with
`d`-local input wires compute no nonconstant function of the product of `n` letters of `A₅`
once `n` is large (`prime_power_word`), and do not compute the block function `blockFnN (d+1) N`
once `N` is large (`prime_power_block`).

The proof is the digit-degree argument of the paper (`Degree.lean`).  The input is restricted
to words in which every position holds a letter depending on at most one bit `t i`.  Then every
digit of an input wire is a polynomial of degree at most `d` over `ZMod p` in the bits, and each
of the three layers of gates multiplies the digit degree by `gateK p e` (`circuit_deg`).  For the
word problem the output on the restricted words is the conjunction of the `N_H` bits of a
conjunction word, whose alternating sum is `1`, while a polynomial of degree below `N_H` has
alternating sum `0`.  For the block function the restriction leaves the conjunction of `k`
bits, where `k` is the number of blocks.
-/

namespace DepthThree

open Finset Degree

/-! ### The circuit raises the digit degree by `gateK ^ 3` -/

theorem digDeg_ite {p e k D : ℕ} (c : Prop) [Decidable c] (F : (Fin k → Bool) → ZMod (p ^ e))
    (hF : DigDeg p e k D F) : DigDeg p e k D (fun t => if c then F t else 0) := by
  by_cases hc : c
  · exact hF.congr fun t => by rw [ite_eq_left hc]
  · exact ((digDeg_const 0).mono (Nat.zero_le D)).congr fun t => by rw [ite_eq_right hc]

theorem gateK_pos {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) : 1 ≤ gateK p e := by
  have h1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  have h2 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.out.pos
  have h3 : 1 ≤ e ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold gateK
  have := Nat.mul_le_mul h3 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h1))
  simpa using this

/-- **The digit degree of the output.**  If every input wire, as a function of the bits, has
digit degree at most `D₀`, then the indicator of a nonzero top residue has degree at most
`gateK p e ^ 3 * D₀` over `ZMod p`. -/
theorem circuit_deg {p e k D₀ : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) {Ω : Type}
    (Γ : GCircuit (p ^ e) Ω) (W : (Fin k → Bool) → Ω)
    (hin : ∀ w, DigDeg p e k D₀ (fun t => Γ.iwFn w (W t))) :
    Deg p k (gateK p e ^ 3 * D₀) (fun t => if Γ.topRes (W t) ≠ 0 then 1 else 0) := by
  classical
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
  set K := gateK p e with hKdef
  have hK : 1 ≤ K := gateK_pos he
  have hD1 : D₀ ≤ K * D₀ := Nat.le_mul_of_pos_left _ hK
  -- bottom wires
  have hbw : ∀ w, DigDeg p e k (K * D₀)
      (fun t => Γ.bwFn w (Γ.botRes (W t) (Γ.bwSrc w))) := by
    intro w
    have h := DigDeg.gate (fun (x : Fin Γ.nIW) t =>
      if Γ.iwDst x = Sum.inl (Γ.bwSrc w) then Γ.iwFn x (W t) else 0)
      (fun x => digDeg_ite _ _ (hin x)) (Γ.bwFn w)
    exact h.congr fun t => rfl
  -- middle wires
  have hmw : ∀ w, DigDeg p e k (K * (K * D₀))
      (fun t => Γ.mwFn w (Γ.midRes (W t) (Γ.mwSrc w))) := by
    intro w
    let G : Fin Γ.nIW ⊕ Fin Γ.nBW → (Fin k → Bool) → ZMod (p ^ e) := fun x t =>
      match x with
      | Sum.inl x => if Γ.iwDst x = Sum.inr (Sum.inl (Γ.mwSrc w)) then Γ.iwFn x (W t) else 0
      | Sum.inr x => if Γ.bwDst x = Sum.inl (Γ.mwSrc w) then
          Γ.bwFn x (Γ.botRes (W t) (Γ.bwSrc x)) else 0
    have hG : ∀ x, DigDeg p e k (K * D₀) (G x) := by
      intro x
      rcases x with x | x
      · exact (digDeg_ite _ _ (hin x)).mono hD1
      · exact digDeg_ite _ _ (hbw x)
    have h := DigDeg.gate G hG (Γ.mwFn w)
    refine h.congr fun t => ?_
    rw [Fintype.sum_sum_type]
    rfl
  -- the top gate
  let G : Fin Γ.nIW ⊕ Fin Γ.nBW ⊕ Unit ⊕ Fin Γ.nMW → (Fin k → Bool) → ZMod (p ^ e) :=
    fun x t => match x with
      | Sum.inl x => if Γ.iwDst x = Sum.inr (Sum.inr ()) then Γ.iwFn x (W t) else 0
      | Sum.inr (Sum.inl x) => if Γ.bwDst x = Sum.inr () then
          Γ.bwFn x (Γ.botRes (W t) (Γ.bwSrc x)) else 0
      | Sum.inr (Sum.inr (Sum.inl _)) => Γ.offset
      | Sum.inr (Sum.inr (Sum.inr x)) => Γ.mwFn x (Γ.midRes (W t) (Γ.mwSrc x))
  have hG : ∀ x, DigDeg p e k (K * (K * D₀)) (G x) := by
    intro x
    have hK2 : K * D₀ ≤ K * (K * D₀) := Nat.le_mul_of_pos_left _ hK
    rcases x with x | x | u | x
    · exact (digDeg_ite _ _ (hin x)).mono (hD1.trans hK2)
    · exact (digDeg_ite _ _ (hbw x)).mono hK2
    · exact (digDeg_const _).mono (Nat.zero_le _)
    · exact hmw x
  have h := DigDeg.gate G hG (fun r => if r ≠ 0 then 1 else 0) 0 he
  have e3 : K * (K * (K * D₀)) = K ^ 3 * D₀ := by ring
  rw [e3] at h
  refine h.congr fun t => ?_
  have hsum : (∑ x, G x t) = Γ.topRes (W t) := by
    unfold GCircuit.topRes GCircuit.topLow
    simp only [G, Fintype.sum_sum_type]
    rw [Fintype.sum_unique (fun _ : Unit => Γ.offset)]
    ring
  show digit p 0 (if ∑ s, G s t ≠ 0 then 1 else 0) = _
  rw [hsum]
  unfold digit
  by_cases hr : Γ.topRes (W t) ≠ 0
  · rw [ite_eq_left hr, ite_eq_left hr, ZMod.val_one, pow_zero, Nat.div_one, Nat.cast_one]
  · rw [ite_eq_right hr, ite_eq_right hr, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]

/-! ### Words in which each letter depends on at most one bit -/

/-- The input wires stay low-degree on words in which every position depends on at most one
bit. -/
theorem digDeg_input {p e k d : ℕ} [Fact p.Prime] {ι S : Type}
    (Γ : GCircuit (p ^ e) (ι → S)) (hloc : Γ.Local d) (W : (Fin k → Bool) → ι → S)
    (σ : ι → Option (Fin k))
    (hσ : ∀ q t t', (∀ i, σ q = some i → t i = t' i) → W t q = W t' q) (w : Fin Γ.nIW) :
    DigDeg p e k d (fun t => Γ.iwFn w (W t)) := by
  classical
  obtain ⟨P, hP, hdep⟩ := hloc w
  refine (digDeg_local (P.biUnion (fun q => (σ q).toFinset)) _ (fun t t' htt => ?_)).mono ?_
  · refine hdep _ _ (fun q hq => hσ q t t' (fun i hi => htt i ?_))
    exact mem_biUnion.2 ⟨q, hq, by rw [Option.mem_toFinset, Option.mem_def]; exact hi⟩
  · refine (card_biUnion_le).trans ?_
    calc ∑ q ∈ P, ((σ q).toFinset).card ≤ ∑ _q ∈ P, 1 :=
          sum_le_sum fun q _ => by rw [Option.card_toFinset]; cases σ q <;> simp
      _ = P.card := by simp
      _ ≤ d := hP

/-- A degree below `k` cannot represent `a + b · AND` with `b ≠ 0`; here in the form used:
the indicator equals the conjunction. -/
theorem not_deg_and {p k D : ℕ} [Fact p.Prime] (hD : D < k) :
    ¬ Deg p k D (andF p k) := by
  intro h
  have h1 := alt_eq_zero hD h
  rw [alt_and] at h1
  exact one_ne_zero h1

/-! ### The word problem of `A₅` -/

local notation "A5" => alternatingGroup (Fin 5)

/-- The restricted word: `g`, then the conjunction word with letter `u` at a position reading
bit `i` when `t i`, then the identity. -/
def ppWord {k : ℕ} (n : ℕ) (g : A5) (word : List (A5 × Fin k)) (t : Fin k → Bool)
    (q : Fin n) : A5 :=
  if _hq : q.1 = 0 then g else
    if h : q.1 - 1 < word.length then
      (if t (word[q.1 - 1]'h).2 = true then (word[q.1 - 1]'h).1 else 1)
    else 1

theorem ppWord_prod {k n : ℕ} (g : A5) (word : List (A5 × Fin k)) (hn : 1 + word.length ≤ n)
    (t : Fin k → Bool) :
    (List.ofFn (ppWord n g word t)).prod =
      g * (word.map (fun q => if t q.2 = true then q.1 else 1)).prod := by
  have hl : List.ofFn (ppWord n g word t) =
      g :: (word.map (fun q => if t q.2 = true then q.1 else 1) ++
        List.replicate (n - 1 - word.length) 1) := by
    refine List.ext_getElem (by simp; omega) (fun i h1 h2 => ?_)
    rw [List.getElem_ofFn]
    unfold ppWord
    rcases i with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, List.getElem_cons_succ, add_eq_zero, one_ne_zero,
        and_false, dite_false]
      by_cases hj : j < word.length
      · rw [dite_eq_left hj, List.getElem_append_left (by simpa using hj), List.getElem_map]
      · rw [dite_eq_right hj, List.getElem_append_right (by simpa using hj),
          List.getElem_replicate]
  rw [hl, List.prod_cons, List.prod_append, List.prod_replicate, one_pow, mul_one]

/-- The bit read by a position of `ppWord`. -/
def ppBit {k : ℕ} (n : ℕ) (word : List (A5 × Fin k)) (q : Fin n) : Option (Fin k) :=
  if _hq : q.1 = 0 then none else
    if h : q.1 - 1 < word.length then some (word[q.1 - 1]'h).2 else none

theorem ppWord_dep {k n : ℕ} (g : A5) (word : List (A5 × Fin k)) (q : Fin n)
    (t t' : Fin k → Bool) (h : ∀ i, ppBit n word q = some i → t i = t' i) :
    ppWord n g word t q = ppWord n g word t' q := by
  unfold ppWord
  unfold ppBit at h
  by_cases hq : q.1 = 0
  · simp [hq]
  · simp only [hq, dite_false] at h ⊢
    by_cases hl : q.1 - 1 < word.length
    · simp only [hl, dite_true] at h ⊢
      rw [h _ rfl]
    · simp [hl]

/-- **Proposition 18, word problem.**  For a prime power `p ^ e ≥ 2` and `d ≥ 1` there is `n₁`
such that for `n ≥ n₁` no circuit of depth at most three over `ZMod (p ^ e)` with `d`-local
input wires computes a nonconstant function of the product of `n` letters of `A₅`. -/
theorem prime_power_word (p e : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e) (d : ℕ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ f : A5 → Bool, (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit (p ^ e) (Fin n → A5), Γ.Local d →
        ¬ ∀ w, Γ.out w = f (List.ofFn w).prod := by
  set H := gateK p e ^ 3 * d with hHdef
  refine ⟨1 + pell H * 2 ^ H, fun n hn f hf Γ hloc hΓ => ?_⟩
  obtain ⟨g, c, hc, hg, hgc⟩ := exists_separating goodClass_A5 f hf Γ.negate
  obtain ⟨word, hwlen, -, hword⟩ := exists_conj_word goodClass_A5 H c hc
  have hn' : 1 + word.length ≤ n := by rw [hwlen]; exact hn
  have hdeg := circuit_deg he Γ (ppWord n g word)
    (digDeg_input Γ hloc (ppWord n g word) (ppBit n word) (fun q t t' h => ppWord_dep g word q t t' h))
  refine not_deg_and (p := p) (lt_pell H) (hdeg.congr fun t => ?_)
  have hout := hΓ (ppWord n g word t)
  rw [ppWord_prod g word hn', hword] at hout
  unfold GCircuit.out at hout
  unfold andF
  by_cases hall : ∀ i, t i = true
  · rw [ite_eq_left hall] at hout ⊢
    rw [hgc] at hout
    rw [ite_eq_left (xor_decide_eq_not hout)]
  · rw [ite_eq_right hall, mul_one, hg] at hout
    rw [ite_eq_right hall, ite_eq_right (xor_decide_eq_self hout)]

/-! ### The block function -/

/-- Positions of the variables of the block function lie below `1 + (h + 1) k b`. -/
theorem pos_lt_gen {h k b N : ℕ} (hN : 1 + (h + 1) * (k * b) ≤ N) (v : BVar h k b) :
    v.pos < N := by
  rcases v with ⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨l, i, j⟩
  · simp only [BVar.pos]
    omega
  · simp only [BVar.pos]
    have hj := j.2
    have h1 : (i.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : k * b ≤ (h + 1) * (k * b) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · simp only [BVar.pos]
    have hj := j.2
    have hi := i.2
    have hl := l.2
    have h1 : (l.1 * k + i.1 + 1) * b ≤ (h * k) * b := by
      refine Nat.mul_le_mul_right b ?_
      have : (l.1 + 1) * k ≤ h * k := Nat.mul_le_mul_right k hl
      nlinarith
    have e : (h + 1) * (k * b) = k * b + h * k * b := by ring
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

/-- The restricted input of the block function: column bit `u l i j` is `¬ t i` for `l = 0`,
`j = 0`, it is `1` for `l ≥ 1`, `j = 0`, and all other bits are `0`. -/
def blkY {k : ℕ} (b : ℕ) (t : Fin k → Bool) (q : ℕ) : Bool :=
  if 1 + k * b ≤ q ∧ (q - (1 + k * b)) % b = 0 then
    (if h : (q - (1 + k * b)) / b < k then !t ⟨_, h⟩ else true)
  else false

/-- The bit read by a position of the restricted input. -/
def blkBit (k b : ℕ) (q : ℕ) : Option (Fin k) :=
  if 1 + k * b ≤ q ∧ (q - (1 + k * b)) % b = 0 then
    (if h : (q - (1 + k * b)) / b < k then some ⟨_, h⟩ else none)
  else none

theorem blkY_dep {k b : ℕ} (q : ℕ) (t t' : Fin k → Bool)
    (h : ∀ i, blkBit k b q = some i → t i = t' i) : blkY b t q = blkY b t' q := by
  unfold blkY
  unfold blkBit at h
  split_ifs with h1 h2
  · rw [h _ (by rw [ite_eq_left h1, dite_eq_left h2])]
  · rfl
  · rfl

/-- The values of the restricted input on the variables. -/
def blkVal {h k b : ℕ} (t : Fin k → Bool) : BVar h k b → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (l, i, j)) => if j.1 = 0 then (if l.1 = 0 then !t i else true) else false

theorem blkY_pos {h k b : ℕ} (t : Fin k → Bool) (v : BVar h k b) :
    blkY b t v.pos = blkVal t v := by
  rcases v with ⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨l, i, j⟩
  · show blkY b t 0 = false
    unfold blkY
    rw [ite_eq_right (by omega)]
  · show blkY b t (1 + (i.1 * b + j.1)) = false
    have hj := j.2
    have h1 : (i.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    unfold blkY
    rw [ite_eq_right (by omega)]
  · show blkY b t (1 + k * b + ((l.1 * k + i.1) * b + j.1)) =
      if j.1 = 0 then (if l.1 = 0 then !t i else true) else false
    have hj := j.2
    have e1 : 1 + k * b + ((l.1 * k + i.1) * b + j.1) - (1 + k * b) =
        (l.1 * k + i.1) * b + j.1 := by omega
    have hb : 0 < b := by omega
    have e2 : ((l.1 * k + i.1) * b + j.1) % b = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have e3 : ((l.1 * k + i.1) * b + j.1) / b = l.1 * k + i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hj, zero_add]
    unfold blkY
    simp only [e1, e2, e3]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left ⟨by omega, hj0⟩, ite_eq_left hj0]
      by_cases hl0 : l.1 = 0
      · have hik : l.1 * k + i.1 < k := by rw [hl0, zero_mul, zero_add]; exact i.2
        rw [dite_eq_left hik, ite_eq_left hl0]
        congr 2
        ext
        simp [hl0]
      · have hik : ¬ l.1 * k + i.1 < k := by
          have : k ≤ l.1 * k := Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [dite_eq_right hik, ite_eq_right hl0]
    · rw [ite_eq_right (fun h => hj0 h.2), ite_eq_right hj0]

theorem blockFn_blkVal {h k b : ℕ} (hb : 1 ≤ b) (t : Fin k → Bool) :
    blockFn (h + 1) k b (blkVal t) = decide (∀ i, t i = true) := by
  unfold blockFn
  have hs : blkVal (h := h + 1) (b := b) t (Sum.inl ()) = false := rfl
  rw [hs, Bool.false_xor]
  refine decide_eq_decide.2 (forall_congr' fun i => ?_)
  have hrow : parity (fun j : Fin b => blkVal (h := h + 1) t (Sum.inr (Sum.inl (i, j)))) =
      false := by
    unfold parity
    simp [blkVal]
  have hcolf : (fun j : Fin b => decide (∀ l : Fin (h + 1),
      blkVal t (Sum.inr (Sum.inr (l, i, j))) = true)) =
      fun j => decide (j = ⟨0, hb⟩ ∧ t i = false) := by
    funext j
    refine decide_eq_decide.2 ⟨fun hj => ?_, ?_⟩
    · have h0 := hj 0
      by_cases hj0 : j.1 = 0
      · simp only [blkVal, hj0, ite_true, Fin.val_zero] at h0
        exact ⟨Fin.ext hj0, by simpa using h0⟩
      · simp [blkVal, hj0] at h0
    · rintro ⟨rfl, hti⟩ l
      by_cases hl : l.1 = 0 <;> simp [blkVal, hl, hti]
  rw [hrow, hcolf]
  unfold parity
  by_cases hti : t i = true
  · have hemp : univ.filter (fun j : Fin b => decide (j = ⟨0, hb⟩ ∧ t i = false) = true) = ∅ := by
      refine Finset.filter_false_of_mem fun j _ => ?_
      simp [hti]
    rw [hemp, card_empty]
    simp [hti]
  · have hsing : univ.filter (fun j : Fin b => decide (j = ⟨0, hb⟩ ∧ t i = false) = true) =
        {⟨0, hb⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, decide_eq_true_eq]
      simp [hti]
    rw [hsing, card_singleton]
    simp [hti]

theorem sq_le_two_pow : ∀ n, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

/-- **Proposition 18, block function.**  For a prime power `p ^ e ≥ 2` and every `d` there is
`N₁` such that for `N ≥ N₁` no circuit of depth at most three over `ZMod (p ^ e)` with
`d`-local input wires computes `blockFnN (d + 1) N`. -/
theorem prime_power_block (p e : ℕ) [hp : Fact p.Prime] (he : 1 ≤ e) (d : ℕ) :
    ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ Γ : GCircuit (p ^ e) (Fin N → Bool), Γ.Local d →
      ¬ ∀ y, Γ.out y = blockFnN (d + 1) N y := by
  set Δ := gateK p e ^ 3 * d with hΔ
  set M := max (2 * Δ + 2) (7 * (d + 2) + 8) with hM
  refine ⟨2 ^ M, fun N hN Γ hloc hΓ => ?_⟩
  have hM1 : 2 * Δ + 2 ≤ M := le_max_left _ _
  have hM2 : 7 * (d + 2) + 8 ≤ M := le_max_right _ _
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.clog 2 N := ⟨_, rfl⟩
  have hML : M ≤ L := by
    rw [hLdef]
    have h := Nat.clog_mono_right 2 hN
    rwa [Nat.clog_pow 2 _ (by norm_num)] at h
  have hN2 : 1 < N := lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hN
  have hlt : 2 ^ (L - 1) < N := by
    have h := Nat.pow_pred_clog_lt_self 2 hN2
    rwa [← hLdef, Nat.pred_eq_sub_one] at h
  obtain ⟨k, hkdef⟩ : ∃ k, k = numBlocks N := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = blockLen (d + 1) N := ⟨_, rfl⟩
  have hk16 : k = 4 * ((9 * L + 15) / 16) := by
    rw [hkdef, hLdef]; unfold numBlocks quarterBlocks; ring
  have hkΔ : Δ < k := by rw [hk16]; omega
  have hk_le : k ≤ 3 * L + 4 := by rw [hk16]; omega
  -- `b ≥ 1`
  have hexp : (d + 2) * (3 * L + 4) + 1 ≤ 2 ^ (L - 1) + 1 := by
    have h1 := sq_le_two_pow (L - 1) (by omega)
    have h2 : (d + 2) * (3 * L + 4) ≤ (L - 1) * (L - 1) := by
      have h3 : 7 * (d + 2) + 7 ≤ L - 1 := by omega
      obtain ⟨x, hx⟩ : ∃ x, L = x + 1 := ⟨L - 1, by omega⟩
      rw [hx, Nat.add_sub_cancel] at h3 ⊢
      nlinarith [Nat.mul_le_mul_left x h3]
    rw [sq] at h1
    omega
  have hk0 : 0 < k := by omega
  have hb1 : 1 ≤ b := by
    rw [hbdef]
    unfold blockLen
    rw [← hkdef, Nat.le_div_iff_mul_le (by positivity)]
    have : (d + 1 + 1) * k ≤ (d + 2) * (3 * L + 4) := Nat.mul_le_mul (by omega) hk_le
    omega
  have hfit : 1 + (d + 1 + 1) * (k * b) ≤ N := by
    have h := Nat.div_mul_le_self (N - 1) ((d + 1 + 1) * numBlocks N)
    rw [← hkdef] at h
    have e : (N - 1) / ((d + 1 + 1) * k) = b := by rw [hbdef]; unfold blockLen; rw [hkdef]
    rw [e] at h
    have e2 : (d + 1 + 1) * (k * b) = b * ((d + 1 + 1) * k) := by ring
    omega
  -- the restricted inputs
  let Y : (Fin k → Bool) → Fin N → Bool := fun t q => blkY b t q.1
  have hdeg := circuit_deg he Γ Y (digDeg_input Γ hloc Y (fun q => blkBit k b q.1)
    (fun q t t' h => blkY_dep q.1 t t' h))
  have hval : ∀ t, blockFnN (d + 1) N (Y t) = decide (∀ i, t i = true) := by
    intro t
    unfold blockFnN
    rw [← hkdef, ← hbdef]
    have hfun : (fun v : BVar (d + 1) k b => if hv : v.pos < N then Y t ⟨v.pos, hv⟩ else false) =
        blkVal t := by
      funext v
      rw [dite_eq_left (pos_lt_gen hfit v)]
      exact blkY_pos t v
    rw [hfun, blockFn_blkVal hb1]
  have hz : ∀ t, decide (Γ.topRes (Y t) ≠ 0) = xor Γ.negate (decide (∀ i, t i = true)) := by
    intro t
    have hout := hΓ (Y t)
    rw [hval] at hout
    unfold GCircuit.out at hout
    rw [← hout]
    cases Γ.negate <;> simp
  have hdeg' : Deg p k Δ (andF p k) := by
    cases hneg : Γ.negate
    · refine hdeg.congr fun t => ?_
      have h1 := hz t
      rw [hneg, Bool.false_xor] at h1
      unfold andF
      by_cases hall : ∀ i, t i = true
      · rw [ite_eq_left hall, ite_eq_left (of_decide_eq_true (h1.trans (decide_eq_true hall)))]
      · rw [ite_eq_right hall, ite_eq_right (of_decide_eq_false (h1.trans (decide_eq_false hall)))]
    · refine (((deg_const 1).mono (Nat.zero_le _)).sub hdeg).congr fun t => ?_
      have h1 := hz t
      rw [hneg] at h1
      unfold andF
      by_cases hall : ∀ i, t i = true
      · have h2 : decide (Γ.topRes (Y t) ≠ 0) = false := by rw [h1, decide_eq_true hall]; rfl
        rw [ite_eq_left hall, ite_eq_right (of_decide_eq_false h2), sub_zero]
      · have h2 : decide (Γ.topRes (Y t) ≠ 0) = true := by rw [h1, decide_eq_false hall]; rfl
        rw [ite_eq_right hall, ite_eq_left (of_decide_eq_true h2), sub_self]
  exact not_deg_and hkΔ hdeg'

end DepthThree

#print axioms DepthThree.circuit_deg
#print axioms DepthThree.prime_power_word
#print axioms DepthThree.prime_power_block
