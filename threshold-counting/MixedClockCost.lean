module

public import MixedClockRec

@[expose] public section

/-!
# Bit cost of the instrumented recursion of Theorem 6

`cmSel_cost`: if `T` dominates the parameters of a node (the invariant
`32 (n+1)^2 (h+1) ⌈1/ρ⌉ ≤ T` of Theorem 3, and the sizes of the stored tests, of the root
evaluation and of the probabilities), then the instrumented selection with fuel `f` costs at
most `T^((KM + KO · c) (2^(f+1) - 1))`, `c` the exponent of the mean algorithm. Every child node
satisfies the invariant with `T^2` (as in `ccompress_cost_aux`).
-/


namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

variable {I J M R0 : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype M] [DecidableEq M]

omit [Fintype I] [DecidableEq I] in
lemma supWeight_fits {p : I → ℚ} {pB : ℕ} (hpB : ∀ i, scalarBits (p i) ≤ pB) (i : I)
    (a : Sup p i) : Fits (supWeight p i a) (pB + 1) := by
  unfold supWeight bitLaw
  split
  · exact (Fits.ofBits (hpB i)).mono (Nat.le_succ _)
  · simpa using Fits.one.sub (Fits.ofBits (hpB i))

omit [Fintype I] [DecidableEq I] in
lemma letters_length {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : I) :
    (letters hp i).items.length ≤ 2 := by
  rw [Roster.length]
  exact (Fintype.card_subtype_le _).trans (by simp)

lemma ceil_half_le {γ : ℚ} (hg : 0 < γ) : ⌈1 / (γ / 2)⌉₊ ≤ 2 * ⌈1 / γ⌉₊ := by
  rw [Nat.ceil_le]
  push_cast
  have := Nat.le_ceil (1 / γ)
  have e : 1 / (γ / 2) = 2 * (1 / γ) := by field_simp
  rw [e]; linarith

lemma node_base (n0 : ℕ) {T : ℕ} {ρ : ℚ} (hp : 0 < ρ) {h : ℕ}
    (hT : 32 * (n0 + 1)^2 * (h + 1) * ⌈1/ρ⌉₊ ≤ T) :
    32 ≤ T ∧ n0 ≤ T ∧ h ≤ T ∧ ⌈1/ρ⌉₊ ≤ T ∧ count n0 h ρ ≤ T^2 := by
  have hc : 1 ≤ ⌈1/ρ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h1 : 1 ≤ (n0 + 1)^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : n0 + 1 ≤ (n0 + 1)^2 := by nlinarith
  have a1 : 32 * (n0 + 1)^2 ≤ 32 * (n0 + 1)^2 * (h+1) := Nat.le_mul_of_pos_right _ (by omega)
  have a2 : 32 * (n0 + 1)^2 * (h+1) ≤ 32 * (n0 + 1)^2 * (h+1) * ⌈1/ρ⌉₊ :=
    Nat.le_mul_of_pos_right _ hc
  have a3 : h + 1 ≤ 32 * (n0 + 1)^2 * (h+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have a5 : ⌈1/ρ⌉₊ ≤ 32 * (n0 + 1)^2 * (h+1) * ⌈1/ρ⌉₊ :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have a4 : 2 * (n0 + 1) * (h+1) * ⌈1/ρ⌉₊ ≤ 32 * (n0 + 1)^2 * (h+1) * ⌈1/ρ⌉₊ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  exact (count_le hp le_rfl).trans (Nat.pow_le_pow_left (a4.trans hT) 2)

/-- The child node (one test, accuracy `budget/2`) satisfies the invariant with `T^2`. -/
lemma child_inv (n0 : ℕ) {T h : ℕ} {ρ : ℚ} (hp : 0 < ρ) (hh : 0 < h)
    (hT : 32 * (n0 + 1)^2 * (h + 1) * ⌈1/ρ⌉₊ ≤ T) :
    32 * (n0 + 1)^2 * (1 + 1) * ⌈1 / (ProductPanel.budget n0 h ρ / 2)⌉₊ ≤ T^2 := by
  have hg : 0 < ProductPanel.budget n0 h ρ := budget_pos hh hp
  have b1 := ceil_half_le hg
  have b2 := budget_inv (n := n0) (n' := n0) (h := h) hp le_rfl
  calc 32 * (n0 + 1)^2 * (1 + 1) * ⌈1 / (ProductPanel.budget n0 h ρ / 2)⌉₊
      ≤ 32 * (n0 + 1)^2 * (1 + 1) * (2 * (16 * h * (n0 + 1)^2 * ⌈1/ρ⌉₊^2)) :=
        Nat.mul_le_mul_left _ (b1.trans (Nat.mul_le_mul_left _ b2))
    _ = (32 * (n0 + 1)^2 * ⌈1/ρ⌉₊)^2 * (2 * h) := by ring
    _ ≤ (32 * (n0 + 1)^2 * ⌈1/ρ⌉₊)^2 * (h + 1)^2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = (32 * (n0 + 1)^2 * (h + 1) * ⌈1/ρ⌉₊)^2 := by ring
    _ ≤ T^2 := Nat.pow_le_pow_left hT 2

lemma le_sq_of {x T : ℕ} (hT : 16 ≤ T) (hx : x ≤ 16 * T) : x ≤ T^2 := by
  have : 16 * T ≤ T * T := Nat.mul_le_mul_right _ hT
  rw [sq]; omega

lemma final_arith2 {T x y Ec A B C P : ℕ} (hT : 2 ≤ T) (hB : B ≤ 2 * P) (hA : A ≤ C)
    (hx : x ≤ T^A) (hy : y ≤ T^C * (Ec + 1)) (hE : Ec ≤ T^(2*P) + T^B) :
    x + y ≤ T^(2 * P + C + 3) := by
  have h1T : 1 ≤ T := by omega
  have hBP : T^B ≤ T^(2*P) := Nat.pow_le_pow_right h1T hB
  have h1 : 1 ≤ T^(2*P) := Nat.one_le_pow _ _ h1T
  have h4 : 4 ≤ T^2 := (by decide : 4 = 2^2) ▸ Nat.pow_le_pow_left hT 2
  have hE1 : Ec + 1 ≤ T^2 * T^(2*P) := by nlinarith
  have hy' : y ≤ T^C * (T^2 * T^(2*P)) := hy.trans (Nat.mul_le_mul_left _ hE1)
  have hC1 : 1 ≤ T^2 * T^(2*P) := by nlinarith
  have hx' : x ≤ T^C * (T^2 * T^(2*P)) :=
    hx.trans ((Nat.pow_le_pow_right h1T hA).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have e : T^(2 * P + C + 3) = T^C * (T^2 * T^(2*P)) * T := by
    rw [show 2 * P + C + 3 = C + (2 + 2 * P) + 1 by omega, pow_add, pow_add, pow_add, pow_one]
  rw [e]
  calc x + y ≤ T^C * (T^2 * T^(2*P)) * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hT

end ThresholdCounting.Mixed

namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel
variable {I J M R0 : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype M] [DecidableEq M]

/-- Size bound of the terminal requests at a node. -/
abbrev reqB (N nj nm len e e0 pB rbg : ℕ) : ℕ :=
  2 + N + N * pB + (nm + 1) * (N * Request.indexBits N +
    2 * (tcX nj nm (2 * len) (e + 1) e0 + (e + 1) + 2 + 1) + 1) + 2 * (rbg + 1 + 1)

lemma indexBits_le (N : ℕ) : Request.indexBits N ≤ N + 1 := by
  unfold Request.indexBits
  have := Nat.log_le_self 2 N
  omega

abbrev KM : ℕ := 500
abbrev KO : ℕ := 400

section bounds
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

lemma bound_zero {T N h nj nm len e e0 c0 pB rb k m Ob : ℕ} (h2T : 2 ≤ T) (hOb : 1 ≤ Ob)
    (a0 : N ≤ T) (a1 : nj ≤ T) (a2 : nm ≤ T) (a3 : len ≤ T)
    (a4 : e ≤ T) (a5 : e0 ≤ T) (a6 : m ≤ T^2) (a7 : k ≤ T^2) (a8 : h ≤ T) (a9 : c0 ≤ T)
    (a10 : pB ≤ T) (a11 : rb ≤ T) :
    gloopB N 2 h m (pB + 1) (Ob + 2 * k + 1) (tchildB N nm len e)
      (termB N nj nm (2 * len) (e + 1) c0 e0 (2 * rb + 2 * N + h + 6) Ob k) ≤ T^400 * Ob^20 := by
  have : Fact (2 ≤ T) := ⟨h2T⟩
  have : Fact (1 ≤ Ob) := ⟨hOb⟩
  have : Pw T Ob N 1 0 := ⟨by simpa using a0⟩
  have : Pw T Ob nj 1 0 := ⟨by simpa using a1⟩
  have : Pw T Ob nm 1 0 := ⟨by simpa using a2⟩
  have : Pw T Ob len 1 0 := ⟨by simpa using a3⟩
  have : Pw T Ob e 1 0 := ⟨by simpa using a4⟩
  have : Pw T Ob e0 1 0 := ⟨by simpa using a5⟩
  have : Pw T Ob m 2 0 := ⟨by simpa using a6⟩
  have : Pw T Ob k 2 0 := ⟨by simpa using a7⟩
  have : Pw T Ob h 1 0 := ⟨by simpa using a8⟩
  have : Pw T Ob c0 1 0 := ⟨by simpa using a9⟩
  have : Pw T Ob pB 1 0 := ⟨by simpa using a10⟩
  have : Pw T Ob rb 1 0 := ⟨by simpa using a11⟩
  have : Pw T Ob Ob 0 1 := ⟨by simp⟩
  exact Pw.bound T Ob _ h2T hOb (by decide) (by decide)

lemma bound_req {T N h nj nm len e e0 pB rb c : ℕ} (h2T : 2 ≤ T)
    (a0 : N + 1 ≤ T) (a1 : nj ≤ T) (a2 : nm ≤ T) (a3 : len ≤ T)
    (a4 : e ≤ T) (a5 : e0 ≤ T) (a8 : h ≤ T) (a10 : pB ≤ T) (a11 : rb ≤ T) (a12 : c ≤ T) :
    reqB N nj nm len e e0 pB (2 * rb + 2 * N + h + 6) + 2 * (16 * h * (N + 1)^2 * c^2) ≤
      T^20 := by
  have hi : Request.indexBits N ≤ T := (indexBits_le N).trans a0
  have : Fact (2 ≤ T) := ⟨h2T⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 N 1 0 := ⟨by simpa using (Nat.le_succ N).trans a0⟩
  have : Pw T 1 (Request.indexBits N) 1 0 := ⟨by simpa using hi⟩
  have : Pw T 1 nj 1 0 := ⟨by simpa using a1⟩
  have : Pw T 1 nm 1 0 := ⟨by simpa using a2⟩
  have : Pw T 1 len 1 0 := ⟨by simpa using a3⟩
  have : Pw T 1 e 1 0 := ⟨by simpa using a4⟩
  have : Pw T 1 e0 1 0 := ⟨by simpa using a5⟩
  have : Pw T 1 h 1 0 := ⟨by simpa using a8⟩
  have : Pw T 1 pB 1 0 := ⟨by simpa using a10⟩
  have : Pw T 1 rb 1 0 := ⟨by simpa using a11⟩
  have : Pw T 1 c 1 0 := ⟨by simpa using a12⟩
  exact Pw.bound1 T _ h2T (by decide)

lemma bound_succ {T N h nj nm len e e0 c0 pB rb m m' k' Ec : ℕ} (h2T : 2 ≤ T)
    (a0 : N ≤ T) (a1 : nj ≤ T) (a2 : nm ≤ T) (a3 : len ≤ T)
    (a4 : e ≤ T) (a5 : e0 ≤ T) (a6 : m ≤ T^2) (a7 : k' ≤ T^2) (a8 : h ≤ T) (a9 : c0 ≤ T)
    (a10 : pB ≤ T) (a11 : rb ≤ T) (a12 : m' ≤ T^4) :
    gloopB N 2 h m (pB + 1) (empS nj nm (2 * len) (e + 1) e0 m' k') (tchildB N nm len e) Ec
      ≤ T^400 * (Ec + 1)^1 ∧
    empB N nj nm (2 * len) (e + 1) c0 e0 (2 * rb + 2 * N + h + 6) m' k' ≤ T^400 := by
  have : Fact (2 ≤ T) := ⟨h2T⟩
  have : Fact (1 ≤ Ec + 1) := ⟨by omega⟩
  have : Pw T (Ec+1) N 1 0 := ⟨by simpa using a0⟩
  have : Pw T (Ec+1) nj 1 0 := ⟨by simpa using a1⟩
  have : Pw T (Ec+1) nm 1 0 := ⟨by simpa using a2⟩
  have : Pw T (Ec+1) len 1 0 := ⟨by simpa using a3⟩
  have : Pw T (Ec+1) e 1 0 := ⟨by simpa using a4⟩
  have : Pw T (Ec+1) e0 1 0 := ⟨by simpa using a5⟩
  have : Pw T (Ec+1) m 2 0 := ⟨by simpa using a6⟩
  have : Pw T (Ec+1) k' 2 0 := ⟨by simpa using a7⟩
  have : Pw T (Ec+1) h 1 0 := ⟨by simpa using a8⟩
  have : Pw T (Ec+1) c0 1 0 := ⟨by simpa using a9⟩
  have : Pw T (Ec+1) pB 1 0 := ⟨by simpa using a10⟩
  have : Pw T (Ec+1) rb 1 0 := ⟨by simpa using a11⟩
  have : Pw T (Ec+1) m' 4 0 := ⟨by simpa using a12⟩
  have : Pw T (Ec+1) Ec 0 1 := ⟨by simp⟩
  constructor
  · exact Pw.bound T (Ec+1) _ h2T (by omega) (by decide) (by decide)
  · have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw T 1 N 1 0 := ⟨by simpa using a0⟩
    have : Pw T 1 nj 1 0 := ⟨by simpa using a1⟩
    have : Pw T 1 nm 1 0 := ⟨by simpa using a2⟩
    have : Pw T 1 len 1 0 := ⟨by simpa using a3⟩
    have : Pw T 1 e 1 0 := ⟨by simpa using a4⟩
    have : Pw T 1 e0 1 0 := ⟨by simpa using a5⟩
    have : Pw T 1 k' 2 0 := ⟨by simpa using a7⟩
    have : Pw T 1 h 1 0 := ⟨by simpa using a8⟩
    have : Pw T 1 c0 1 0 := ⟨by simpa using a9⟩
    have : Pw T 1 rb 1 0 := ⟨by simpa using a11⟩
    have : Pw T 1 m' 4 0 := ⟨by simpa using a12⟩
    exact Pw.bound1 T _ h2T (by decide)

lemma bound_param {T N h rb : ℕ} {ρ : ℚ} (h2T : 2 ≤ T) (hρ : Fits ρ rb) (a0 : N ≤ T)
    (a8 : h ≤ T) (a11 : rb ≤ T) :
    compressionSetup N h ρ + opCost (ProductPanel.budget N h ρ) 2 ≤ T^21 := by
  have c1 := paramCost_le (n := N) (h := h) hρ
  have c2 := opCost_fits ((budget_fits (n := N) (h := h) hρ).mono
      (Nat.le_add_right _ 1)) (Fits.two.mono (by omega : 1 ≤ 2 * rb + 2 * N + h + 6 + 1))
  have : Fact (2 ≤ T) := ⟨h2T⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 N 1 0 := ⟨by simpa using a0⟩
  have : Pw T 1 h 1 0 := ⟨by simpa using a8⟩
  have : Pw T 1 rb 1 0 := ⟨by simpa using a11⟩
  have b : lengthScan N + lengthScan h + opB (2 * rb + 2 * N + h + 6 + 1) + paramB rb N h ≤ T^21 :=
    Pw.bound1 T _ h2T (by decide)
  unfold compressionSetup
  omega

lemma node_setup {T N h rb : ℕ} {ρ : ℚ} (h2T : 2 ≤ T) (hρ : Fits ρ rb)
    (hn : N ≤ T) (hh : h ≤ T) (hb : rb ≤ T) (hm : count N h ρ ≤ T^2) :
    compressionSetup N h ρ + opCost (ProductPanel.budget N h ρ) 2 +
      rosterReads N (count N h ρ) ≤ T^22 := by
  have ha := bound_param h2T hρ hn hh hb
  have hx : 1 ≤ T := by omega
  have hc : count N h ρ + 1 ≤ T^3 := by
    calc
      _ ≤ 2 * T^2 := by have : 1 ≤ T^2 := Nat.one_le_pow _ _ hx; omega
      _ ≤ T * T^2 := Nat.mul_le_mul_right _ h2T
      _ = _ := (pow_succ' T 2).symm
  have hr : rosterReads N (count N h ρ) ≤ T^21 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hn hn) hc).trans ?_
    rw [← pow_two, ← pow_add]
    exact Nat.pow_le_pow_right hx (by decide)
  calc
    _ ≤ 2 * T^21 := by omega
    _ ≤ T * T^21 := Nat.mul_le_mul_right _ h2T
    _ = _ := (pow_succ' T 21).symm

end bounds


variable (io : Order I) (jo : Order J) (mo : Order M) {R : ℕ}

set_option maxHeartbeats 4000000 in
theorem cmSel_cost (O : MeanOracle R) {F0 : R0 → Test I J M}
    {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y)
    {c0 e0 : ℕ} (hc : ∀ r j y, (reval r j y).cost ≤ c0) (hf : ∀ r j y, Fits (reval r j y).val e0)
    (ex : Finset M) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {pB : ℕ}
    (hpB : ∀ i, scalarBits (p i) ≤ pB) (f : ℕ) :
    ∀ (T : ℕ) (ρ : ℚ) (hρ : 0 < ρ) {U : Type} (us : Roster U) (tests : U → MT R0 I M)
      (len e rb : ℕ), ρ ≤ 1 → Fits ρ rb → (∀ u, MBd (tests u) len e) →
      (∀ u, ∃ G, Rep F0 (tests u) G ∧ Shape ex R (f+1) (f+1) G) →
      32 * (io.items.length + 1)^2 * (us.items.length + 1) * ⌈1/ρ⌉₊ ≤ T →
      jo.items.length ≤ T → mo.items.length ≤ T → c0 ≤ T → e0 ≤ T → pB ≤ T →
      len ≤ T → e ≤ T → rb ≤ T →
      (cmSel io jo mo O reval ex (lawSpec hp) f ρ hρ us tests).cost ≤
        T ^ ((KM + KO * O.expo) * (2^(f+1) - 1)) := by
  have hn : io.items.length = Fintype.card I := io.length
  have hW : ∀ i a, Fits (supWeight p i a) (pB + 1) := supWeight_fits hpB
  have ha := letters_length hp
  induction f with
  | zero =>
    intro T ρ hρ U us tests len e rb hr1 hrb hb hs hT hnj hnm hc0 he0 hpb hl he hrbT
    obtain ⟨h32, hNT, hhT, hcT, hm⟩ := node_base _ hρ hT
    have h2T : 2 ≤ T := by omega
    have h1T : 1 ≤ T := by omega
    have hN1 : io.items.length + 1 ≤ T := by
      have : (io.items.length + 1) ≤ 32 * (io.items.length + 1)^2 * (us.items.length + 1) *
          ⌈1/ρ⌉₊ := by
        have hc1 : 1 ≤ ⌈1/ρ⌉₊ := Nat.ceil_pos.mpr (by positivity)
        have : io.items.length + 1 ≤ (io.items.length + 1)^2 := by nlinarith
        calc io.items.length + 1 ≤ 32 * (io.items.length + 1)^2 * 1 * 1 := by nlinarith
          _ ≤ _ := by gcongr; omega
      omega
    set N := io.items.length with hNdef
    set h := us.items.length with hhdef
    set γ := ProductPanel.budget N h ρ with hγdef
    have hg : 0 < γ := budget_pos (roster_pos us) hρ
    have hg1 : γ ≤ 1 := budget_le_one (roster_pos us) hρ hr1
    have hγf : Fits γ (2 * rb + 2 * N + h + 6) := budget_fits hrb
    set k := phasePrecision (γ / 2) with hkdef
    have hk : k ≤ 2 * rb + 2 * N + h + 6 + 1 + 2 :=
      phasePrecision_bits (hγf.div Fits.two) (by positivity)
    have hkT : k ≤ T^2 := by nlinarith
    set X := reqB N jo.items.length mo.items.length len e e0 pB (2 * rb + 2 * N + h + 6) +
      2 * (16 * h * (N + 1)^2 * ⌈1/ρ⌉₊^2) with hX
    set Ob := X ^ O.expo with hObdef
    have hX1 : 1 ≤ X := by rw [hX]; unfold reqB; omega
    have hOb1 : 1 ≤ Ob := Nat.one_le_pow _ _ hX1
    have hXT : X ≤ T^20 := bound_req h2T hN1 hnj hnm hl he he0 hhT hpb hrbT hcT
    have hObT : Ob ≤ T^(20 * O.expo) := by
      rw [hObdef, pow_mul]; exact Nat.pow_le_pow_left hXT _
    have hceil : ⌈1 / (γ / 2)⌉₊ ≤ 2 * (16 * h * (N + 1)^2 * ⌈1/ρ⌉₊^2) :=
      (ceil_half_le hg).trans (Nat.mul_le_mul_left _ (budget_inv (n' := N) hρ le_rfl))
    have hE : ∀ u S x y,
        (ctermEst io jo mo O reval ex p γ (cchd' io mo p (tests u) S x y).val).cost ≤
          termB N jo.items.length mo.items.length (2 * len) (e + 1) c0 e0
            (2 * rb + 2 * N + h + 6) Ob k ∧
        Fits (ctermEst io jo mo O reval ex p γ (cchd' io mo p (tests u) S x y).val).val
          (Ob + 2 * k + 1) := by
      intro u S x y
      obtain ⟨G, hG, hsh⟩ := hs u
      have hrep := hG.child S (emb x) (emb y)
      have hsh' := hsh.child ⟨S, emb x, emb y⟩
      have hb' := (hb u).child S (emb x) (emb y)
      have hv := termRequest_valid io mo hsh' hp hg hg1
      have hsize : (orderRequest io p (termRots mo ex (G.child ⟨S, emb x, emb y⟩)) (γ / 2)).size
          ≤ reqB N jo.items.length mo.items.length len e e0 pB (2 * rb + 2 * N + h + 6) := by
        rw [← ctermRots_val io jo mo hr hrep ex]
        exact orderRequest_size_le io p _ _ hpB (ctermRots_length io jo mo reval ex _)
          (ctermRots_fits io jo mo hc hf hb' ex) (hγf.div Fits.two)
      have hOb : ((orderRequest io p (termRots mo ex (G.child ⟨S, emb x, emb y⟩)) (γ / 2)).size +
          ⌈1 / (γ / 2)⌉₊) ^ O.expo ≤ Ob :=
        Nat.pow_le_pow_left (Nat.add_le_add hsize hceil) _
      exact ctermEst_spec io jo mo O hr hc hf hrep hb' ex p hγf hg hv hOb
    have hC : ∀ u S x y, (cchd' io mo p (tests u) S x y).cost ≤ tchildB N mo.items.length len e :=
      fun u S x y => cchild_cost io mo (hb u) S (emb x) (emb y)
    have hsel := cgselect_cost (us := us) (tests := tests) ha hW io ρ hρ hC hE
    have hpar := node_setup (N := N) (h := h) h2T hrb hNT hhT hrbT hm
    have hloop := bound_zero (m := count N h ρ) h2T hOb1 hNT hnj hnm hl he he0 hm hkT hhT hc0
      hpb hrbT
    rw [← hn] at hsel
    have hO20 : Ob^20 ≤ T^(400 * O.expo) := by
      calc Ob^20 ≤ (T^(20 * O.expo))^20 := Nat.pow_le_pow_left hObT 20
        _ = T^(400 * O.expo) := by rw [← pow_mul]; ring_nf
    have hy := hloop.trans (Nat.mul_le_mul_left (T^400) hO20)
    rw [← pow_add] at hy
    have hpow1 : T^22 ≤ T^(400 + 400 * O.expo) := Nat.pow_le_pow_right h1T (by omega)
    have e1 : (KM + KO * O.expo) * (2^(0+1) - 1) = 500 + 400 * O.expo := by simp [KM, KO]
    rw [e1]
    simp only [cmSel, bind_cost, tick_cost]
    calc _ ≤ T^22 + T^(400 + 400 * O.expo) :=
          Nat.add_le_add ((Nat.add_le_add_right (Nat.le_add_right _ _) _).trans hpar) (hsel.trans hy)
      _ ≤ T^(400 + 400 * O.expo) * 2 := by omega
      _ ≤ T^(400 + 400 * O.expo) * T := Nat.mul_le_mul_left _ h2T
      _ = T^(401 + 400 * O.expo) := by rw [← pow_succ]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right h1T (by omega)
  | succ f ih =>
    intro T ρ hρ U us tests len e rb hr1 hrb hb hs hT hnj hnm hc0 he0 hpb hl he hrbT
    obtain ⟨h32, hNT, hhT, hcT, hm⟩ := node_base _ hρ hT
    have h2T : 2 ≤ T := by omega
    have h1T : 1 ≤ T := by omega
    have hTsq : T ≤ T^2 := le_sq_of (by omega) (by omega)
    set N := io.items.length with hNdef
    set h := us.items.length with hhdef
    set γ := ProductPanel.budget N h ρ with hγdef
    have hg : 0 < γ := budget_pos (roster_pos us) hρ
    have hg1 : γ ≤ 1 := budget_le_one (roster_pos us) hρ hr1
    have hγf : Fits γ (2 * rb + 2 * N + h + 6) := budget_fits hrb
    have hγ2 : 0 < γ / 2 := _root_.half_pos hg
    have hT' : 32 * (N + 1)^2 * ((single : Roster Unit).items.length + 1) * ⌈1 / (γ / 2)⌉₊ ≤
        T^2 := by
      rw [single_length]; exact child_inv N hρ (roster_pos us) hT
    obtain ⟨-, -, -, -, hm'⟩ := node_base N hγ2 hT'
    have hm4 : count N (single : Roster Unit).items.length (γ / 2) ≤ T^4 :=
      hm'.trans_eq (by ring)
    set m' := count N (single : Roster Unit).items.length (γ / 2) with hm'def
    set k' := phasePrecision (γ / 4) with hk'def
    have hk' : k' ≤ 2 * rb + 2 * N + h + 6 + 2 + 2 :=
      phasePrecision_bits (hγf.div fits_four) (by positivity)
    have hkT : k' ≤ T^2 := le_sq_of (by omega) (by omega)
    set P := (KM + KO * O.expo) * (2^(f+1) - 1) with hP
    set Ec := (T^2)^P + empB N jo.items.length mo.items.length (2 * len) (e + 1) c0 e0
      (2 * rb + 2 * N + h + 6) m' k' with hEc
    have hE : ∀ u S x y,
        ((fun t => do
          let sub ← cmSel io jo mo O reval ex (lawSpec hp) f (γ / 2) hγ2 single (fun _ => t)
          cempEst io jo mo reval γ sub t : MT R0 I M → Counted ℚ)
          (cchd' io mo p (tests u) S x y).val).cost ≤ Ec ∧
        Fits ((fun t => do
          let sub ← cmSel io jo mo O reval ex (lawSpec hp) f (γ / 2) hγ2 single (fun _ => t)
          cempEst io jo mo reval γ sub t : MT R0 I M → Counted ℚ)
          (cchd' io mo p (tests u) S x y).val).val
          (empS jo.items.length mo.items.length (2 * len) (e + 1) e0 m' k') := by
      intro u S x y
      obtain ⟨G, hG, hsh⟩ := hs u
      have hrep := hG.child S (emb x) (emb y)
      have hsh' := hsh.child ⟨S, emb x, emb y⟩
      have hb' := (hb u).child S (emb x) (emb y)
      have c1 := ih (T^2) (γ / 2) hγ2 single (fun _ => tchild (tests u) S (emb x) (emb y))
        (2 * len) (e + 1) (2 * rb + 2 * N + h + 6 + 1) (by linarith) (hγf.div Fits.two)
        (fun _ => hb') (fun _ => ⟨_, hrep, hsh'⟩) hT' (hnj.trans hTsq) (hnm.trans hTsq)
        (hc0.trans hTsq) (he0.trans hTsq) (hpb.trans hTsq) (le_sq_of (by omega) (by omega)) (le_sq_of (by omega) (by omega))
        (le_sq_of (by omega) (by omega))
      have c2 := cempEst_spec io jo mo hc hf hb' hγf hg
        (cmSel io jo mo O reval ex (lawSpec hp) f (γ / 2) hγ2 single
          (fun _ => tchild (tests u) S (emb x) (emb y))).val
      refine ⟨?_, ?_⟩
      · simp only [bind_cost, cchd', cchild_val]
        exact Nat.add_le_add c1 c2.1
      · simp only [bind_val, cchd', cchild_val]
        exact c2.2
    have hC : ∀ u S x y, (cchd' io mo p (tests u) S x y).cost ≤ tchildB N mo.items.length len e :=
      fun u S x y => cchild_cost io mo (hb u) S (emb x) (emb y)
    have hsel := cgselect_cost (us := us) (tests := tests)
      (cest := fun t => do
          let sub ← cmSel io jo mo O reval ex (lawSpec hp) f (γ / 2) hγ2 single (fun _ => t)
          cempEst io jo mo reval γ sub t) ha hW io ρ hρ hC hE
    rw [← hn] at hsel
    have hpar := node_setup (N := N) (h := h) h2T hrb hNT hhT hrbT hm
    obtain ⟨hloop, hemp⟩ := bound_succ (m := count N h ρ) (m' := m') (k' := k') (Ec := Ec) h2T
      hNT hnj hnm hl he he0 hm hkT hhT hc0 hpb hrbT hm4
    have hEc' : Ec ≤ T^(2 * P) + T^400 := by
      rw [hEc, ← pow_mul]; exact Nat.add_le_add_left hemp _
    have hP1 : KM ≤ P := by
      have : 1 ≤ 2^(f+1) - 1 := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 1 f)
        omega
      calc KM ≤ KM + KO * O.expo := Nat.le_add_right _ _
        _ = (KM + KO * O.expo) * 1 := (mul_one _).symm
        _ ≤ P := Nat.mul_le_mul_left _ this
    have hloop1 : _ ≤ T^400 * (Ec + 1) := hloop.trans_eq (by rw [pow_one])
    have fin := final_arith2 (B := 400) (P := P) (Ec := Ec) h2T (by simp only [KM] at hP1; omega) (by decide : 22 ≤ 400) hpar
      (hsel.trans hloop1) hEc'
    have hpow : 2^(f+1+1) - 1 = 2 * (2^(f+1) - 1) + 1 := by
      have := Nat.one_le_two_pow (n := f+1)
      rw [pow_succ]; omega
    have e2 : (KM + KO * O.expo) * (2^(f+1+1) - 1) = 2 * P + (KM + KO * O.expo) := by
      rw [hpow, hP]; ring
    rw [e2]
    simp only [cmSel, bind_cost, tick_cost]
    refine fin.trans (Nat.pow_le_pow_right h1T ?_)
    simp only [KM]
    omega

end ThresholdCounting.Mixed
