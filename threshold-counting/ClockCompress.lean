module

public import ClockStep
import CompressionArithmetic

@[expose] public section

/-! Bit cost of the instrumented compressor: `(ccompress ..).cost ≤ T^(70 * (2^(d+1) - 1))`
whenever `T` dominates the parameters of the call. -/
namespace ThresholdCounting
open Counted Finset

namespace ProductPanel
variable {I : Type} {A : I → Type} [Fintype I] [DecidableEq I] [∀ i, DecidableEq (A i)]

lemma count_le {n n' h : ℕ} {ρ : ℚ} (hp : 0 < ρ) (hn : n ≤ n') :
    count n h ρ ≤ (2 * (n'+1) * (h+1) * ⌈1/ρ⌉₊)^2 := by
  have hc : 1/ρ ≤ (⌈1/ρ⌉₊ : ℚ) := Nat.le_ceil _
  have hc0 : (0:ℚ) ≤ 1/ρ := by positivity
  have hmx : max 1 (n:ℚ) ≤ n'+1 := max_le (by linarith [Nat.cast_nonneg (α := ℚ) n']) (by
    have : (n:ℚ) ≤ n' := by exact_mod_cast hn
    linarith)
  have hmx0 : (0:ℚ) ≤ max 1 (n:ℚ) := le_trans zero_le_one (le_max_left _ _)
  have hh : (h:ℚ) ≤ (h+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℚ) h]
  rw [count, Nat.ceil_le]
  push_cast
  calc 4 * (h:ℚ) * (max 1 (n:ℚ))^2 / ρ^2 = 4 * h * (max 1 (n:ℚ))^2 * (1/ρ)^2 := by
        field_simp
    _ ≤ 4 * (h+1)^2 * (n'+1)^2 * (⌈1/ρ⌉₊ : ℚ)^2 := by gcongr
    _ = _ := by ring

lemma budget_inv {n n' h : ℕ} {ρ : ℚ} (hp : 0 < ρ) (hn : n ≤ n') :
    ⌈1 / budget n h ρ⌉₊ ≤ 16 * h * (n'+1)^2 * ⌈1/ρ⌉₊^2 := by
  have hc : 1/ρ ≤ (⌈1/ρ⌉₊ : ℚ) := Nat.le_ceil _
  have hc0 : (0:ℚ) ≤ 1/ρ := by positivity
  have hmx : max 1 (n:ℚ) ≤ n'+1 := max_le (by linarith [Nat.cast_nonneg (α := ℚ) n']) (by
    have : (n:ℚ) ≤ n' := by exact_mod_cast hn
    linarith)
  have hmx0 : (0:ℚ) < max 1 (n:ℚ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Nat.ceil_le]
  push_cast
  calc 1 / budget n h ρ = 16 * h * (max 1 (n:ℚ))^2 * (1/ρ)^2 := by
        unfold budget
        rcases Nat.eq_zero_or_pos h with rfl | hh
        · simp
        · have : (0:ℚ) < h := by exact_mod_cast hh
          field_simp
    _ ≤ 16 * h * (n'+1)^2 * (⌈1/ρ⌉₊ : ℚ)^2 := by gcongr

abbrev paramB (rb n h : ℕ) : ℕ := 11 * (4 * (2 * rb + 2 * n + h + 8) + 5)^2

lemma fits_max (n : ℕ) : Fits (max 1 (n:ℚ)) (n+1) := by
  have : max 1 (n:ℚ) = ((max 1 n : ℕ) : ℚ) := by push_cast; rfl
  rw [this]; exact Fits.natLe (by omega)

lemma fits_four : Fits (4:ℚ) 2 := by simpa using Fits.nat (k := 4) (n := 2) (by decide)
lemma fits_sixteen : Fits (16:ℚ) 4 := by simpa using Fits.nat (k := 16) (n := 4) (by decide)

lemma budget_fits {n h rb : ℕ} {ρ : ℚ} (hρ : Fits ρ rb) :
    Fits (budget n h ρ) (2 * rb + 2 * n + h + 6) := by
  have := ((hρ.div (fits_max n)).pow 2).div (fits_sixteen.mul (Fits.natSelf h))
  exact this.mono (by omega)

lemma paramCost_le {n h rb : ℕ} {ρ : ℚ} (hρ : Fits ρ rb) :
    paramCost n h ρ ≤ paramB rb n h := by
  have mx := fits_max n
  have fh := Fits.natSelf h
  have G : ∀ {x y : ℚ} {a b : ℕ}, Fits x a → Fits y b → a ≤ 2 * rb + 2 * n + h + 8 →
      b ≤ 2 * rb + 2 * n + h + 8 → opCost x y ≤ (4 * (2 * rb + 2 * n + h + 8) + 5)^2 :=
    fun hx hy ha hb => opCost_le' hx hy ha hb
  have e1 := G Fits.one (Fits.natSelf n) (by omega) (by omega)
  have e2 := G fits_four fh (by omega) (by omega)
  have e3 := G mx mx (by omega) (by omega)
  have e4 := G (fits_four.mul fh) (mx.pow 2) (by omega) (by omega)
  have e5 := G hρ hρ (by omega) (by omega)
  have e6 := G ((fits_four.mul fh).mul (mx.pow 2)) (hρ.pow 2) (by omega) (by omega)
  have e7 := G (((fits_four.mul fh).mul (mx.pow 2)).div (hρ.pow 2)) Fits.one (by omega) (by omega)
  have e8 := G hρ mx (by omega) (by omega)
  have e9 := G (hρ.div mx) (hρ.div mx) (by omega) (by omega)
  have e10 := G fits_sixteen fh (by omega) (by omega)
  have e11 := G ((hρ.div mx).pow 2) (fits_sixteen.mul fh) (by omega) (by omega)
  unfold paramCost paramB
  omega

lemma final_arith {T P x y Ec : ℕ} (hT : 2 ≤ T) (hP : 36 ≤ 2 * P) (hx : x ≤ T^20)
    (hy : y ≤ T^67 * (Ec+1)^1) (hE : Ec ≤ T^(2*P) + T^36) : x + y ≤ T^(2*P+70) := by
  have h1T : 1 ≤ T := by omega
  have h36 : T^36 ≤ T^(2*P) := Nat.pow_le_pow_right h1T hP
  have h1 : 1 ≤ T^(2*P) := Nat.one_le_pow _ _ h1T
  have h4 : 4 ≤ T^2 := (by decide : 4 = 2^2) ▸ Nat.pow_le_pow_left hT 2
  have hE1 : Ec + 1 ≤ T^2 * T^(2*P) := by nlinarith
  have hy' : y ≤ T^67 * (T^2 * T^(2*P)) := by
    rw [pow_one] at hy; exact hy.trans (Nat.mul_le_mul_left _ hE1)
  have hx' : x ≤ T^67 * (T^2 * T^(2*P)) :=
    hx.trans ((Nat.pow_le_pow_right h1T (by decide)).trans
      (Nat.le_mul_of_pos_right _ (by nlinarith)))
  have e : T^(2*P+70) = T^67 * (T^2 * T^(2*P)) * T := by
    rw [show 2*P+70 = 67 + (2 + 2*P) + 1 by omega, pow_add, pow_add, pow_add, pow_one]
  rw [e]
  calc x + y ≤ T^67 * (T^2 * T^(2*P)) * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hT

lemma single_length : (single : Roster Unit).items.length = 1 := rfl

/-- The exponent constant of the node bound. -/
abbrev KK : ℕ := 70

private lemma child_sizes {T n h len e R rb : ℕ} (big : 32 ≤ T) (hn : n ≤ T)
    (hh : h ≤ T) (hl : len ≤ T) (he : e ≤ T) (hb : rb ≤ T)
    (hpin : pinB n + (R + 3)^2 ≤ T) :
    T ≤ T^2 ∧ 2 * len ≤ T^2 ∧ childE n e R ≤ T^2 ∧
      2 * rb + 2 * n + h + 6 ≤ T^2 := by
  have : 6 * T ≤ T^2 := by nlinarith
  unfold childE
  omega

private lemma child_budget {T n h c c' : ℕ}
    (hT : 32 * (n + 1)^2 * (h + 1) * c ≤ T)
    (hc : c' ≤ 16 * h * (n + 1)^2 * c^2) :
    32 * (n + 1)^2 * (1 + 1) * c' ≤ T^2 := by
  calc
    _ ≤ 32 * (n + 1)^2 * (1 + 1) * (16 * h * (n + 1)^2 * c^2) :=
      Nat.mul_le_mul_left _ hc
    _ = (32 * (n + 1)^2 * c)^2 * h := by ring
    _ ≤ (32 * (n + 1)^2 * c)^2 * (h + 1)^2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = (32 * (n + 1)^2 * (h + 1) * c)^2 := by ring
    _ ≤ T^2 := Nat.pow_le_pow_left hT 2

theorem ccompress_cost_aux (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    {W alpha R : ℕ} (hW : ∀ i a, Fits (w i a) W) (ha : ∀ i, (letters i).items.length ≤ alpha)
    (d : ℕ) : ∀ (T : ℕ) (ρ : ℚ) (hp : 0 < ρ) {U : Type} (us : Roster U) (tests : U → CTest A)
      (len e rb : ℕ), (∀ u, Bdd (tests u) len e R) → Fits ρ rb →
      32 * (Fintype.card I + 1)^2 * (us.items.length + 1) * ⌈1/ρ⌉₊ ≤ T →
      alpha ≤ T → len ≤ T → e ≤ T → R ≤ T → W ≤ T → rb ≤ T →
      pinB (Fintype.card I) + (R+3)^2 ≤ T →
      (ccompress w letters order d ρ hp us tests).cost ≤ T ^ (KK * (2^(d+1) - 1)) := by
  have hn : order.items.length = Fintype.card I := order.length
  have base : ∀ (T : ℕ) (ρ : ℚ) (_ : 0 < ρ) (h : ℕ),
      32 * (Fintype.card I + 1)^2 * (h + 1) * ⌈1/ρ⌉₊ ≤ T →
      32 ≤ T ∧ Fintype.card I ≤ T ∧ h ≤ T ∧ count order.items.length h ρ ≤ T^2 := by
    intro T ρ hp h hT
    have hc : 1 ≤ ⌈1/ρ⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have h1 : 1 ≤ (Fintype.card I + 1)^2 := Nat.one_le_pow _ _ (by omega)
    have h2 : Fintype.card I + 1 ≤ (Fintype.card I + 1)^2 := by nlinarith
    have a1 : 32 * (Fintype.card I + 1)^2 ≤ 32 * (Fintype.card I + 1)^2 * (h+1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have a2 : 32 * (Fintype.card I + 1)^2 * (h+1) ≤ 32 * (Fintype.card I + 1)^2 * (h+1) * ⌈1/ρ⌉₊ :=
      Nat.le_mul_of_pos_right _ hc
    have a3 : h + 1 ≤ 32 * (Fintype.card I + 1)^2 * (h+1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have a4 : 2 * (Fintype.card I + 1) * (h+1) * ⌈1/ρ⌉₊ ≤
        32 * (Fintype.card I + 1)^2 * (h+1) * ⌈1/ρ⌉₊ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (count_le hp hn.le).trans (Nat.pow_le_pow_left (a4.trans hT) 2)
  have param_bound {T rb n h : ℕ} {ρ : ℚ} (h32 : 32 ≤ T) (hρ : Fits ρ rb)
      (hrb : rb ≤ T) (hnT : n ≤ T) (hhT : h ≤ T) : compressionSetup n h ρ ≤ T^20 := by
    have h2T : 2 ≤ T := by omega
    have hsq : 24*T ≤ T^2 := by nlinarith
    have hp : paramB rb n h ≤ T * (T^2)^2 := by
      unfold paramB
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    exact CompressionArithmetic.setup h2T hnT hhT ((paramCost_le hρ).trans hp)
  induction d with
  | zero =>
    intro T ρ hp U us tests len e rb ht hρ hT ha' hl he hR hW' hrb hpin
    obtain ⟨h32, hnT, hhT, hm⟩ := base T ρ hp _ hT
    simp only [ccompress, bind_cost, tick_cost, pure_cost]
    have h1T : 1 ≤ T := by omega
    have a : T + 2 ≤ T^2 := by nlinarith
    have b : 1 ≤ T^2 := Nat.one_le_pow _ _ h1T
    have hparam := param_bound h32 hρ hrb (hn.le.trans hnT) hhT
    refine (Nat.add_le_add hparam (show _ ≤ T^20 from ?_)).trans ?_
    · calc
        _ ≤ T^2 * (T + 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hm (by rw [hn]; omega)) _
        _ ≤ T^2 * (T + 2) := by nlinarith
        _ ≤ T^2 * T^2 := Nat.mul_le_mul_left _ a
        _ = T^4 := by ring
        _ ≤ _ := Nat.pow_le_pow_right h1T (by decide)
    · calc
        T^20 + T^20 = T^20 * 2 := (mul_two _).symm
        _ ≤ T^20 * T := Nat.mul_le_mul_left _ (by omega)
        _ = T^21 := (pow_succ _ 20).symm
        _ ≤ _ := Nat.pow_le_pow_right h1T (by decide)
  | succ d ih =>
    intro T ρ hp U us tests len e rb ht hρ hT ha' hl he hR hW' hrb hpin
    obtain ⟨h32, hnT, hhT, hm⟩ := base T ρ hp _ hT
    have h2T : 2 ≤ T := le_trans (by decide : 2 ≤ 32) h32
    obtain ⟨hTsq, hlen, hentry, hbits⟩ := child_sizes h32 hnT hhT hl he hrb hpin
    rw [← hn] at hbits
    set ρ' := budget order.items.length us.items.length ρ with hρ'
    have hp' : 0 < ρ' := budget_pos (roster_pos us) hp
    -- the child call satisfies the invariant with `T^2`
    have hT' : 32 * (Fintype.card I + 1)^2 * ((single : Roster Unit).items.length + 1) *
        ⌈1/ρ'⌉₊ ≤ T^2 := by
      rw [single_length]
      exact child_budget hT (budget_inv (h := us.items.length) hp hn.le)
    obtain ⟨-, -, -, hm'⟩ := base (T^2) ρ' hp' _ hT'
    have hm4 : count order.items.length (single : Roster Unit).items.length ρ' ≤ T^4 :=
      hm'.trans_eq (by ring)
    set m' := count order.items.length (single : Roster Unit).items.length ρ' with hm'def
    have hρfit : Fits ρ' (2 * rb + 2 * order.items.length + us.items.length + 6) := budget_fits hρ
    have hmean : meanB m' (2 * len) (childE (Fintype.card I) e R) R ≤ T^36 := by
      exact CompressionArithmetic.mean h2T hnT hm4 hl he hR
    set Ec := (T^2) ^ (KK * (2^(d+1) - 1)) + meanB m' (2 * len) (childE (Fintype.card I) e R) R
      with hEc
    have hE : ∀ l', Bdd l' (2 * len) (childE (Fintype.card I) e R) R →
        ((ccompress w letters order d ρ' hp' single (fun _ => l')).scan fun _ => crealMean l').cost ≤ Ec ∧
        Fits ((ccompress w letters order d ρ' hp' single (fun _ => l')).scan fun _ => crealMean l').val (meanS m' (2 * len) R) := by
      intro l' hl'
      simp only [SizedRun.scan_eq]
      have c1 := ih (T^2) ρ' hp' single (fun _ => l') (2 * len) (childE (Fintype.card I) e R)
        (2 * rb + 2 * order.items.length + us.items.length + 6) (fun _ => hl') hρfit hT'
        (ha'.trans hTsq) hlen hentry (hR.trans hTsq)
        (hW'.trans hTsq) hbits (hpin.trans hTsq)
      refine ⟨?_, crealMean_fits _ hl'⟩
      have c2 := crealMean_cost (ccompress w letters order d ρ' hp' single (fun _ => l')).val hl'
      simp only [bind_cost]
      exact Nat.add_le_add c1 c2
    have hloop := cloop_cost (w := w) (letters := letters) (us := us) (tests := tests) ha hW
      le_rfl ht hE (count_pos (n := order.items.length) (roster_pos us) hp) order.items hn.le
    have hloop' : loopB (Fintype.card I) alpha us.items.length len
        (count order.items.length us.items.length ρ) W (meanS m' (2 * len) R) Ec ≤
        T^67 * (Ec + 1)^1 := by
      exact CompressionArithmetic.loop h2T hnT ha' hhT hl hm hW' hm4 hR Ec
    have hparam := param_bound h32 hρ hrb (hn.le.trans hnT) hhT
    have hpow : 2^(d+1+1) - 1 = 2 * (2^(d+1) - 1) + 1 := by
      have := Nat.one_le_two_pow (n := d+1)
      rw [pow_succ]; omega
    have hP : 36 ≤ 2 * (KK * (2^(d+1) - 1)) := by
      have : 1 ≤ 2^(d+1) - 1 := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 1 d)
        omega
      have : KK * 1 ≤ KK * (2^(d+1) - 1) := Nat.mul_le_mul_left _ this
      simp only [KK] at this ⊢; omega
    have hEc' : Ec ≤ T^(2 * (KK * (2^(d+1) - 1))) + T^36 := by
      rw [hEc, ← pow_mul]; exact Nat.add_le_add_left hmean _
    have fin := final_arith h2T hP hparam (hloop.trans hloop') hEc'
    rw [hpow, show KK * (2 * (2^(d+1) - 1) + 1) = 2 * (KK * (2^(d+1) - 1)) + 70 by
      simp only [KK]; ring]
    simpa only [ccompress, bind_cost, tick_cost] using fin

end ProductPanel
end ThresholdCounting
