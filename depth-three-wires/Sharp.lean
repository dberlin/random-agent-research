import Mathlib
import Words
import WordsLocal
import Numeric
import Headline
import HeadlineLocal
import EngineGen
import Shatter
import SharpLayout

/-!
# The smaller exponent `1 + γ`

Theorem 20 of the paper: for a fixed modulus `m ≥ 2` and a fixed `d ≥ 1`, every circuit of depth
at most three over `ZMod m` whose input wires read at most `d` letters and which computes a
nonconstant predicate of the product of `n` letters of `A₅` has at least

`n² / (2 ^ 17 · 9 ^ (1 + γ) · ℓ'(m, d) · (log₂ n) ^ (1 + γ))`

wires, where `γ = log_{1+√2} 2` and `ℓ'(m, d) = localConst m d`.

The proof (`core_sharp`): every one of `K = 128 P` cells has its own buffers (`SharpLayout.lean`);
`local_core_gen` gives an offset, dead places and a set `E` of buffers, independent of the
programming of the cells, on which many labels occur; by Lemma 19 (`exists_shattered`) the labels
on `E` shatter a set `S` of `2 P` cells; the cells of `S` are programmed with the `2 P` involutions
of the conjunction word of height `H`, and the diagonal half of `engine_gen` bounds `2 ^ pell H`.
-/

namespace DepthThree

open Finset

local notation "A5" => alternatingGroup (Fin 5)

/-- The exponent `γ = log_{1+√2} 2`; the bound of Theorem 20 has `(log₂ n) ^ (1 + γ)`. -/
noncomputable def gamma : ℝ := Real.logb (1 + Real.sqrt 2) 2

theorem gamma_pos : 0 < gamma := by
  unfold gamma
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  exact Real.logb_pos (by linarith) (by norm_num)

/-! ### The programming from a conjunction word -/

/-- Each label `u` of the conjunction word becomes two programmed cells, with the involutions
`v = l₁ U l₁⁻¹` and `w = l₂ U l₂⁻¹`, `u = v w`, and the same index. -/
theorem exists_prog_of_word {k : ℕ} (word : List (A5 × Fin k))
    (hw : ∀ p ∈ word, p.1 ∈ {g : A5 | (g : Equiv.Perm (Fin 5)).cycleType = {5}}) :
    ∃ prog : List (A5 × A5 × Fin k), prog.length = 2 * word.length ∧
      (∀ e ∈ prog, e.2.1 * A5Switch.U0 * e.2.1⁻¹ = e.1) ∧
      ∀ t : Fin k → Bool, (prog.map (fun e => if t e.2.2 = true then e.1 else 1)).prod =
        (word.map (fun p => if t p.2 = true then p.1 else 1)).prod := by
  induction word with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons p word ih =>
    obtain ⟨prog, hlen, hconj, hprod⟩ := ih (fun p' hp' => hw p' (List.mem_cons_of_mem _ hp'))
    obtain ⟨l₁, l₂, hl⟩ := A5Switch.split_switch p.1 (hw p List.mem_cons_self)
    refine ⟨(l₁ * A5Switch.U0 * l₁⁻¹, l₁, p.2) :: (l₂ * A5Switch.U0 * l₂⁻¹, l₂, p.2) :: prog,
      by simp only [List.length_cons, hlen]; ring, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      exact hconj e he
    · intro t
      simp only [List.map_cons, List.prod_cons, hprod t]
      by_cases ht : t p.2 = true
      · simp only [ht, ite_true]
        rw [hl]
        simp only [mul_assoc]
      · simp [ht]

/-! ### The finite core -/

/-- **Finite core of Theorem 20.**  With `P = pell H · 2 ^ H` controlled letters, `K = 128 P` cells,
`ρ` slots per paid position and `q` blocks per interval: if the word fits into `n` positions and
the numerical condition `hnum` holds for the number `L` of wires reading an active slot, then
`2 ^ pell H ≤ ⌈log₂ m⌉ (m · nMW + 2)`. -/
theorem core_sharp {m n : ℕ} (hm : 2 ≤ m) (H d ρ q : ℕ) (hd : 1 ≤ d) (hρ : 0 < ρ)
    (hn : 1 + 128 * (pell H * 2 ^ H) * (6 * ρ + 2 * (q * (2 * (pell d * 2 ^ d)))) ≤ n)
    (f : A5 → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : GCircuit m (Fin n → A5)) (hloc : Γ.Local d)
    (hΓ : ∀ w, Γ.out w = f (List.ofFn w).prod)
    (hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + 128 * (pell H * 2 ^ H)) + d * L ≤
        (128 * (pell H * 2 ^ H) / 4 + 1) * q) :
    2 ^ pell H ≤ Nat.clog 2 m * (m * Γ.nMW + 2) := by
  classical
  obtain ⟨P, hPdef⟩ : ∃ P, P = pell H * 2 ^ H := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = 128 * P := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = 2 * (pell d * 2 ^ d) := ⟨_, rfl⟩
  rw [← hPdef, ← hKdef, ← hQdef] at hn
  rw [← hPdef, ← hKdef] at hnum
  have hP : 0 < P := by rw [hPdef]; exact Nat.mul_pos (pell_pos H) (by positivity)
  obtain ⟨g, c, hc, hg, hgc⟩ := exists_separating goodClass_A5 f hf Γ.negate
  obtain ⟨wA, hwAlen, hwA⟩ := exists_inv_word goodClass_A5 (d + 1) d (by omega) (lt_pell d)
    A5Local.d1 A5Local.d2 A5Data.v0 A5Local.cycleType_p1 A5Local.cycleType_p2 A5Local.d12
  obtain ⟨word, hwlen, hwC, hword⟩ := exists_conj_word goodClass_A5 H c hc
  obtain ⟨prog, hplen, hpconj, hpprod⟩ := exists_prog_of_word word hwC
  have hplen' : prog.length = 2 * P := by rw [hplen, hwlen, hPdef]
  -- the word
  obtain ⟨pad, hpad⟩ : ∃ pad, pad = n - (1 + K * (6 * ρ + 2 * (q * Q))) := ⟨_, rfl⟩
  have hlen : (sskel ρ g wA pad : List (SCell A5 (d + 1) K q)).length = n := by
    rw [length_sskel, hwAlen, ← hQdef]
    omega
  generalize hsk : (sskel ρ g wA pad : List (SCell A5 (d + 1) K q)) = sk at hlen
  let cell : Fin n → SCell A5 (d + 1) K q := fun p => sk[p.1]'(by rw [hlen]; exact p.2)
  -- offset, dead places and the fibre
  obtain ⟨r, hr, alive, E, hlab, hdiag⟩ := local_core_gen hm Γ hd hρ hloc
    (fun p => (cell p).cls) (Ξ := Fin K → Fin 6 → A5)
    (fun r pay y p => (cell p).eval r pay y)
    (fun p hp r ξ y ξ' y' => SCell.eval_of_const hp r ξ y ξ' y')
    (fun p τ hp r ξ y y' => SCell.eval_of_row hp r ξ y y')
    (fun p τ hp r hτ ξ y ξ' y' => SCell.eval_of_row_ne hp r hτ ξ y ξ' y')
    (fun p l i j hp r ξ y ξ' y' hy => SCell.eval_of_bit hp r ξ y ξ' y' hy)
    hnum
  -- a shattered set of cells
  have hK64 : K = 64 * (2 * P) := by rw [hKdef]; ring
  have htail := tail_product (2 * P) (by omega)
  rw [← hK64] at htail
  have hΛ : smallSets K (2 * P - 1) < (E.image (glabel alive)).card := by
    by_contra hcon
    push Not at hcon
    have h1 := hlab.trans (Nat.mul_le_mul_left _ hcon)
    exact absurd (lt_of_le_of_lt h1 htail) (lt_irrefl _)
  obtain ⟨S, hScard, hSh⟩ := exists_shattered _ (2 * P - 1) hΛ
  have hS : S.card = prog.length := by rw [hScard, hplen']; omega
  -- the programming
  let progF : Fin prog.length → A5 × A5 × Fin (pell H) := fun σ => prog[σ.1]
  have hprogF : ∀ σ, (progF σ).2.1 * A5Switch.U0 * (progF σ).2.1⁻¹ = (progF σ).1 :=
    fun σ => hpconj _ (List.getElem_mem _)
  have hinvF : ∀ σ, (progF σ).1 * (progF σ).1 = 1 := by
    intro σ
    rw [← hprogF σ]
    calc (progF σ).2.1 * A5Switch.U0 * (progF σ).2.1⁻¹ *
          ((progF σ).2.1 * A5Switch.U0 * (progF σ).2.1⁻¹) =
          (progF σ).2.1 * (A5Switch.U0 * A5Switch.U0) * (progF σ).2.1⁻¹ := by group
      _ = 1 := by rw [A5Switch.U0_sq, mul_one, mul_inv_cancel]
  let pay : (Fin (pell H) → Bool) → Fin K → Fin 6 → A5 :=
    fun x => progPay A5Switch.T0 S hS progF x
  have hy : ∀ y : Fin (pell H) → Bool, ∃ z ∈ E, ∀ σ : Fin prog.length,
      glabel alive z (S.orderEmbOfFin hS σ) = y (progF σ).2.2 := by
    intro y
    obtain ⟨v, hv, hvS⟩ := hSh (fun s => if hs : s ∈ S then
      y (progF ((S.orderIsoOfFin hS).symm ⟨s, hs⟩)).2.2 else false)
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    refine ⟨z, hz, fun σ => ?_⟩
    rw [hvS _ (S.orderEmbOfFin_mem hS σ)]
    simp only [S.orderEmbOfFin_mem hS σ, dite_true, index_orderEmbOfFin]
  choose zσ hzE hzσ using hy
  -- the diagonal
  have key := hdiag (Fin (pell H) → Bool) pay zσ hzE (fun x y => ?_)
  · simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using key
  have e1 := ofFn_getElem_map (SCell.eval r (pay x) (mask alive (zσ y))) sk hlen
  have e2 : (List.ofFn (fun σ : Fin prog.length =>
      if x (progF σ).2.2 = y (progF σ).2.2 then (progF σ).1 else 1)).prod =
      if x = y then c else 1 := by
    have e3 := ofFn_getElem_map (fun e : A5 × A5 × Fin (pell H) =>
      if (fun i => decide (x i = y i)) e.2.2 = true then e.1 else 1) prog rfl
    have e4 : (fun σ : Fin prog.length =>
        if x (progF σ).2.2 = y (progF σ).2.2 then (progF σ).1 else 1) =
        (fun σ : Fin prog.length => (fun e : A5 × A5 × Fin (pell H) =>
          if (fun i => decide (x i = y i)) e.2.2 = true then e.1 else 1) (prog[σ.1])) := by
      funext σ
      simp [progF]
    calc (List.ofFn (fun σ : Fin prog.length =>
          if x (progF σ).2.2 = y (progF σ).2.2 then (progF σ).1 else 1)).prod
        = (prog.map (fun e : A5 × A5 × Fin (pell H) =>
            if (fun i => decide (x i = y i)) e.2.2 = true then e.1 else 1)).prod := by
          rw [e4, e3]
      _ = (word.map (fun p => if (fun i => decide (x i = y i)) p.2 = true then p.1 else 1)).prod :=
          hpprod (fun i => decide (x i = y i))
      _ = if (∀ i, (fun i => decide (x i = y i)) i = true) then c else 1 :=
          hword (fun i => decide (x i = y i))
      _ = if x = y then c else 1 := if_congr (by simp [funext_iff]) rfl rfl
  have hprod : (List.ofFn (fun p => (cell p).eval r (pay x) (mask alive (zσ y)))).prod =
      g * if x = y then c else 1 := by
    have e5 : (fun p : Fin n => (cell p).eval r (pay x) (mask alive (zσ y))) =
        (fun p : Fin n => SCell.eval r (pay x) (mask alive (zσ y))
          (sk[p.1]'(by rw [hlen]; exact p.2))) := rfl
    rw [e5, e1, ← hsk, prod_sskel hr _ _ g A5Data.v0 A5Data.v0_sq wA hwA pad,
      prod_cells_prog A5Data.v0 A5Switch.T0 A5Switch.U0 A5Data.v0_sq A5Switch.switch0 S hS
        progF hprogF hinvF x, glabel_mask (by omega)]
    simp only [hzσ y]
    rw [e2]
  show Γ.topRes (fun p => (cell p).eval r (pay x) (mask alive (zσ y))) ≠ 0 ↔ x = y
  have hout := hΓ (fun p => (cell p).eval r (pay x) (mask alive (zσ y)))
  rw [hprod] at hout
  unfold GCircuit.out at hout
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, hgc] at hout
    exact ⟨fun _ => hxy, fun _ => xor_decide_eq_not hout⟩
  · rw [ite_eq_right hxy, mul_one, hg] at hout
    exact ⟨fun h => absurd h (xor_decide_eq_self hout), fun h => absurd h hxy⟩

/-! ### Numerics -/

/-- The height: `n ^ 3 ≤ 2 ^ pell H < n ^ 9`. -/
theorem exists_height3 (n : ℕ) (hn : 2 ≤ n) :
    ∃ H, n ^ 3 ≤ 2 ^ pell H ∧ 2 ^ pell H < n ^ 9 := by
  classical
  have hex : ∃ h, n ^ 3 ≤ 2 ^ pell h := by
    refine ⟨3 * n, ?_⟩
    calc n ^ 3 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 3
      _ = 2 ^ (3 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ pell (3 * n) := Nat.pow_le_pow_right (by norm_num) (lt_pell _).le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hh : Nat.find hex with _ | h'
  · exfalso
    have h1 := Nat.find_spec hex
    rw [hh] at h1
    have h2 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    have h3 : pell 0 = 1 := rfl
    rw [h3] at h1
    omega
  · have hmin : ¬ n ^ 3 ≤ 2 ^ pell h' := Nat.find_min hex (by omega)
    push Not at hmin
    calc 2 ^ pell (h' + 1) ≤ 2 ^ (pell h' * 3) :=
          Nat.pow_le_pow_right (by norm_num) (by have := pell_succ_le h'; omega)
      _ = (2 ^ pell h') ^ 3 := by rw [pow_mul]
      _ < (n ^ 3) ^ 3 := Nat.pow_lt_pow_left hmin (by norm_num)
      _ = n ^ 9 := by rw [← pow_mul]

/-- The natural-number form of Theorem 20: with `K = 128 P` cells, `ρ` slots and `q` blocks,
`K q ρ < 8 B d W`, where `B = 4 ^ d (⌈log₂ m⌉ (d + 1) + d)` and `W` is the number of wires. -/
theorem wires_lower_sharp {m n : ℕ} (hm : 2 ≤ m) (H d ρ q : ℕ) (hd : 1 ≤ d) (hρ : 0 < ρ)
    (hmn : 4 * m ^ 2 ≤ n) (hlow : n ^ 3 ≤ 2 ^ pell H) (hq : 8 * 4 ^ d ≤ q)
    (hn : 1 + 128 * (pell H * 2 ^ H) * (6 * ρ + 2 * (q * (2 * (pell d * 2 ^ d)))) ≤ n)
    (hsq : 128 * (pell H * 2 ^ H) * q * ρ ≤ n ^ 2)
    (f : A5 → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : GCircuit m (Fin n → A5)) (hloc : Γ.Local d)
    (hΓ : ∀ w, Γ.out w = f (List.ofFn w).prod) :
    128 * (pell H * 2 ^ H) * q * ρ <
      8 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d * Γ.wires := by
  by_contra hcon
  push Not at hcon
  set P := pell H * 2 ^ H with hPdef
  set B := 4 ^ d * (Nat.clog 2 m * (d + 1) + d) with hBdef
  set ℓ := Nat.clog 2 m with hℓdef
  set D := 4 ^ d with hDdef
  set W := Γ.wires with hWdef
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by norm_num)
  have hDsq : 2 ^ d * 2 ^ d = D := by
    rw [hDdef, show (4:ℕ) = 2 * 2 by norm_num, mul_pow]
  have hIW : Γ.nIW ≤ W := by rw [hWdef]; unfold GCircuit.wires; omega
  have hMW : Γ.nMW ≤ W := by rw [hWdef]; unfold GCircuit.wires; omega
  have hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (ℓ * ((d + 1) * L) + 128 * P) + d * L ≤
        (128 * P / 4 + 1) * q := by
    intro L hL
    have hA : 2 ^ d * (2 ^ d - 1) * (ℓ * ((d + 1) * L) + 128 * P) + d * L ≤
        B * L + D * (128 * P) := by
      have h1 : 2 ^ d * (2 ^ d - 1) ≤ D := by
        rw [← hDsq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2 : d * L ≤ D * (d * L) := Nat.le_mul_of_pos_left _ hD1
      calc 2 ^ d * (2 ^ d - 1) * (ℓ * ((d + 1) * L) + 128 * P) + d * L
          ≤ D * (ℓ * ((d + 1) * L) + 128 * P) + D * (d * L) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
        _ = B * L + D * (128 * P) := by rw [hBdef]; ring
    have hBL : 8 * (B * L) ≤ 128 * P * q := by
      have h3 : 8 * (B * L) * ρ ≤ 128 * P * q * ρ := by
        calc 8 * (B * L) * ρ = 8 * B * (ρ * L) := by ring
          _ ≤ 8 * B * (d * Γ.nIW) := Nat.mul_le_mul_left _ hL
          _ ≤ 8 * B * (d * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hIW)
          _ = 8 * B * d * W := by ring
          _ ≤ 128 * P * q * ρ := hcon
      exact Nat.le_of_mul_le_mul_right h3 hρ
    have hDK : 8 * (D * (128 * P)) ≤ 128 * P * q := by
      calc 8 * (D * (128 * P)) = (8 * D) * (128 * P) := by ring
        _ ≤ q * (128 * P) := Nat.mul_le_mul_right _ hq
        _ = 128 * P * q := by ring
    have h4 : 128 * P / 4 = 32 * P := by omega
    rw [h4]
    have h5 : 128 * P * q = 4 * (32 * P * q) := by ring
    have h6 : 32 * P * q ≤ (32 * P + 1) * q := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcore : 2 ^ pell H ≤ ℓ * (m * Γ.nMW + 2) :=
    core_sharp hm H d ρ q hd hρ hn f hf Γ hloc hΓ hnum
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact Nat.mul_pos (by positivity) (by omega)
  have hWn : W ≤ n ^ 2 := by
    have h1 : W ≤ 8 * B * d * W := by
      have : 1 ≤ 8 * B * d := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 8 by norm_num) hB1) hd
        simpa using this
      calc W = 1 * W := (one_mul W).symm
        _ ≤ 8 * B * d * W := Nat.mul_le_mul_right _ this
    omega
  have hℓm : ℓ ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hm1 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  have h1 : ℓ * (m * Γ.nMW + 2) ≤ m * (m * n ^ 2 + 2) :=
    Nat.mul_le_mul hℓm (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hMW.trans hWn)) 2)
  have h2 : m * (m * n ^ 2 + 2) = m ^ 2 * n ^ 2 + 2 * m := by ring
  have h3 : 4 * m ^ 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hmn
  have h4 : n * n ^ 2 = n ^ 3 := by ring
  have h5 : 4 * m ^ 2 * n ^ 2 = 4 * (m ^ 2 * n ^ 2) := by ring
  have hn1 : 1 ≤ n := by nlinarith
  have h6 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  omega

/-- `2 ^ H ≤ 2 · pell(H) ^ γ`. -/
theorem two_pow_le_pell_gamma (H : ℕ) : (2:ℝ) ^ H ≤ 2 * (pell H : ℝ) ^ gamma := by
  have h4 := four_pow_le H
  have hp : (0:ℝ) ≤ (pell H : ℝ) := Nat.cast_nonneg _
  have e1 : (4:ℝ) ^ H = ((2:ℝ) ^ H) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : 4 * (pell H : ℝ) ^ (2 * Real.logb (1 + Real.sqrt 2) 2) =
      (2 * (pell H : ℝ) ^ gamma) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((pell H : ℝ) ^ gamma) 2, ← Real.rpow_mul hp]
    unfold gamma
    norm_num
    ring_nf
  rw [e1, e2] at h4
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h4

/-- The real form of Theorem 20 from its natural-number form. -/
theorem real_bound_sharp (n H W ℓ : ℕ) (hn2 : 2 ≤ n) (hup : 2 ^ pell H < n ^ 9)
    (hW : n ^ 2 ≤ 65536 * (pell H * 2 ^ H) * ℓ * W) (hℓ : 1 ≤ ℓ) :
    (n : ℝ) ^ 2 / (2 ^ 17 * 9 ^ (1 + gamma) * ℓ * (Real.logb 2 n) ^ (1 + gamma)) ≤ W := by
  have hk0 : (0:ℝ) < pell H := by exact_mod_cast pell_pos H
  have hk : (pell H : ℝ) < 9 * Real.logb 2 n := by
    have := lt_log_of_pow_lt n (pell H) 9 hn2 hup
    exact_mod_cast this
  have hL : 0 < Real.logb 2 n := by linarith
  have hg : 0 < gamma := gamma_pos
  have hℓr : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hP : ((pell H * 2 ^ H : ℕ) : ℝ) ≤ 2 * (pell H : ℝ) ^ (1 + gamma) := by
    push_cast
    rw [Real.rpow_add hk0, Real.rpow_one]
    have := two_pow_le_pell_gamma H
    nlinarith
  have hk' : (pell H : ℝ) ^ (1 + gamma) ≤ 9 ^ (1 + gamma) * (Real.logb 2 n) ^ (1 + gamma) := by
    rw [← Real.mul_rpow (by norm_num) hL.le]
    exact Real.rpow_le_rpow hk0.le hk.le (by linarith)
  have hD : 0 < (2:ℝ) ^ 17 * 9 ^ (1 + gamma) * ℓ * (Real.logb 2 n) ^ (1 + gamma) := by
    positivity
  rw [div_le_iff₀ hD]
  have hWr : ((n ^ 2 : ℕ) : ℝ) ≤ ((65536 * (pell H * 2 ^ H) * ℓ * W : ℕ) : ℝ) := by
    exact_mod_cast hW
  push_cast at hWr
  have hW0 : (0:ℝ) ≤ W := Nat.cast_nonneg _
  have hPr : (pell H : ℝ) * 2 ^ H ≤ 2 * (9 ^ (1 + gamma) * (Real.logb 2 n) ^ (1 + gamma)) := by
    have := hP
    push_cast at this
    linarith
  calc (n : ℝ) ^ 2 ≤ 65536 * ((pell H : ℝ) * 2 ^ H) * ℓ * W := by linarith
    _ ≤ 65536 * (2 * (9 ^ (1 + gamma) * (Real.logb 2 n) ^ (1 + gamma))) * ℓ * W := by
        gcongr
    _ = W * (2 ^ 17 * 9 ^ (1 + gamma) * ℓ * (Real.logb 2 n) ^ (1 + gamma)) := by ring

/-! ### Theorem 20 -/

/-- **Theorem 20 (the smaller exponent).**  For a fixed modulus `m ≥ 2` and a fixed `d ≥ 1` there
is `n₀` such that for all `n ≥ n₀`, every circuit of depth at most three over `ZMod m` whose input
wires each read at most `d` letters and which computes a nonconstant predicate of the ordered
product of `n` letters of `A₅` has at least
`n² / (2 ^ 17 · 9 ^ (1 + γ) · ℓ'(m, d) · (log₂ n) ^ (1 + γ))` wires, with `γ = log_{1+√2} 2`
(`1 + γ = 1.7864…`) and `ℓ'(m, d) = localConst m d`. -/
theorem headline_sharp (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : A5 → Bool, (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit m (Fin n → A5), Γ.Local d → (∀ w, Γ.out w = f (List.ofFn w).prod) →
        (n : ℝ) ^ 2 / (2 ^ 17 * 9 ^ (1 + gamma) * (localConst m d : ℝ) *
          (Real.logb 2 n) ^ (1 + gamma)) ≤ (Γ.wires : ℝ) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = 2 * (pell d * 2 ^ d) := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 128 * (240 + 80 * Q + 32 * Q * 4 ^ d + 1) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := eventually_log_sq' C₀
  refine ⟨max n₁ (4 * m ^ 2), ?_⟩
  intro n hn f hf Γ hloc hΓ
  have hmn : 4 * m ^ 2 ≤ n := (le_max_right _ _).trans hn
  have hm4 : 16 ≤ 4 * m ^ 2 := by nlinarith
  have hn2 : 2 ≤ n := by omega
  obtain ⟨H, hlow, hup⟩ := exists_height3 n hn2
  have hk : (pell H : ℝ) < 96 * Real.logb 2 n := by
    have h1 := lt_log_of_pow_lt n (pell H) 9 hn2 hup
    have hL : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    push_cast at h1
    linarith
  have hk0 : (0:ℝ) < pell H := by exact_mod_cast pell_pos H
  have hE := hn₁ n ((le_max_left _ _).trans hn)
  have hkn : C₀ * pell H ^ 2 + 2 ≤ n := by
    have h1 : (pell H : ℝ) ^ 2 ≤ (96 * Real.logb 2 n) ^ 2 := pow_le_pow_left₀ hk0.le hk.le 2
    have h2 : (C₀ : ℝ) * (pell H : ℝ) ^ 2 + 2 ≤ n := by
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) C₀)
      linarith
    exact_mod_cast h2
  have hPk : pell H * 2 ^ H ≤ pell H ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (two_pow_le_pell H)
  have hP0 : 0 < pell H * 2 ^ H := Nat.mul_pos (pell_pos H) (by positivity)
  set P := pell H * 2 ^ H with hPdef
  set K := 128 * P with hKdef
  have hQ1 : 2 ≤ Q := by
    rw [hQdef]; have := Nat.mul_pos (pell_pos d) (Nat.two_pow_pos d); omega
  have hD1 : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
  -- `n` is large compared with the number of cells
  have hKn : K * (240 + 80 * Q + 32 * Q * 4 ^ d + 1) + 2 ≤ n := by
    have : K * (240 + 80 * Q + 32 * Q * 4 ^ d + 1) ≤ C₀ * pell H ^ 2 := by
      rw [hC₀, hKdef]
      calc 128 * P * (240 + 80 * Q + 32 * Q * 4 ^ d + 1)
          = 128 * (240 + 80 * Q + 32 * Q * 4 ^ d + 1) * P := by ring
        _ ≤ 128 * (240 + 80 * Q + 32 * Q * 4 ^ d + 1) * pell H ^ 2 :=
            Nat.mul_le_mul_left _ hPk
    omega
  have hK1 : 1 ≤ K := by omega
  have hKQ : K ≤ K * Q := Nat.le_mul_of_pos_right _ (by omega)
  have hKQD : K * Q ≤ K * Q * 4 ^ d := Nat.le_mul_of_pos_right _ hD1
  have e240 : K * (240 + 80 * Q + 32 * Q * 4 ^ d + 1) =
      240 * K + 80 * (K * Q) + 32 * (K * Q * 4 ^ d) + K := by ring
  -- the slots and blocks
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = (n - 1) / (12 * K) := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = (n - 1) / (4 * (K * Q)) := ⟨_, rfl⟩
  have hρ1 : 12 * K * ρ ≤ n - 1 := by
    rw [hρdef, mul_comm]; exact Nat.div_mul_le_self _ _
  have hρ2 : n - 1 < 12 * K * (ρ + 1) := by
    rw [hρdef]; exact Nat.lt_mul_div_succ _ (by omega)
  have hq1 : 4 * (K * Q) * q ≤ n - 1 := by
    rw [hqdef, mul_comm]; exact Nat.div_mul_le_self _ _
  have hq2 : n - 1 < 4 * (K * Q) * (q + 1) := by
    rw [hqdef]; exact Nat.lt_mul_div_succ _ (by omega)
  have hρ : 0 < ρ := by
    rw [hρdef]; exact Nat.div_pos (by omega) (by omega)
  have hq : 8 * 4 ^ d ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le (by omega)]
    calc 8 * 4 ^ d * (4 * (K * Q)) = 32 * (K * Q * 4 ^ d) := by ring
      _ ≤ n - 1 := by omega
  have hfit : 1 + 128 * (pell H * 2 ^ H) * (6 * ρ + 2 * (q * (2 * (pell d * 2 ^ d)))) ≤ n := by
    rw [← hPdef, ← hKdef, ← hQdef]
    have e : 2 * (K * (6 * ρ + 2 * (q * Q))) = 12 * K * ρ + 4 * (K * Q) * q := by ring
    omega
  have hsq : 128 * (pell H * 2 ^ H) * q * ρ ≤ n ^ 2 := by
    rw [← hPdef, ← hKdef]
    have h1 : (12 * K * ρ) * (4 * (K * Q) * q) ≤ n * n :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : K * q * ρ ≤ (12 * K * ρ) * (4 * (K * Q) * q) := by
      have e : (12 * K * ρ) * (4 * (K * Q) * q) = (K * q * ρ) * (48 * K * Q) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    calc K * q * ρ ≤ n * n := h2.trans h1
      _ = n ^ 2 := (sq n).symm
  have hW := wires_lower_sharp hm H d ρ q hd hρ hmn hlow hq hfit hsq f hf Γ hloc hΓ
  rw [← hPdef, ← hKdef] at hW
  -- `n² ≤ 65536 P ℓ' W`
  have hρ3 : 19 * n ≤ 20 * (12 * K * ρ) := by
    have e : 12 * K * (ρ + 1) = 12 * K * ρ + 12 * K := by ring
    omega
  have hq3 : 19 * n ≤ 20 * (4 * (K * Q) * q) := by
    have e : 4 * (K * Q) * (q + 1) = 4 * (K * Q) * q + 4 * (K * Q) := by ring
    omega
  have hprod : 361 * n ^ 2 ≤ 400 * ((12 * K * ρ) * (4 * (K * Q) * q)) := by
    have := Nat.mul_le_mul hρ3 hq3
    calc 361 * n ^ 2 = (19 * n) * (19 * n) := by ring
      _ ≤ (20 * (12 * K * ρ)) * (20 * (4 * (K * Q) * q)) := this
      _ = _ := by ring
  have hlc : localConst m d = 4 ^ d * (Nat.clog 2 m * (d + 1) + d) * d * Q := by
    rw [localConst, hQdef]
  have hfin : n ^ 2 ≤ 65536 * P * localConst m d * Γ.wires := by
    have h1 : (12 * K * ρ) * (4 * (K * Q) * q) = 48 * (K * Q) * (K * q * ρ) := by ring
    have h2 : 48 * (K * Q) * (K * q * ρ) ≤
        48 * (K * Q) * (8 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d * Γ.wires) :=
      Nat.mul_le_mul_left _ hW.le
    have h3 : 48 * (K * Q) * (8 * (4 ^ d * (Nat.clog 2 m * (d + 1) + d)) * d * Γ.wires) =
        49152 * (P * localConst m d * Γ.wires) := by
      rw [hlc, hKdef]; ring
    have h4 : 65536 * P * localConst m d * Γ.wires = 65536 * (P * localConst m d * Γ.wires) := by
      ring
    rw [h4]
    omega
  exact real_bound_sharp n H Γ.wires (localConst m d) hn2 hup hfin (localConst_pos hm hd)

/-- **Corollary 3 with the exponent of Theorem 20.**  The bound of `headline_sharp` for every
group `G` receiving a homomorphism `φ` from `A₅` and every predicate that is nonconstant on a
translate `t · φ(A₅)`. -/
theorem headline_sharp_hom (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G] (φ : A5 →* G) (t : G) (f : G → Bool),
      (∃ g g', f (t * φ g) ≠ f (t * φ g')) → ∀ Γ : GCircuit m (Fin n → G), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        (n : ℝ) ^ 2 / (2 ^ 17 * 9 ^ (1 + gamma) * (localConst m d : ℝ) *
          (Real.logb 2 n) ^ (1 + gamma)) ≤ (Γ.wires : ℝ) := by
  obtain ⟨n₀, h⟩ := headline_sharp m hm d hd
  refine ⟨max n₀ 1, ?_⟩
  intro n hn G _ φ t f hf Γ hloc hΓ
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let ψ : Fin (n' + 1) → A5 → G :=
    fun p a => if p.1 = 0 then t * φ a else φ a
  have hloc' := GCircuit.comap_local Γ hloc ψ
  have hprod : ∀ w : Fin (n' + 1) → A5,
      (List.ofFn (fun p => ψ p (w p))).prod = t * φ (List.ofFn w).prod := by
    intro w
    have e1 : List.ofFn (fun p : Fin (n' + 1) => ψ p (w p)) =
        (t * φ (w 0)) :: List.ofFn (fun i : Fin n' => φ (w i.succ)) := by
      rw [List.ofFn_succ]
      simp [ψ]
    rw [e1, List.prod_cons, List.ofFn_succ (f := w), List.prod_cons, map_mul, map_list_prod,
      List.map_ofFn, mul_assoc]
    rfl
  have hres := h (n' + 1) hn0 (fun a => f (t * φ a)) hf
    (Γ.comap (fun (w : Fin (n' + 1) → A5) p => ψ p (w p))) hloc'
    (fun w => by rw [GCircuit.comap_out, hΓ, hprod])
  rwa [GCircuit.comap_wires] at hres

end DepthThree

#print axioms DepthThree.core_sharp
#print axioms DepthThree.headline_sharp
#print axioms DepthThree.headline_sharp_hom
