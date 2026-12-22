import Mathlib
import Engine
import Kinds
import Restrict

/-!
# The engine with a programmable family

`engine` of `Engine.lean` runs a circuit on a family `w x z` and uses the hypothesis that the top
residue is nonzero exactly when `x` is the label of `z`.  The proof has two independent halves:

* the *fibre*: from the input wires alone (row wires, which do not see the buffers, and the other
  wires, which see neither the row part nor one whole party) it produces a set `E` of buffers on
  which many labels occur and on which every gate residue splits as a function of the row part
  plus a function of the buffers;
* the *diagonal*: any square array of inputs drawn from `E` on which the top residue is nonzero
  exactly on the diagonal has few rows.

`engine_gen` states the two halves separately, for a family `w ξ z` whose row part `ξ` ranges
over an arbitrary type.  The set `E` depends only on the wires, not on `ξ`; this is what the proof
of the smaller exponent needs, where the row part contains a programming of the cells that is
chosen only after `E` is known.  `local_core_gen` is the corresponding form of `local_core`.
-/

namespace DepthThree

open Finset

/-- **Engine, fibre and diagonal separately.**  `Γ` has depth at most three over `ZMod m`.  On the
family `w ξ z`, the wires in `R` do not depend on the buffers `z`, and every other input wire
depends neither on `ξ` nor on one whole party.  Then there is a set `E` of buffers, independent of
`ξ`, such that

* if `2 ^ (h-1) (2 ^ (h-1) - 1) (⌈log₂ m⌉ h |R| + k) + #dead ≤ (a + 1) q` then `E` carries at least
  `2 ^ k / (smallSets k a + 1)` masked labels;
* for every finite type `X`, every `ι : X → Ξ` and every choice `zσ : X → E` such that the top
  residue on `w (ι x) (zσ y)` is nonzero exactly when `x = y`, we have
  `|X| ≤ ⌈log₂ m⌉ (m · nMW + 2)`. -/
theorem engine_gen {m : ℕ} (hm : 2 ≤ m) {Ω : Type} (Γ : GCircuit m Ω) {h k q a : ℕ} (hh : 2 ≤ h)
    (alive : Fin k → Fin q → Bool) {Ξ : Type} [Nonempty Ξ]
    (w : Ξ → (Fin h → Fin k → Fin q → Bool) → Ω)
    (R : Finset (Fin Γ.nIW))
    (hrow : ∀ e ∈ R, ∀ ξ z z', Γ.iwFn e (w ξ z) = Γ.iwFn e (w ξ z'))
    (hcol : ∀ e, e ∉ R → ∃ l : Fin h, ∀ ξ ξ' z u,
      Γ.iwFn e (w ξ (Function.update z l u)) = Γ.iwFn e (w ξ' z))
    (hE : 2 ^ (h - 1) * (2 ^ (h - 1) - 1) * (Nat.clog 2 m * (h * R.card) + k) + deadCount alive
      ≤ (a + 1) * q) :
    ∃ E : Finset (Fin h → Fin k → Fin q → Bool),
      2 ^ k ≤ (smallSets k a + 1) * (E.image (glabel alive)).card ∧
      ∀ (X : Type) [Fintype X] (ι : X → Ξ) (zσ : X → Fin h → Fin k → Fin q → Bool),
        (∀ y, zσ y ∈ E) → (∀ x y, Γ.topRes (w (ι x) (zσ y)) ≠ 0 ↔ x = y) →
        Fintype.card X ≤ Nat.clog 2 m * (m * Γ.nMW + 2) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hmℓ : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  obtain ⟨ξ₀⟩ := ‹Nonempty Ξ›
  -- the party missed by a column wire
  have hcol' : ∀ e : Fin Γ.nIW, ∃ l : Fin h, e ∉ R → ∀ ξ ξ' z u,
      Γ.iwFn e (w ξ (Function.update z l u)) = Γ.iwFn e (w ξ' z) := by
    intro e
    by_cases he : e ∈ R
    · exact ⟨⟨0, by omega⟩, fun h' => absurd he h'⟩
    · obtain ⟨l, hl⟩ := hcol e he
      exact ⟨l, fun _ => hl⟩
  choose pe hpe using hcol'
  have hcx : ∀ e, e ∉ R → ∀ ξ z, Γ.iwFn e (w ξ z) = Γ.iwFn e (w ξ₀ z) := by
    intro e he ξ z
    have := hpe e he ξ ξ₀ z (z (pe e))
    rwa [Function.update_eq_self] at this
  -- touched bottom gates
  let T : Finset (Fin Γ.nB) := univ.filter (fun j => ∃ e ∈ R, Γ.iwDst e = Sum.inl j)
  have hT : T.card ≤ R.card := by
    rw [← Finset.card_image_of_injective T
      (Sum.inl_injective : Function.Injective (Sum.inl : Fin Γ.nB → Fin Γ.nB ⊕ Fin Γ.nM ⊕ Unit))]
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := R) (f := Γ.iwDst))
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨e, he1, he2⟩ := (Finset.mem_filter.1 hj).2
    exact Finset.mem_image.2 ⟨e, he1, he2⟩
  -- the column part of a bottom residue, party by party
  let F : Fin Γ.nB → Fin h → (Fin h → Fin k → Fin q → Bool) → ZMod m := fun j l z =>
    ∑ e : Fin Γ.nIW,
      if Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l then Γ.iwFn e (w ξ₀ z) else 0
  have hFupd : ∀ j l z u, F j l (Function.update z l u) = F j l z := by
    intro j l z u
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hc : Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l
    · rw [ite_eq_left hc, ite_eq_left hc]
      obtain ⟨-, heR, rfl⟩ := hc
      exact hpe e heR ξ₀ ξ₀ z u
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hbot : ∀ j ξ z, Γ.botRes (w ξ z) j =
      (∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inl j ∧ e ∈ R then Γ.iwFn e (w ξ z) else 0) +
        ∑ l, F j l z := by
    intro j ξ z
    have h1 : ∑ l, F j l z = ∑ e : Fin Γ.nIW,
        if Γ.iwDst e = Sum.inl j ∧ e ∉ R then Γ.iwFn e (w ξ₀ z) else 0 := by
      show ∑ l, ∑ e : Fin Γ.nIW,
        (if Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l then Γ.iwFn e (w ξ₀ z) else 0) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hA : Γ.iwDst e = Sum.inl j ∧ e ∉ R
      · rw [ite_eq_left hA]
        have : ∀ l, (Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l) ↔ pe e = l :=
          fun l => ⟨fun hl => hl.2.2, fun hl => ⟨hA.1, hA.2, hl⟩⟩
        simp only [this]
        rw [Finset.sum_ite_eq]
        simp
      · rw [ite_eq_right hA]
        refine Finset.sum_eq_zero (fun l _ => ?_)
        rw [ite_eq_right (fun hl => hA ⟨hl.1, hl.2.1⟩)]
    rw [h1, ← Finset.sum_add_distrib]
    unfold GCircuit.botRes
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hd : Γ.iwDst e = Sum.inl j
    · by_cases hR : e ∈ R
      · simp [hd, hR]
      · simp [hd, hR, hcx e hR ξ z]
    · simp [hd]
  -- the popular fibre
  have : Nonempty (Fin h → Fin k → Fin q → Bool) := ⟨fun _ _ _ => false⟩
  obtain ⟨z₁, hz₁⟩ := exists_large_fiber_fin
    (fun (z : Fin h → Fin k → Fin q → Bool) (p : {j // j ∈ T} × Fin h) => F p.1.1 p.2 z)
  let c : Fin h → (Fin h → Fin k → Fin q → Bool) → Prop :=
    fun l z => ∀ j ∈ T, F j l z = F j l z₁
  have hc : ∀ l z u, c l (Function.update z l u) ↔ c l z := by
    intro l z u
    simp only [c, hFupd]
  have hEeq : (univ.filter (fun z : Fin h → Fin k → Fin q → Bool =>
      (fun (p : {j // j ∈ T} × Fin h) => F p.1.1 p.2 z) =
        (fun (p : {j // j ∈ T} × Fin h) => F p.1.1 p.2 z₁))) =
      univ.filter (fun z => ∀ l, c l z) := by
    refine Finset.filter_congr (fun z _ => ?_)
    constructor
    · intro hz l j hj
      exact congrFun hz (⟨j, hj⟩, l)
    · intro hz
      funext p
      exact hz p.2 p.1.1 p.1.2
  rw [hEeq] at hz₁
  have hcardZ : Fintype.card (Fin h → Fin k → Fin q → Bool) = 2 ^ (h * (k * q)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul, ← pow_mul]
    ring_nf
  have hcardT : Fintype.card ({j // j ∈ T} × Fin h → ZMod m) = m ^ (T.card * h) := by
    simp [ZMod.card]
  rw [hcardZ, hcardT] at hz₁
  -- many labels on the fibre
  have hN : 2 ≤ 2 ^ (h - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : m ^ (T.card * h) * 2 ^ k ≤ 2 ^ (Nat.clog 2 m * (h * R.card) + k) := by
    calc m ^ (T.card * h) * 2 ^ k ≤ (2 ^ Nat.clog 2 m) ^ (T.card * h) * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmℓ _)
      _ = 2 ^ (Nat.clog 2 m * (T.card * h) + k) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _
            (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hT)) _)
  have hD : (m ^ (T.card * h) * 2 ^ k) ^ 2 ^ (h - 1) *
      (2 ^ (h - 1) - 1) ^ ((a + 1) * q - deadCount alive) ≤
        (2 ^ (h - 1)) ^ ((a + 1) * q - deadCount alive) :=
    engine_arith hN hX (by omega)
  have hcyl := cylinder_labels (a := a) (by omega : 1 ≤ h) alive c hc hz₁ hD
  set E : Finset (Fin h → Fin k → Fin q → Bool) := univ.filter (fun z => ∀ l, c l z) with hEdef
  refine ⟨E, hcyl, ?_⟩
  -- the diagonal matrix
  intro X _ ι zσ hzE hdiag
  have hcE : ∀ z ∈ E, ∀ l, c l z := fun z hz => (Finset.mem_filter.1 hz).2
  have hbotT : ∀ j ∈ T, ∀ ξ, ∀ z ∈ E, Γ.botRes (w ξ z) j = Γ.botRes (w ξ z₁) j := by
    intro j hj ξ z hz
    rw [hbot, hbot]
    congr 1
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hA : Γ.iwDst e = Sum.inl j ∧ e ∈ R
      · rw [ite_eq_left hA, ite_eq_left hA]
        exact hrow e hA.2 ξ z z₁
      · rw [ite_eq_right hA, ite_eq_right hA]
    · exact Finset.sum_congr rfl (fun l _ => hcE z hz l j hj)
  have hbotU : ∀ j, j ∉ T → ∀ ξ z, Γ.botRes (w ξ z) j = Γ.botRes (w ξ₀ z) j := by
    intro j hj ξ z
    unfold GCircuit.botRes
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hd : Γ.iwDst e = Sum.inl j
    · rw [ite_eq_left hd, ite_eq_left hd]
      refine hcx e (fun heR => hj ?_) ξ z
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, heR, hd⟩
    · rw [ite_eq_right hd, ite_eq_right hd]
  have hsIW : ∀ (D : Fin Γ.nIW → Prop) [DecidablePred D], GSplit ξ₀ z₁ E
      (fun ξ z => ∑ e : Fin Γ.nIW, if D e then Γ.iwFn e (w ξ z) else 0) := by
    intro D _
    refine GSplit.sum _ _ (fun e _ => ?_)
    by_cases hDe : D e
    · simp only [ite_eq_left hDe]
      by_cases heR : e ∈ R
      · exact GSplit.ofX (fun ξ z _ => hrow e heR ξ z z₁)
      · exact GSplit.ofZ (fun ξ z => hcx e heR ξ z)
    · simp only [ite_eq_right hDe]
      exact GSplit.const 0
  have hsBW : ∀ (D : Fin Γ.nBW → Prop) [DecidablePred D], GSplit ξ₀ z₁ E
      (fun ξ z => ∑ e : Fin Γ.nBW,
        if D e then Γ.bwFn e (Γ.botRes (w ξ z) (Γ.bwSrc e)) else 0) := by
    intro D _
    refine GSplit.sum _ _ (fun e _ => ?_)
    by_cases hDe : D e
    · simp only [ite_eq_left hDe]
      by_cases hj : Γ.bwSrc e ∈ T
      · exact GSplit.ofX (fun ξ z hz => by rw [hbotT _ hj ξ z hz])
      · exact GSplit.ofZ (fun ξ z => by rw [hbotU _ hj ξ z])
    · simp only [ite_eq_right hDe]
      exact GSplit.const 0
  have hmid : ∀ v, GSplit ξ₀ z₁ E (fun ξ z => Γ.midRes (w ξ z) v) := by
    intro v
    unfold GCircuit.midRes
    exact (hsIW _).add (hsBW _)
  have htopL : GSplit ξ₀ z₁ E (fun ξ z => Γ.topLow (w ξ z)) := by
    unfold GCircuit.topLow
    exact ((hsIW _).add (hsBW _)).add (GSplit.const _)
  have hfin := diag_of_gsplit (X := X) Γ.mwSrc Γ.mwFn
    (fun v x => Γ.midRes (w (ι x) z₁) v - Γ.midRes (w ξ₀ z₁) v)
    (fun v y => Γ.midRes (w ξ₀ (zσ y)) v)
    (fun x => Γ.topLow (w (ι x) z₁) - Γ.topLow (w ξ₀ z₁))
    (fun y => Γ.topLow (w ξ₀ (zσ y)))
    (fun x y => Γ.topRes (w (ι x) (zσ y)))
    (fun x y => by
      have e1 : Γ.topLow (w (ι x) (zσ y)) =
          (Γ.topLow (w (ι x) z₁) - Γ.topLow (w ξ₀ z₁)) + Γ.topLow (w ξ₀ (zσ y)) :=
        htopL.eq (ι x) (hzE y)
      have e2 : ∀ v, Γ.midRes (w (ι x) (zσ y)) v =
          (Γ.midRes (w (ι x) z₁) v - Γ.midRes (w ξ₀ z₁) v) + Γ.midRes (w ξ₀ (zσ y)) v :=
        fun v => (hmid v).eq (ι x) (hzE y)
      unfold GCircuit.topRes
      rw [e1]
      congr 1
      exact Finset.sum_congr rfl (fun e _ => by rw [e2]))
    hdiag
  have h2 : 2 ^ Fintype.card X ≤ 2 ^ (Nat.clog 2 m * (m * Γ.nMW + 2)) := by
    calc 2 ^ Fintype.card X ≤ m ^ (Γ.nMW * m + 2) := hfin
      _ ≤ (2 ^ Nat.clog 2 m) ^ (Γ.nMW * m + 2) := Nat.pow_le_pow_left hmℓ _
      _ = 2 ^ (Nat.clog 2 m * (Γ.nMW * m + 2)) := (pow_mul _ _ _).symm
      _ = _ := by rw [Nat.mul_comm Γ.nMW m]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

/-- **Local input wires, programmable family.**  The form of `local_core` for `engine_gen`.  The
inputs `W r ξ y` are described by the kinds `cls`: constants, row positions (active only in slot
`r`, where they may depend on `ξ` but not on `y`) and buffer positions (depending only on one bit
of `y`).  There are an offset `r < ρ` and a set of dead places, depending only on the circuit and
on `cls`, and a set `E` of buffers such that `E` carries many masked labels and every array drawn
from `E` that is diagonal for the top residue has at most `⌈log₂ m⌉ (m · nMW + 2)` rows. -/
theorem local_core_gen {m : ℕ} (hm : 2 ≤ m) {ι S : Type} (Γ : GCircuit m (ι → S))
    {d k q ρ a : ℕ} (hd : 1 ≤ d) (hρ : 0 < ρ) (hloc : Γ.Local d)
    (cls : ι → PKind (d + 1) k q) {Ξ : Type} [Nonempty Ξ]
    (W : ℕ → Ξ → (Fin (d + 1) → Fin k → Fin q → Bool) → ι → S)
    (hconst : ∀ p, cls p = PKind.const → ∀ r ξ y ξ' y', W r ξ y p = W r ξ' y' p)
    (hrowz : ∀ p τ, cls p = PKind.row τ → ∀ r ξ y y', W r ξ y p = W r ξ y' p)
    (hrowx : ∀ p τ, cls p = PKind.row τ → ∀ r, τ ≠ r → ∀ ξ y ξ' y', W r ξ y p = W r ξ' y' p)
    (hbit : ∀ p l i j, cls p = PKind.bit l i j → ∀ r ξ y ξ' y', y l i j = y' l i j →
      W r ξ y p = W r ξ' y' p)
    (hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + k) + d * L ≤ (a + 1) * q) :
    ∃ r < ρ, ∃ alive : Fin k → Fin q → Bool, ∃ E : Finset (Fin (d + 1) → Fin k → Fin q → Bool),
      2 ^ k ≤ (smallSets k a + 1) * (E.image (glabel alive)).card ∧
      ∀ (X : Type) [Fintype X] (ι' : X → Ξ) (zσ : X → Fin (d + 1) → Fin k → Fin q → Bool),
        (∀ y, zσ y ∈ E) → (∀ x y, Γ.topRes (W r (ι' x) (mask alive (zσ y))) ≠ 0 ↔ x = y) →
        Fintype.card X ≤ Nat.clog 2 m * (m * Γ.nMW + 2) := by
  classical
  choose P hPcard hPdep using hloc
  -- the offset
  obtain ⟨r, hr, hsel⟩ := exists_small_fiber (α := Σ e : Fin Γ.nIW, {p // p ∈ P e})
    (fun a => (cls a.2.1).rowOf) ρ hρ
  have hcardα : Fintype.card (Σ e : Fin Γ.nIW, {p // p ∈ P e}) ≤ d * Γ.nIW := by
    rw [Fintype.card_sigma]
    calc ∑ e, Fintype.card {p // p ∈ P e} = ∑ e, (P e).card := by simp
      _ ≤ ∑ _e : Fin Γ.nIW, d := Finset.sum_le_sum (fun e _ => hPcard e)
      _ = d * Γ.nIW := by simp [mul_comm]
  let R : Finset (Fin Γ.nIW) := univ.filter (fun e => ∃ p ∈ P e, cls p = PKind.row r)
  have hR : R.card ≤ (univ.filter (fun a : Σ e : Fin Γ.nIW, {p // p ∈ P e} =>
      (cls a.2.1).rowOf = some r)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := Sigma.fst))
    intro e he
    obtain ⟨p, hp, hcl⟩ := (mem_filter.1 he).2
    exact mem_image.2 ⟨⟨e, ⟨p, hp⟩⟩, mem_filter.2 ⟨mem_univ _, by simp [PKind.rowOf, hcl]⟩, rfl⟩
  have hρR : ρ * R.card ≤ d * Γ.nIW := (Nat.mul_le_mul_left _ hR).trans (hsel.trans hcardα)
  -- the dead places
  let alive : Fin k → Fin q → Bool :=
    fun i j => decide (¬ ∃ e ∈ R, ∃ p ∈ P e, (cls p).pairOf = some (i, j))
  have hdead : deadCount alive ≤ d * R.card := by
    unfold deadCount
    have hsub : (univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).image some ⊆
        R.biUnion (fun e => (P e).image (fun p => (cls p).pairOf)) := by
      intro o ho
      obtain ⟨pr, hpr, rfl⟩ := mem_image.1 ho
      have h1 := (mem_filter.1 hpr).2
      simp only [alive, decide_eq_false_iff_not, not_not] at h1
      obtain ⟨e, he, p, hp, hpp⟩ := h1
      exact mem_biUnion.2 ⟨e, he, mem_image.2 ⟨p, hp, hpp⟩⟩
    calc (univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).card
        = ((univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).image some).card :=
          (card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ (R.biUnion (fun e => (P e).image (fun p => (cls p).pairOf))).card := card_le_card hsub
      _ ≤ ∑ e ∈ R, ((P e).image (fun p => (cls p).pairOf)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ R, d := sum_le_sum (fun e _ => card_image_le.trans (hPcard e))
      _ = d * R.card := by simp [mul_comm]
  have hnum' : 2 ^ (d + 1 - 1) * (2 ^ (d + 1 - 1) - 1) *
      (Nat.clog 2 m * ((d + 1) * R.card) + k) + deadCount alive ≤ (a + 1) * q := by
    have h1 := hnum R.card hρR
    simp only [Nat.add_sub_cancel]
    exact (Nat.add_le_add_left hdead _).trans h1
  have hrow' : ∀ e ∈ R, ∀ (ξ : Ξ) (z z' : Fin (d + 1) → Fin k → Fin q → Bool),
      Γ.iwFn e (W r ξ (mask alive z)) = Γ.iwFn e (W r ξ (mask alive z')) := by
    intro e he ξ z z'
    refine hPdep e _ _ (fun p hp => ?_)
    cases hcl : cls p with
    | const => exact hconst p hcl r ξ _ ξ _
    | row τ => exact hrowz p τ hcl r ξ _ _
    | bit l i j =>
      refine hbit p l i j hcl r ξ _ ξ _ ?_
      have hdd : alive i j = false := by
        simp only [alive, decide_eq_false_iff_not, not_not]
        exact ⟨e, he, p, hp, by simp [PKind.pairOf, hcl]⟩
      simp [mask, hdd]
  have hcol' : ∀ e, e ∉ R → ∃ l : Fin (d + 1), ∀ (ξ ξ' : Ξ) (z : Fin (d + 1) → Fin k → Fin q → Bool) u,
      Γ.iwFn e (W r ξ (mask alive (Function.update z l u))) = Γ.iwFn e (W r ξ' (mask alive z)) := by
    intro e he
    have hnr : ∀ p ∈ P e, cls p ≠ PKind.row r :=
      fun p hp hcl => he (mem_filter.2 ⟨mem_univ _, p, hp, hcl⟩)
    obtain ⟨l, hl⟩ : ∃ l : Fin (d + 1), some l ∉ (P e).image (fun p => (cls p).partyOf) := by
      by_contra hcon
      push Not at hcon
      have hsub : (univ : Finset (Fin (d + 1))).image some ⊆
          (P e).image (fun p => (cls p).partyOf) := by
        intro o ho
        obtain ⟨l, -, rfl⟩ := mem_image.1 ho
        exact hcon l
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin] at h1
      have h2 := (card_image_le (s := P e) (f := fun p => (cls p).partyOf)).trans (hPcard e)
      omega
    refine ⟨l, fun ξ ξ' z u => hPdep e _ _ (fun p hp => ?_)⟩
    cases hcl : cls p with
    | const => exact hconst p hcl r _ _ _ _
    | row τ => exact hrowx p τ hcl r (fun hτ => hnr p hp (by rw [hcl, hτ])) _ _ _ _
    | bit l' i j =>
      refine hbit p l' i j hcl r _ _ _ _ ?_
      have hne : l' ≠ l := by
        rintro rfl
        exact hl (mem_image.2 ⟨p, hp, by simp [PKind.partyOf, hcl]⟩)
      simp [mask, Function.update_of_ne hne]
  obtain ⟨E, hlab, hdiag⟩ := engine_gen hm Γ (h := d + 1) (by omega) alive
    (fun ξ z => W r ξ (mask alive z)) R hrow' hcol' hnum'
  exact ⟨r, hr, alive, E, hlab, fun X _ ι' zσ hzE hd' => hdiag X ι' zσ hzE hd'⟩

end DepthThree

#print axioms DepthThree.engine_gen
#print axioms DepthThree.local_core_gen
