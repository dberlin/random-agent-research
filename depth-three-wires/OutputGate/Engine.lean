import Mathlib
import Engine
import Restrict
import HeadlineLocal
import OutputGate.Algebra

/-!
# The engine with a polynomial output test

`engineP` is `engine` (Theorem 5) with condition (3) replaced by
"`p(top residue) ≠ 0` exactly when `x` is the label of `z`", for a polynomial `p` over `ZMod m`
of degree at most `Δ`.  The conclusion is
`2 ^ k ≤ (#{S ⊆ [k] : |S| ≤ a} + 1) ⌈log₂ m⌉ (m · nMW + 3) ^ Δ`.

The proof is the proof of `engine` up to the last step, where Lemma 7 is applied to the entrywise
matrix `p(D)` (`diag_of_gsplit_poly`).  `local_coreP` and `core_localP` are the corresponding
versions of `local_core` (Lemma 8 + engine) and `core_local`.
-/

namespace DepthThree

open Finset Polynomial

/-- **Engine with a polynomial output test.**  The hypotheses are those of `engine`, except that
the top gate applies a polynomial `pol` over `ZMod m` of degree at most `Δ` to its residue:
`pol(top residue) ≠ 0` exactly when `x` is the masked label of `z`.  If

`2 ^ (h-1) (2 ^ (h-1) - 1) (⌈log₂ m⌉ h |R| + k) + #dead ≤ (a + 1) q`

then `2 ^ k ≤ (#{S ⊆ [k] : |S| ≤ a} + 1) ⌈log₂ m⌉ (m · nMW + 3) ^ Δ`. -/
theorem engineP {m : ℕ} (hm : 2 ≤ m) {Ω : Type} (Γ : GCircuit m Ω) {h k q a : ℕ} (hh : 2 ≤ h)
    (alive : Fin k → Fin q → Bool)
    (w : (Fin k → Bool) → (Fin h → Fin k → Fin q → Bool) → Ω)
    (R : Finset (Fin Γ.nIW))
    (hrow : ∀ e ∈ R, ∀ x z z', Γ.iwFn e (w x z) = Γ.iwFn e (w x z'))
    (hcol : ∀ e, e ∉ R → ∃ l : Fin h, ∀ x x' z u,
      Γ.iwFn e (w x (Function.update z l u)) = Γ.iwFn e (w x' z))
    (pol : (ZMod m)[X]) {Δ : ℕ} (hpol : pol.natDegree ≤ Δ)
    (hdiag : ∀ x z, pol.eval (Γ.topRes (w x z)) ≠ 0 ↔ x = glabel alive z)
    (hE : 2 ^ (h - 1) * (2 ^ (h - 1) - 1) * (Nat.clog 2 m * (h * R.card) + k) + deadCount alive
      ≤ (a + 1) * q) :
    2 ^ k ≤ (smallSets k a + 1) * (Nat.clog 2 m * (m * Γ.nMW + 3) ^ Δ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hmℓ : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  let x₀ : Fin k → Bool := fun _ => false
  -- the party missed by a column wire
  have hcol' : ∀ e : Fin Γ.nIW, ∃ l : Fin h, e ∉ R → ∀ x x' z u,
      Γ.iwFn e (w x (Function.update z l u)) = Γ.iwFn e (w x' z) := by
    intro e
    by_cases he : e ∈ R
    · exact ⟨⟨0, by omega⟩, fun h' => absurd he h'⟩
    · obtain ⟨l, hl⟩ := hcol e he
      exact ⟨l, fun _ => hl⟩
  choose pe hpe using hcol'
  have hcx : ∀ e, e ∉ R → ∀ x z, Γ.iwFn e (w x z) = Γ.iwFn e (w x₀ z) := by
    intro e he x z
    have := hpe e he x x₀ z (z (pe e))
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
      if Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l then Γ.iwFn e (w x₀ z) else 0
  have hFupd : ∀ j l z u, F j l (Function.update z l u) = F j l z := by
    intro j l z u
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hc : Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l
    · rw [ite_eq_left hc, ite_eq_left hc]
      obtain ⟨-, heR, rfl⟩ := hc
      exact hpe e heR x₀ x₀ z u
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hbot : ∀ j x z, Γ.botRes (w x z) j =
      (∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inl j ∧ e ∈ R then Γ.iwFn e (w x z) else 0) +
        ∑ l, F j l z := by
    intro j x z
    have h1 : ∑ l, F j l z = ∑ e : Fin Γ.nIW,
        if Γ.iwDst e = Sum.inl j ∧ e ∉ R then Γ.iwFn e (w x₀ z) else 0 := by
      show ∑ l, ∑ e : Fin Γ.nIW,
        (if Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l then Γ.iwFn e (w x₀ z) else 0) = _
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
      · simp [hd, hR, hcx e hR x z]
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
  -- the diagonal matrix
  set E : Finset (Fin h → Fin k → Fin q → Bool) := univ.filter (fun z => ∀ l, c l z) with hEdef
  set Tset : Finset (Fin k → Bool) := E.image (glabel alive) with hTdef
  have hch : ∀ y : {y // y ∈ Tset}, ∃ z, z ∈ E ∧ glabel alive z = y.1 := by
    intro y
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 y.2
    exact ⟨z, hz, hzy⟩
  choose zσ hzσ using hch
  have hcE : ∀ z ∈ E, ∀ l, c l z := fun z hz => (Finset.mem_filter.1 hz).2
  have hbotT : ∀ j ∈ T, ∀ x, ∀ z ∈ E, Γ.botRes (w x z) j = Γ.botRes (w x z₁) j := by
    intro j hj x z hz
    rw [hbot, hbot]
    congr 1
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hA : Γ.iwDst e = Sum.inl j ∧ e ∈ R
      · rw [ite_eq_left hA, ite_eq_left hA]
        exact hrow e hA.2 x z z₁
      · rw [ite_eq_right hA, ite_eq_right hA]
    · exact Finset.sum_congr rfl (fun l _ => hcE z hz l j hj)
  have hbotU : ∀ j, j ∉ T → ∀ x z, Γ.botRes (w x z) j = Γ.botRes (w x₀ z) j := by
    intro j hj x z
    unfold GCircuit.botRes
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hd : Γ.iwDst e = Sum.inl j
    · rw [ite_eq_left hd, ite_eq_left hd]
      refine hcx e (fun heR => hj ?_) x z
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, heR, hd⟩
    · rw [ite_eq_right hd, ite_eq_right hd]
  have hsIW : ∀ (D : Fin Γ.nIW → Prop) [DecidablePred D], GSplit x₀ z₁ E
      (fun x z => ∑ e : Fin Γ.nIW, if D e then Γ.iwFn e (w x z) else 0) := by
    intro D _
    refine GSplit.sum _ _ (fun e _ => ?_)
    by_cases hDe : D e
    · simp only [ite_eq_left hDe]
      by_cases heR : e ∈ R
      · exact GSplit.ofX (fun x z _ => hrow e heR x z z₁)
      · exact GSplit.ofZ (fun x z => hcx e heR x z)
    · simp only [ite_eq_right hDe]
      exact GSplit.const 0
  have hsBW : ∀ (D : Fin Γ.nBW → Prop) [DecidablePred D], GSplit x₀ z₁ E
      (fun x z => ∑ e : Fin Γ.nBW,
        if D e then Γ.bwFn e (Γ.botRes (w x z) (Γ.bwSrc e)) else 0) := by
    intro D _
    refine GSplit.sum _ _ (fun e _ => ?_)
    by_cases hDe : D e
    · simp only [ite_eq_left hDe]
      by_cases hj : Γ.bwSrc e ∈ T
      · exact GSplit.ofX (fun x z hz => by rw [hbotT _ hj x z hz])
      · exact GSplit.ofZ (fun x z => by rw [hbotU _ hj x z])
    · simp only [ite_eq_right hDe]
      exact GSplit.const 0
  have hmid : ∀ v, GSplit x₀ z₁ E (fun x z => Γ.midRes (w x z) v) := by
    intro v
    unfold GCircuit.midRes
    exact (hsIW _).add (hsBW _)
  have htopL : GSplit x₀ z₁ E (fun x z => Γ.topLow (w x z)) := by
    unfold GCircuit.topLow
    exact ((hsIW _).add (hsBW _)).add (GSplit.const _)
  have hfin := diag_of_gsplit_poly (X := {y // y ∈ Tset}) Γ.mwSrc Γ.mwFn
    (fun v x => Γ.midRes (w x.1 z₁) v - Γ.midRes (w x₀ z₁) v)
    (fun v y => Γ.midRes (w x₀ (zσ y)) v)
    (fun x => Γ.topLow (w x.1 z₁) - Γ.topLow (w x₀ z₁))
    (fun y => Γ.topLow (w x₀ (zσ y)))
    (fun x y => Γ.topRes (w x.1 (zσ y)))
    (fun x y => by
      have e1 : Γ.topLow (w x.1 (zσ y)) =
          (Γ.topLow (w x.1 z₁) - Γ.topLow (w x₀ z₁)) + Γ.topLow (w x₀ (zσ y)) :=
        htopL.eq x.1 (hzσ y).1
      have e2 : ∀ v, Γ.midRes (w x.1 (zσ y)) v =
          (Γ.midRes (w x.1 z₁) v - Γ.midRes (w x₀ z₁) v) + Γ.midRes (w x₀ (zσ y)) v :=
        fun v => (hmid v).eq x.1 (hzσ y).1
      unfold GCircuit.topRes
      rw [e1]
      congr 1
      exact Finset.sum_congr rfl (fun e _ => by rw [e2]))
    pol hpol
    (fun x y => by
      rw [hdiag, (hzσ y).2]
      exact ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩)
  rw [Fintype.card_coe] at hfin
  have h2 : 2 ^ Tset.card ≤ 2 ^ (Nat.clog 2 m * (m * Γ.nMW + 3) ^ Δ) := by
    calc 2 ^ Tset.card ≤ m ^ ((Γ.nMW * m + 3) ^ Δ) := hfin
      _ ≤ (2 ^ Nat.clog 2 m) ^ ((Γ.nMW * m + 3) ^ Δ) := Nat.pow_le_pow_left hmℓ _
      _ = 2 ^ (Nat.clog 2 m * (Γ.nMW * m + 3) ^ Δ) := (pow_mul _ _ _).symm
      _ = _ := by rw [Nat.mul_comm Γ.nMW m]
  have h3 : Tset.card ≤ Nat.clog 2 m * (m * Γ.nMW + 3) ^ Δ :=
    (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  exact hcyl.trans (Nat.mul_le_mul_left _ h3)

/-- **Finite core for local input wires, polynomial output test.**  `Γ` has depth at most three
over `ZMod m` and every input wire reads at most `d` positions.  The inputs `W r x y` are described by the kinds `cls`:
constants, row positions (active only in slot `r`, where they depend only on `x`) and buffer
positions (depending only on one bit of `y`).  If `pol` of the top residue on `W r x y` is
nonzero exactly when `x` is the label of `y`, then `2 ^ k` is small, provided the numerical condition `hnum`
holds for the number `L` of wires reading an active row position. -/
theorem local_coreP {m : ℕ} (hm : 2 ≤ m) {ι S : Type} (Γ : GCircuit m (ι → S))
    {d k q ρ a : ℕ} (hd : 1 ≤ d) (hρ : 0 < ρ) (hloc : Γ.Local d)
    (cls : ι → PKind (d + 1) k q)
    (W : ℕ → (Fin k → Bool) → (Fin (d + 1) → Fin k → Fin q → Bool) → ι → S)
    (hconst : ∀ p, cls p = PKind.const → ∀ r x y x' y', W r x y p = W r x' y' p)
    (hrowz : ∀ p τ, cls p = PKind.row τ → ∀ r x y y', W r x y p = W r x y' p)
    (hrowx : ∀ p τ, cls p = PKind.row τ → ∀ r, τ ≠ r → ∀ x y x' y', W r x y p = W r x' y' p)
    (hbit : ∀ p l i j, cls p = PKind.bit l i j → ∀ r x y x' y', y l i j = y' l i j →
      W r x y p = W r x' y' p)
    (pol : (ZMod m)[X]) {Δ : ℕ} (hpol : pol.natDegree ≤ Δ)
    (hout : ∀ r < ρ, ∀ x y, pol.eval (Γ.topRes (W r x y)) ≠ 0 ↔ x = glabel (fun _ _ => true) y)
    (hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + k) + d * L ≤ (a + 1) * q) :
    2 ^ k ≤ (smallSets k a + 1) * (Nat.clog 2 m * (m * Γ.nMW + 3) ^ Δ) := by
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
  refine engineP hm Γ (h := d + 1) (by omega) alive (fun x z => W r x (mask alive z)) R ?_ ?_
    pol hpol ?_ ?_
  · intro e he x z z'
    refine hPdep e _ _ (fun p hp => ?_)
    cases hcl : cls p with
    | const => exact hconst p hcl r x _ x _
    | row τ => exact hrowz p τ hcl r x _ _
    | bit l i j =>
      refine hbit p l i j hcl r x _ x _ ?_
      have hdd : alive i j = false := by
        simp only [alive, decide_eq_false_iff_not, not_not]
        exact ⟨e, he, p, hp, by simp [PKind.pairOf, hcl]⟩
      simp [mask, hdd]
  · intro e he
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
    refine ⟨l, fun x x' z u => hPdep e _ _ (fun p hp => ?_)⟩
    cases hcl : cls p with
    | const => exact hconst p hcl r _ _ _ _
    | row τ => exact hrowx p τ hcl r (fun hτ => hnr p hp (by rw [hcl, hτ])) _ _ _ _
    | bit l' i j =>
      refine hbit p l' i j hcl r _ _ _ _ ?_
      have hne : l' ≠ l := by
        rintro rfl
        exact hl (mem_image.2 ⟨p, hp, by simp [PKind.partyOf, hcl]⟩)
      simp [mask, Function.update_of_ne hne]
  · intro x z
    rw [hout r hr, glabel_mask (by omega)]
  · have h1 := hnum R.card hρR
    simp only [Nat.add_sub_cancel]
    exact (Nat.add_le_add_left hdead _).trans h1

/-- Finite core for circuits whose input wires read at most `d` letters and whose output gate
applies a polynomial test of degree at most `Δ`. -/
theorem core_localP {m n : ℕ} (hm : 2 ≤ m) {G : Type} [Group G] {C : Set G} (hC : GoodClass G C)
    (hS : SplitTwo G C) (H d lv ρ q a : ℕ) (hd : 1 ≤ d) (hlv : d + 1 ≤ pell lv) (hρ : 0 < ρ)
    (hn : 1 + pell H * 2 ^ H * (2 + 2 * ρ + 2 * (q * (2 * (pell lv * 2 ^ lv)))) ≤ n)
    (f : G → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : GCircuit m (Fin n → G)) (hloc : Γ.Local d)
    (pol : (ZMod m)[X]) {Δ : ℕ} (hpol : pol.natDegree ≤ Δ)
    (hΓ : ∀ w, Γ.outP pol w = f (List.ofFn w).prod)
    (hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + pell H) + d * L ≤ (a + 1) * q) :
    2 ^ pell H ≤ (smallSets (pell H) a + 1) * (Nat.clog 2 m * (m * Γ.nMW + 3) ^ Δ) := by
  classical
  obtain ⟨g, c, hc, hg, hgc⟩ := exists_separating hC f hf Γ.negate
  obtain ⟨cell, hcell⟩ := exists_skeleton hC hS H (d + 1) lv ρ q n (by omega) hlv hn g c hc
  refine local_coreP hm Γ hd hρ hloc (fun p => (cell p).cls)
    (fun r x y p => (cell p).eval r x y) ?_ ?_ ?_ ?_ pol hpol ?_ hnum
  · intro p hp r x y x' y'
    exact LCell.eval_of_const hp r x y x' y'
  · intro p τ hp r x y y'
    exact LCell.eval_of_row hp r x y y'
  · intro p τ hp r hτ x y x' y'
    exact LCell.eval_of_row_ne hp r hτ x y x' y'
  · intro p l i j hp r x y x' y' hy
    exact LCell.eval_of_bit hp r x y x' y' hy
  · intro r hr x y
    show pol.eval (Γ.topRes (fun p => (cell p).eval r x y)) ≠ 0 ↔ _
    have hout := hΓ (fun p => (cell p).eval r x y)
    rw [hcell r hr x y] at hout
    unfold GCircuit.outP at hout
    by_cases hxy : x = glabel (fun _ _ => true) y
    · rw [ite_eq_left hxy, hgc] at hout
      exact ⟨fun _ => hxy, fun _ => xor_decide_eq_not hout⟩
    · rw [ite_eq_right hxy, mul_one, hg] at hout
      exact ⟨fun h => absurd h (xor_decide_eq_self hout), fun h => absurd h hxy⟩

end DepthThree
