module

public import LookupProfile
public import LookupRowBound

@[expose] public section

namespace PrimeLookup

open Finset

/-- Number of squarefree monomials of degree at most `d`, including the constant. -/
def lookupR (m d : ℕ) : ℕ := ∑ k ∈ range (d + 1), m.choose k

variable {α β ι U Y K B : Type*} {p E r m : ℕ}

theorem lookupR_card (α : Type*) [Fintype α] (d : ℕ) :
    Fintype.card {R : Finset α // R.card ≤ d} = lookupR (Fintype.card α) d := by
  classical
  rw [Fintype.card_subtype, lookupR]
  simpa only [← powerset_univ (α := α), ← powersetCard_eq_filter, card_powersetCard,
    card_univ, mem_range, Nat.lt_succ_iff] using
    (sum_card_fiberwise_eq_card_filter (univ : Finset (Finset α)) (range (d + 1)) Finset.card).symm

/-- Every nonempty support is the image of an `r`-tuple, allowing repetition. -/
theorem lookupR_le {d : ℕ} (hd : d ≤ r) : lookupR m d ≤ 1 + m ^ r := by
  classical
  let cover : Option (Fin r → Fin m) → Finset (Fin m) :=
    fun t => t.elim ∅ (fun f => univ.image f)
  have h : (univ.filter fun R : Finset (Fin m) => R.card ≤ d).card ≤
      (univ : Finset (Option (Fin r → Fin m))).card := by
    apply card_le_card_of_surjOn cover
    intro R hR
    have hle := (mem_filter.mp hR).2.trans hd
    rcases R.eq_empty_or_nonempty with h | h
    · exact ⟨none, mem_univ _, h.symm⟩
    let _ : Nonempty R := h.to_subtype
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card R ≤ Fintype.card (Fin r) by simpa using hle)
    refine ⟨some (fun i => (Function.invFun e i).val), mem_univ _, ?_⟩
    change univ.image (fun i => (Function.invFun e i).val) = R
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact (Function.invFun e i).property
    intro ha
    exact mem_image.mpr ⟨e ⟨a, ha⟩, mem_univ _, by rw [Function.leftInverse_invFun e.injective]⟩
  simpa only [← Fintype.card_subtype, lookupR_card, Fintype.card_fin, card_univ,
    Fintype.card_option, Fintype.card_fun, Nat.add_comm 1] using h

/-- A slot is a single base-`p` digit, not a whole residue. -/
def lookupDegree (p : ℕ) (es : List ℕ+) (s : ℕ) := upperT p es + s * upperL p es - 1

private abbrev Slot (α : Type*) (p E : ℕ) (es : List ℕ+) :=
  Σ s : Fin E, {R : Finset α // R.card ≤ lookupDegree p es s}

private def coeffDigit (hp : p.Prime) (b : ℤ) (s : ℕ) : Fin p :=
  let h : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  ⟨(b / (p : ℤ) ^ s % p).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ h.ne')).mpr (Int.emod_lt_of_pos _ h)⟩

private theorem digits_sum (hp : p.Prime) (b : ℤ) (E : ℕ) :
    (∑ s : Fin E, (p : ℤ) ^ (s : ℕ) * (coeffDigit hp b s).val) +
      (p : ℤ) ^ E * (b / (p : ℤ) ^ E) = b := by
  induction E with
  | zero => simp
  | succ E ih =>
    have h : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    rw [Fin.sum_univ_castSucc, add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last, coeffDigit,
      Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne'), pow_succ,
      ← Int.ediv_ediv_of_nonneg (pow_nonneg h.le E), mul_assoc, ← mul_add,
      Int.emod_add_mul_ediv]
    simpa only [coeffDigit, Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')] using ih

private def recover (es : List ℕ+) (digits : Slot α p E es → Fin p) (R : Finset α) : ℤ :=
  ∑ s : Fin E, (p : ℤ) ^ (s : ℕ) *
    if h : R.card ≤ lookupDegree p es s then ((digits ⟨s, R, h⟩).val : ℤ) else 0

private theorem recover_coeff (hp : p.Prime) (es : List ℕ+) (b : Finset α → ℤ)
    (hd : ∀ R s, lookupDegree p es s < R.card → (p : ℤ) ^ (s + 1) ∣ b R) (R : Finset α) :
    (recover es (E := E) (fun t => coeffDigit hp (b t.2.val) t.1) R : ZMod (p ^ E)) = b R := by
  have h : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have he : recover es (E := E) (fun t => coeffDigit hp (b t.2.val) t.1) R =
      ∑ s : Fin E, (p : ℤ) ^ (s : ℕ) * (coeffDigit hp (b R) s).val := by
    apply sum_congr rfl
    intro s _
    by_cases hs : R.card ≤ lookupDegree p es s
    · rw [dite_eq_left hs]
    rw [dite_eq_right hs]
    obtain ⟨k, hk⟩ := hd R s (lt_of_not_ge hs)
    simp only [coeffDigit, hk, pow_succ, mul_assoc,
      Int.mul_ediv_cancel_left _ (pow_ne_zero (s : ℕ) h.ne'), Int.mul_emod_right,
      Int.toNat_zero, Nat.cast_zero]
  have ht := congrArg (fun z : ℤ => (z : ZMod (p ^ E))) (digits_sum hp (b R) E)
  rw [he]
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero] using ht

/-- The actual fixed-restriction row: the `α` inputs vary with the free address,
the `β` inputs do not. The final residue test need not be a single-residue test. -/
def upperRow (g : ZMod (p ^ E) → B) (w : ι → ℤ) (S : Finset ι) (c : ℤ)
    (f : ι → (α ⊕ β → Bool) → Bool) (z : U → α → Bool) (u : β → Bool) (a : U) : B :=
  g ((c : ZMod (p ^ E)) + ∑ i ∈ S, (w i : ZMod (p ^ E)) * (f i (Sum.elim (z a) u)).toNat)

variable [Fintype α] [Fintype K] [Fintype U] [Fintype Y] [DecidableEq B]

/-- Lemma 4, exact digit cost. `known` lists possible joint assignments of
functions, not necessarily distinct. The unknown constants need no size bound. -/
theorem upperRow_support (hp : p.Prime) {es : List ℕ+}
    (g : ZMod (p ^ E) → B) (w : ι → ℤ) (S : Finset ι) (c : ℤ)
    (f : ι → (α ⊕ β → Bool) → Bool) (hf : ∀ i ∈ S, UpperSignal p (α ⊕ β) es (f i))
    (known : K → U → α → Bool) (rows : Y → U → B)
    (hrows : ∀ y, ∃ k u, rows y = upperRow g w S c f (known k) u) :
    (univ.image rows).card ≤ Fintype.card K * p ^
      (∑ s : Fin E, lookupR (Fintype.card α) (lookupDegree p es s)) := by
  classical
  let base (z : α → Bool) : ℤ := c + ∑ i ∈ S, w i * (f i (Sum.elim z (fun _ => false))).toNat
  let decode (t : K × (Slot α p E es → Fin p)) (a : U) : B :=
    let z := known t.1 a
    g ((base z : ZMod (p ^ E)) + ∑ R : Finset α, (recover es t.2 R : ZMod (p ^ E)) *
      ((∏ i ∈ R, ((z i).toNat : ℤ)) : ℤ))
  have h : (univ.image rows).card ≤ (univ : Finset (K × (Slot α p E es → Fin p))).card := by
    apply card_le_card_of_surjOn decode
    intro row hr
    obtain ⟨y, _, rfl⟩ := mem_image.mp hr
    obtain ⟨k, u, hy⟩ := hrows y
    obtain ⟨b, he, hd⟩ := upper_affine_change hp w S c f hf u (fun _ => false)
    refine ⟨(k, fun t => coeffDigit hp (b t.2.val) t.1), mem_univ _, ?_⟩
    rw [hy]
    funext a
    apply congrArg g
    dsimp only [decode, upperRow]
    simp_rw [recover_coeff hp es b hd]
    have he' := congrArg (fun n : ℤ => (n : ZMod (p ^ E))) (he (known k a))
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at he'
    unfold base
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp he').symm
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Slot, Fintype.card_sigma, lookupR_card] using h

variable {I : Type*} [DecidableEq I] [DecidableEq U]

/-- Exact support of the sign rows used by the lookup correlation estimate,
bounded using only the lower codebook and the upper circuit. -/
theorem lookupRowCount_upper (hp : p.Prime) {es : List ℕ+}
    (g : ZMod (p ^ E) → ℝ) (w : ι → ℤ) (S : Finset ι) (c : ℤ)
    (f : ι → (α ⊕ β → Bool) → Bool) (hf : ∀ i ∈ S, UpperSignal p (α ⊕ β) es (f i))
    (known : K → U → α → Bool) (V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U)
    (hrows : ∀ y, ∃ k u, (fun a => V y (Function.update x i a)) = upperRow g w S c f (known k) u) :
    lookupRowCount V i x ≤ Fintype.card K * p ^
      (∑ s : Fin E, lookupR (Fintype.card α) (lookupDegree p es s)) :=
  upperRow_support hp g w S c f hf known (fun y a => V y (Function.update x i a)) hrows

/-- Natural-log version for `lookupWireBound`. `κ` is the entire per-wire
lower codebook cost in nats, including the live-wire bits. -/
theorem lookupRowCount_log_upper (hp : p.Prime) {es : List ℕ+}
    (g : ZMod (p ^ E) → ℝ) (w : ι → ℤ) (S : Finset ι) (c : ℤ)
    (f : ι → (α ⊕ β → Bool) → Bool) (hf : ∀ i ∈ S, UpperSignal p (α ⊕ β) es (f i))
    (known : K → U → α → Bool) (V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U)
    (hrows : ∀ y, ∃ k u, (fun a => V y (Function.update x i a)) = upperRow g w S c f (known k) u)
    (hm : Fintype.card α ≤ m) {κ : ℝ} (hκ : 0 ≤ κ) (hK : Real.log (Fintype.card K) ≤ κ * m)
    (hr : 1 ≤ r) (hd : lookupDegree p es (E - 1) ≤ r) :
    Real.log (lookupRowCount V i x) ≤ E * Real.log p + (κ + E * Real.log p) * (m : ℝ) ^ r := by
  let n := ∑ s : Fin E, lookupR (Fintype.card α) (lookupDegree p es s)
  have hn : n ≤ E * (1 + m ^ r) := by
    calc
      n ≤ ∑ _s : Fin E, (1 + m ^ r) := by
        apply sum_le_sum
        intro s _
        have hs : lookupDegree p es s ≤ r :=
          (Nat.sub_le_sub_right (Nat.add_le_add_left
            (Nat.mul_le_mul_right (upperL p es) (show s.val ≤ E - 1 by omega)) _) 1).trans hd
        exact (lookupR_le hs).trans (Nat.add_le_add_left (Nat.pow_le_pow_left hm _) _)
      _ = _ := by simp
  have hpos : 0 < (lookupRowCount V i x : ℝ) := by
    exact_mod_cast card_pos.mpr (univ_nonempty.image (fun y a => V y (Function.update x i a)))
  have hbound : (lookupRowCount V i x : ℝ) ≤ Fintype.card K * (p : ℝ) ^ n := by
    exact_mod_cast lookupRowCount_upper hp g w S c f hf known V i x hrows
  have hmul := hpos.trans_le hbound
  have hk : (Fintype.card K : ℝ) ≠ 0 := left_ne_zero_of_mul hmul.ne'
  have hpow : (p : ℝ) ^ n ≠ 0 := right_ne_zero_of_mul hmul.ne'
  have hlog := Real.log_le_log hpos hbound
  rw [Real.log_mul hk hpow, Real.log_pow] at hlog
  have hn' : (n : ℝ) ≤ E * (1 + (m : ℝ) ^ r) := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) m
  refine hlog.trans ((add_le_add (hK.trans (mul_le_mul_of_nonneg_left hm' hκ))
    (mul_le_mul_of_nonneg_right hn' (Real.log_natCast_nonneg _))).trans ?_)
  exact le_of_eq (by ring)

/-- The known functions can vary with the lower code, and the remaining inputs
are constants on the row. All types and the upper circuit may vary by restriction. -/
inductive RowPresentation (p E : ℕ) (es : List ℕ+) (κ : ℝ) (m : ℕ)
    (V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U) : Prop where
  | intro {α β ι K : Type} [Fintype α] [Fintype K]
      (g : ZMod (p ^ E) → ℝ) (w : ι → ℤ) (S : Finset ι) (c : ℤ)
      (f : ι → (α ⊕ β → Bool) → Bool) (hf : ∀ j ∈ S, UpperSignal p (α ⊕ β) es (f j))
      (known : K → U → α → Bool)
      (hrows : ∀ y, ∃ k u, (fun a => V y (Function.update x i a)) = upperRow g w S c f (known k) u)
      (hm : Fintype.card α ≤ m) (hK : Real.log (Fintype.card K) ≤ κ * m) :
      RowPresentation p E es κ m V i x

theorem RowPresentation.log_bound {es : List ℕ+} {κ : ℝ}
    {V : (U → Bool) → (I → U) → ℝ} {i : I} {x : I → U}
    (h : RowPresentation p E es κ m V i x) (hp : p.Prime) (hκ : 0 ≤ κ)
    (hr : 1 ≤ r) (hd : lookupDegree p es (E - 1) ≤ r) :
    Real.log (lookupRowCount V i x) ≤ E * Real.log p + (κ + E * Real.log p) * (m : ℝ) ^ r := by
  cases h with
  | intro g w S c f hf known hrows hm hK =>
    exact lookupRowCount_log_upper hp g w S c f hf known V i x hrows hm hκ hK hr hd

end PrimeLookup
