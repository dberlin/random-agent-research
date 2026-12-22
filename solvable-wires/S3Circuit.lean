import Mathlib
import S3Upper

/-!
# Proposition 4: the circuit

`prop4`: for every `f : S4 → Bool` that is constant on the cosets of the Klein four-group and
all `n`, `β ≥ 1` with `n ≤ β²`, a circuit of depth three over `ZMod 6` with `1`-local input
wires and output `[top residue ≠ 0]` computes `f (w₁ ⋯ wₙ)` with at most
`2 n β + n + (6 β² + 2 β + 2)(2 β + 4)` wires.  `prop4_ceil` is the case `β = ⌈√n⌉` of the
paper.
-/

namespace DepthThree

open Finset

/-! ### Residues in `ZMod 6 = ZMod 2 × ZMod 3` -/

/-- `(p, x) ↦ 3 p + 4 x`. -/
def enc (p : ZMod 2 × ZMod 3) : ZMod 6 := 3 * (p.1.val : ZMod 6) + 4 * (p.2.val : ZMod 6)

theorem enc_add : ∀ p q : ZMod 2 × ZMod 3, enc (p + q) = enc p + enc q := by decide

/-- `enc` as an additive map. -/
def encH : ZMod 2 × ZMod 3 →+ ZMod 6 := AddMonoidHom.mk' enc enc_add

theorem encH_apply (p : ZMod 2 × ZMod 3) : encH p = enc p := rfl

/-- The inverse of `enc`. -/
def dec (r : ZMod 6) : ZMod 2 × ZMod 3 := ((r.val : ZMod 2), (r.val : ZMod 3))

theorem dec_enc : ∀ p : ZMod 2 × ZMod 3, dec (enc p) = p := by decide

/-- `μ ↦ 4 μ`, an injective additive map `ZMod 3 → ZMod 6`. -/
def iota (μ : ZMod 3) : ZMod 6 := 4 * (μ.val : ZMod 6)

theorem iota_add : ∀ a b : ZMod 3, iota (a + b) = iota a + iota b := by decide

def iotaH : ZMod 3 →+ ZMod 6 := AddMonoidHom.mk' iota iota_add

theorem iota_eq_zero : ∀ μ : ZMod 3, iota μ = 0 ↔ μ = 0 := by decide

theorem ite_enc (c : Prop) [Decidable c] (p : ZMod 2 × ZMod 3) :
    (if c then enc p else 0) = enc (if c then p else 0) := by
  split_ifs <;> simp [enc]

theorem sum_enc {α : Type} (s : Finset α) (g : α → ZMod 2 × ZMod 3) :
    ∑ a ∈ s, enc (g a) = enc (∑ a ∈ s, g a) := (map_sum encH g s).symm

theorem sum_subtype_ite {α M : Type} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (f : α → M) :
    ∑ x : Subtype P, f x.1 = ∑ x, if P x then f x else 0 := by
  rw [← sum_filter]
  exact (Finset.sum_subtype (univ.filter P) (by simp) f).symm

/-! ### Circuits whose gates are indexed by finite types -/

section generic

variable {m : ℕ} {Ω : Type} {I BT MT BWt MWt : Type} [Fintype I] [Fintype BT] [Fintype MT]
  [Fintype BWt] [Fintype MWt] [DecidableEq BT] [DecidableEq MT]

noncomputable def GCircuit.ofTypes2 (iDst : I → BT ⊕ MT ⊕ Unit) (iFn : I → Ω → ZMod m)
    (bSrc : BWt → BT) (bDst : BWt → MT ⊕ Unit) (bFn : BWt → ZMod m → ZMod m)
    (mSrc : MWt → MT) (mFn : MWt → ZMod m → ZMod m) : GCircuit m Ω :=
  GCircuit.ofTypes (I := I) (BWt := BWt) (MWt := MWt) (Fintype.card BT) (Fintype.card MT)
    (fun e => Sum.map (Fintype.equivFin BT) (Sum.map (Fintype.equivFin MT) id) (iDst e)) iFn
    (fun q => Fintype.equivFin BT (bSrc q))
    (fun q => Sum.map (Fintype.equivFin MT) id (bDst q)) bFn
    (fun q => Fintype.equivFin MT (mSrc q)) mFn

variable (iDst : I → BT ⊕ MT ⊕ Unit) (iFn : I → Ω → ZMod m)
    (bSrc : BWt → BT) (bDst : BWt → MT ⊕ Unit) (bFn : BWt → ZMod m → ZMod m)
    (mSrc : MWt → MT) (mFn : MWt → ZMod m → ZMod m)

/-- The residue of the bottom gate `b`. -/
noncomputable def GCircuit.bot2 (ω : Ω) (b : BT) : ZMod m :=
  (GCircuit.ofTypes2 iDst iFn bSrc bDst bFn mSrc mFn).botRes ω (Fintype.equivFin BT b)

/-- The residue of the middle gate `τ`. -/
noncomputable def GCircuit.mid2 (ω : Ω) (τ : MT) : ZMod m :=
  (GCircuit.ofTypes2 iDst iFn bSrc bDst bFn mSrc mFn).midRes ω (Fintype.equivFin MT τ)

theorem GCircuit.bot2_eq (ω : Ω) (b : BT) :
    GCircuit.bot2 iDst iFn bSrc bDst bFn mSrc mFn ω b =
      ∑ e : I, if iDst e = Sum.inl b then iFn e ω else 0 := by
  unfold GCircuit.bot2 GCircuit.ofTypes2
  rw [GCircuit.botRes_ofTypes]
  apply sum_congr rfl
  intro e _
  congr 1
  apply propext
  rcases iDst e with b' | v
  · simp
  · simp

theorem GCircuit.mid2_eq (ω : Ω) (τ : MT) :
    GCircuit.mid2 iDst iFn bSrc bDst bFn mSrc mFn ω τ =
      (∑ e : I, if iDst e = Sum.inr (Sum.inl τ) then iFn e ω else 0) +
      ∑ q : BWt, if bDst q = Sum.inl τ then
        bFn q (GCircuit.bot2 iDst iFn bSrc bDst bFn mSrc mFn ω (bSrc q)) else 0 := by
  unfold GCircuit.mid2 GCircuit.bot2 GCircuit.ofTypes2
  rw [GCircuit.midRes_ofTypes]
  congr 1
  · apply sum_congr rfl
    intro e _
    congr 1
    apply propext
    rcases iDst e with b' | v | u <;> simp
  · apply sum_congr rfl
    intro q _
    congr 1
    apply propext
    rcases bDst q with v | u <;> simp

theorem GCircuit.topRes_ofTypes2 (ω : Ω) :
    (GCircuit.ofTypes2 iDst iFn bSrc bDst bFn mSrc mFn).topRes ω =
      (∑ e : I, if iDst e = Sum.inr (Sum.inr ()) then iFn e ω else 0) +
      (∑ q : BWt, if bDst q = Sum.inr () then
        bFn q (GCircuit.bot2 iDst iFn bSrc bDst bFn mSrc mFn ω (bSrc q)) else 0) + 0 +
      ∑ q : MWt, mFn q (GCircuit.mid2 iDst iFn bSrc bDst bFn mSrc mFn ω (mSrc q)) := by
  unfold GCircuit.mid2 GCircuit.bot2 GCircuit.ofTypes2
  rw [GCircuit.topRes_ofTypes]
  congr 3
  · apply sum_congr rfl
    intro e _
    congr 1
    apply propext
    rcases iDst e with b' | v | u <;> simp
  · apply sum_congr rfl
    intro q _
    congr 1
    apply propext
    rcases bDst q with v | u <;> simp

end generic

/-! ### The circuit of Proposition 4 -/

section circuit

variable {n β : ℕ} (hβ : n ≤ β * β)

/-- Input wires into the gate of position `p.2`: from the positions `p.1 ≤ p.2` of its block. -/
abbrev I1 := {p : Fin n × Fin n // blk hβ p.1 = blk hβ p.2 ∧ p.1 ≤ p.2}

/-- Input wires into the gate of block `p.2`: from the positions before the block. -/
abbrev I2 := {p : Fin n × Fin β // blk hβ p.1 < p.2}

/-- Kinds of wires from a bottom gate into the gate of a term. -/
abbrev BK (n β : ℕ) := (Fin 2 × Fin n) ⊕ (Fin 2 × Fin β) ⊕ Unit

/-- Which wires from bottom gates into term gates exist. -/
def bvalid (q : Tm β × BK n β) : Prop :=
  match q.2 with
  | Sum.inl (k, j) => klam q.1.2 k = some (blk hβ j)
  | Sum.inr (Sum.inl (k, b)) => ksg q.1.2 k = some b
  | Sum.inr (Sum.inr _) => q.1.1 = 1

instance (q : Tm β × BK n β) : Decidable (bvalid hβ q) := by
  unfold bvalid
  rcases q with ⟨τ, (⟨k, j⟩ | ⟨k, b⟩ | u)⟩ <;> infer_instance

abbrev BW := {q : Tm β × BK n β // bvalid hβ q}

/-- The bottom gates: one per position, one per block, one for the whole word. -/
abbrev BT (n β : ℕ) := Fin n ⊕ Fin β ⊕ Unit

def iDst4 : I1 hβ ⊕ I2 hβ ⊕ Fin n → BT n β ⊕ Tm β ⊕ Unit
  | Sum.inl p => Sum.inl (Sum.inl p.1.2)
  | Sum.inr (Sum.inl p) => Sum.inl (Sum.inr (Sum.inl p.1.2))
  | Sum.inr (Sum.inr _) => Sum.inl (Sum.inr (Sum.inr ()))

def iFn4 : I1 hβ ⊕ I2 hβ ⊕ Fin n → (Fin n → S4) → ZMod 6
  | Sum.inl p => fun w => enc (if p.1.1 = p.1.2 then 0 else qt (w p.1.1),
      if p.1.1 = p.1.2 then qx (w p.1.1) else 0)
  | Sum.inr (Sum.inl p) => fun w => enc (qt (w p.1.1), 0)
  | Sum.inr (Sum.inr i) => fun w => enc (qt (w i), 0)

def bSrc4' : BK n β → BT n β
  | Sum.inl (_, j) => Sum.inl j
  | Sum.inr (Sum.inl (_, b)) => Sum.inr (Sum.inl b)
  | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr ())

def bFn4' : BK n β → ZMod 6 → ZMod 6
  | Sum.inl _ => fun ρ => enc (0, sgn2 (dec ρ).1 * (dec ρ).2)
  | Sum.inr _ => fun ρ => enc ((dec ρ).1, 0)

def bSrc4 : BW hβ → BT n β := fun q => bSrc4' q.1.2

def bFn4 : BW hβ → ZMod 6 → ZMod 6 := fun q => bFn4' q.1.2

/-- The circuit of Proposition 4 for the function `F` of the image in `S3`. -/
noncomputable def circ4 (F : ZMod 3 → ZMod 2 → ZMod 3) : GCircuit 6 (Fin n → S4) :=
  GCircuit.ofTypes2 (I := I1 hβ ⊕ I2 hβ ⊕ Fin n) (BT := BT n β) (MT := Tm β) (BWt := BW hβ)
    (MWt := Tm β) (iDst4 hβ) (iFn4 hβ) (bSrc4 hβ) (fun q => Sum.inl q.1.1) (bFn4 hβ) id
    (fun τ ρ => iota (tfun F τ (dec ρ).1 (dec ρ).2))

variable (F : ZMod 3 → ZMod 2 → ZMod 3) (w : Fin n → S4)

/-- The residue of a bottom gate of `circ4`. -/
noncomputable def bot4 (b : BT n β) : ZMod 6 :=
  GCircuit.bot2 (iDst4 hβ) (iFn4 hβ) (bSrc4 hβ) (fun q => Sum.inl q.1.1) (bFn4 hβ) id
    (fun τ ρ => iota (tfun F τ (dec ρ).1 (dec ρ).2)) w b

/-- The residue of a middle gate of `circ4`. -/
noncomputable def mid4 (τ : Tm β) : ZMod 6 :=
  GCircuit.mid2 (iDst4 hβ) (iFn4 hβ) (bSrc4 hβ) (fun q => Sum.inl q.1.1) (bFn4 hβ) id
    (fun τ ρ => iota (tfun F τ (dec ρ).1 (dec ρ).2)) w τ

theorem circ4_bot_pos (j : Fin n) : bot4 hβ F w (Sum.inl j) = enc (vIn hβ w j, qx (w j)) := by
  unfold bot4
  rw [GCircuit.bot2_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [iDst4, iFn4, reduceCtorEq, ite_false, sum_const_zero, add_zero, Sum.inl.injEq]
  rw [sum_subtype_ite (fun p : Fin n × Fin n => blk hβ p.1 = blk hβ p.2 ∧ p.1 ≤ p.2)
    (fun p => if p.2 = j then enc (if p.1 = p.2 then 0 else qt (w p.1),
      if p.1 = p.2 then qx (w p.1) else 0) else 0)]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [ite_and]
  rw [sum_eq_single j]
  · simp only [ite_true, ite_enc, sum_enc]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      unfold vIn
      apply sum_congr rfl
      intro a _
      by_cases h3 : a = j
      · subst h3; simp
      · by_cases h1 : blk hβ a = blk hβ j
        · by_cases h2 : a ≤ j
          · have : a < j := lt_of_le_of_ne h2 h3
            simp [h1, h2, h3, this]
          · have : ¬ a < j := fun h => h2 h.le
            simp [h1, h2, this]
        · simp [h1]
    · rw [Prod.snd_sum, sum_eq_single j]
      · simp
      · intro a _ ha
        simp only [ha, ite_false]
        split_ifs <;> rfl
      · simp
  · intro b _ hb
    apply sum_eq_zero
    intro i _
    simp [hb]
  · simp

theorem circ4_bot_blk (b : Fin β) :
    bot4 hβ F w (Sum.inr (Sum.inl b)) = enc (thetaB hβ w b, 0) := by
  unfold bot4
  rw [GCircuit.bot2_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [iDst4, iFn4, reduceCtorEq, ite_false, sum_const_zero, add_zero, zero_add,
    Sum.inl.injEq, Sum.inr.injEq]
  rw [sum_subtype_ite (fun p : Fin n × Fin β => blk hβ p.1 < p.2)
    (fun p => if p.2 = b then enc (qt (w p.1), 0) else 0)]
  rw [Fintype.sum_prod_type]
  simp only [ite_enc, sum_enc]
  congr 1
  unfold thetaB
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    apply sum_congr rfl
    intro i _
    rw [Prod.fst_sum]
    simp only [← ite_and]
    rw [Finset.sum_eq_single b]
    · by_cases h : blk hβ i < b <;> simp [h]
    · intro b' _ hb'
      simp [hb']
    · simp
  · rw [Prod.snd_sum]
    apply sum_eq_zero
    intro i _
    rw [Prod.snd_sum]
    apply sum_eq_zero
    intro b' _
    split_ifs <;> rfl

theorem circ4_bot_all : bot4 hβ F w (Sum.inr (Sum.inr ())) = enc (∑ i, qt (w i), 0) := by
  unfold bot4
  rw [GCircuit.bot2_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [iDst4, iFn4, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, ite_true,
    sum_const_zero, zero_add]
  rw [sum_enc]
  congr 1
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum]; simp

theorem bvalid_val_ite (τ : Tm β) (G : Tm β × BK n β → ZMod 6) :
    (∑ q : BW hβ, if (Sum.inl q.1.1 : Tm β ⊕ Unit) = Sum.inl τ then G q.1 else 0) =
      ∑ x : BK n β, if bvalid hβ (τ, x) then G (τ, x) else 0 := by
  rw [sum_subtype_ite (bvalid hβ) (fun q => if (Sum.inl q.1 : Tm β ⊕ Unit) = Sum.inl τ then G q
    else 0), Fintype.sum_prod_type]
  simp only [Sum.inl.injEq]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro τ' _ hτ'
    apply sum_eq_zero
    intro x _
    simp [hτ']
  · simp

theorem ite_mul_two : ∀ ε Θ : ZMod 2, (if ε = 1 then Θ else 0) = ε * Θ := by decide

theorem circ4_mid (τ : Tm β) :
    mid4 hβ F w τ = enc (tP (thetaB hβ w) (∑ i, qt (w i)) τ, tL (Rblk hβ w) τ) := by
  have hpos := circ4_bot_pos hβ F w
  have hblk := circ4_bot_blk hβ F w
  have hall := circ4_bot_all hβ F w
  unfold mid4
  rw [GCircuit.mid2_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [iDst4, reduceCtorEq, ite_false, sum_const_zero, zero_add]
  rw [show (∑ q : BW hβ, if (Sum.inl q.1.1 : Tm β ⊕ Unit) = Sum.inl τ then
      bFn4 hβ q (GCircuit.bot2 (iDst4 hβ) (iFn4 hβ) (bSrc4 hβ) (fun q => Sum.inl q.1.1) (bFn4 hβ) id
        (fun τ ρ => iota (tfun F τ (dec ρ).1 (dec ρ).2)) w (bSrc4 hβ q)) else 0) =
      ∑ x : BK n β, if bvalid hβ (τ, x) then bFn4' x (bot4 hβ F w (bSrc4' x)) else 0 from
    bvalid_val_ite hβ τ (fun x => bFn4' x.2 (bot4 hβ F w (bSrc4' x.2)))]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [bvalid, bFn4', bSrc4', hpos, hblk, hall, dec_enc, Fintype.univ_unit, sum_singleton]
  -- position wires
  have e1 : ∀ k : Fin 2, (∑ j : Fin n, if klam τ.2 k = some (blk hβ j) then
      enc (0, sgn2 (vIn hβ w j) * qx (w j)) else 0) = enc (0, optR (Rblk hβ w) (klam τ.2 k)) := by
    intro k
    cases klam τ.2 k with
    | none => simp [optR, enc]
    | some b =>
      simp only [Option.some.injEq, optR, ite_enc, sum_enc, Rblk]
      congr 1
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; apply sum_eq_zero; intro j _; split_ifs <;> rfl
      · rw [Prod.snd_sum]
        apply sum_congr rfl
        intro j _
        by_cases h : b = blk hβ j
        · simp [h]
        · have h' : ¬ blk hβ j = b := fun e => h e.symm
          simp [h, h']
  -- sign wires
  have e2 : ∀ k : Fin 2, (∑ b : Fin β, if ksg τ.2 k = some b then enc (thetaB hβ w b, 0) else 0) =
      enc (optT (thetaB hβ w) (ksg τ.2 k), 0) := by
    intro k
    cases ksg τ.2 k with
    | none => simp [optT, enc]
    | some b0 =>
      simp only [Option.some.injEq, optT]
      rw [sum_ite_eq]
      simp
  simp only [e1, e2]
  rw [sum_enc, sum_enc, ite_enc, ← enc_add, ← enc_add]
  congr 1
  unfold tP tL
  have h01 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Fin.sum_univ_two]
    rcases h01 τ.1 with h | h
    · simp [h]
    · simp [h]; ring
  · simp only [Prod.snd_add, Fin.sum_univ_two]
    rcases h01 τ.1 with h | h <;> simp [h]

theorem circ4_top :
    (circ4 hβ F).topRes w =
      iota (F (∑ b, sgn2 (thetaB hβ w b) * Rblk hβ w b) (∑ i, qt (w i))) := by
  have hmid := circ4_mid hβ F w
  unfold mid4 at hmid
  unfold circ4
  rw [GCircuit.topRes_ofTypes2, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [iDst4, reduceCtorEq, ite_false, sum_const_zero, zero_add, add_zero, id, hmid,
    dec_enc]
  rw [← sum_tfun F (thetaB hβ w) (Rblk hβ w) (∑ i, qt (w i))]
  exact (map_sum iotaH _ _).symm

theorem circ4_out_eq (w : Fin n → S4) :
    (circ4 hβ F).out w = decide (F (qx (List.ofFn w).prod) (qt (List.ofFn w).prod) ≠ 0) := by
  unfold GCircuit.out
  rw [circ4_top, qx_prod_blocks hβ, qt_prod]
  have : (circ4 hβ F).negate = false := rfl
  rw [this, Bool.false_xor]
  simp only [ne_eq, iota_eq_zero]

theorem circ4_local : (circ4 hβ F).Local 1 := by
  have key : ∀ e : I1 hβ ⊕ I2 hβ ⊕ Fin n, ∃ P : Finset (Fin n), P.card ≤ 1 ∧
      ∀ w w' : Fin n → S4, (∀ p ∈ P, w p = w' p) → iFn4 hβ e w = iFn4 hβ e w' := by
    rintro (p | p | i)
    · refine ⟨{p.1.1}, by simp, fun w w' h => ?_⟩
      simp only [iFn4, h p.1.1 (mem_singleton_self _)]
    · refine ⟨{p.1.1}, by simp, fun w w' h => ?_⟩
      simp only [iFn4, h p.1.1 (mem_singleton_self _)]
    · refine ⟨{i}, by simp, fun w w' h => ?_⟩
      simp only [iFn4, h i (mem_singleton_self _)]
  intro e
  exact key _

/-! ### Counting the wires -/

theorem card_blk_le (b : Fin β) : (univ.filter (fun j : Fin n => blk hβ j = b)).card ≤ β := by
  rcases Nat.eq_zero_or_pos β with h0 | hpos
  · subst h0; exact b.elim0
  calc (univ.filter (fun j : Fin n => blk hβ j = b)).card
      ≤ (univ : Finset (Fin β)).card := by
        apply Finset.card_le_card_of_injOn (fun j : Fin n => (⟨j.val % β, Nat.mod_lt _ hpos⟩ : Fin β))
        · intro j _; simp
        · intro i hi j hj hij
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          have hb : i.val / β = j.val / β := by
            have := congrArg Fin.val (hi.trans hj.symm); simpa [blk] using this
          have hm : i.val % β = j.val % β := by simpa using congrArg Fin.val hij
          apply Fin.ext
          rw [← Nat.div_add_mod i.val β, ← Nat.div_add_mod j.val β, hb, hm]
    _ = β := by simp

theorem card_I1 : Fintype.card (I1 hβ) ≤ n * β := by
  rcases Nat.eq_zero_or_pos β with h0 | hpos
  · subst h0
    have : n = 0 := by simpa using hβ
    subst this
    simp
  calc Fintype.card (I1 hβ) ≤ Fintype.card (Fin n × Fin β) := by
        apply Fintype.card_le_of_injective
          (fun p => (p.1.2, (⟨p.1.1.val % β, Nat.mod_lt _ hpos⟩ : Fin β)))
        intro p q hpq
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
        obtain ⟨h2, hm⟩ := hpq
        have hb : p.1.1.val / β = q.1.1.val / β := by
          have e1 := congrArg Fin.val p.2.1
          have e2 := congrArg Fin.val q.2.1
          simp only [blk] at e1 e2
          rw [e1, e2, h2]
        apply Subtype.ext
        apply Prod.ext _ h2
        apply Fin.ext
        rw [← Nat.div_add_mod p.1.1.val β, ← Nat.div_add_mod q.1.1.val β, hb, hm]
    _ = n * β := by simp

theorem card_I2 : Fintype.card (I2 hβ) ≤ n * β := by
  calc Fintype.card (I2 hβ) ≤ Fintype.card (Fin n × Fin β) := Fintype.card_subtype_le _
    _ = n * β := by simp

theorem card_fiber (τ : Tm β) :
    (∑ x : BK n β, if bvalid hβ (τ, x) then 1 else 0) ≤ 2 * β + 3 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [bvalid, Fin.sum_univ_two, Fintype.univ_unit, sum_singleton]
  have hA : ∀ o : Option (Fin β),
      (∑ j : Fin n, if o = some (blk hβ j) then 1 else 0) ≤ β := by
    intro o
    cases o with
    | none => simp
    | some b =>
      rw [sum_boole]
      simp only [Option.some.injEq, Nat.cast_id]
      have := card_blk_le hβ b
      simpa [eq_comm] using this
  have hB : ∀ o : Option (Fin β), (∑ b : Fin β, if o = some b then 1 else 0) ≤ 1 := by
    intro o
    cases o with
    | none => simp
    | some b => simp
  have hC : (if τ.1 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> simp
  have := hA (klam τ.2 0)
  have := hA (klam τ.2 1)
  have := hB (ksg τ.2 0)
  have := hB (ksg τ.2 1)
  omega

theorem card_BW : Fintype.card (BW hβ) ≤ (6 * β ^ 2 + 2 * β + 2) * (2 * β + 3) := by
  rw [Fintype.card_subtype, Finset.card_filter]
  rw [← univ_product_univ, sum_product]
  calc (∑ τ : Tm β, ∑ x : BK n β, if bvalid hβ (τ, x) then 1 else 0)
      ≤ ∑ _τ : Tm β, (2 * β + 3) := sum_le_sum (fun τ _ => card_fiber hβ τ)
    _ = (6 * β ^ 2 + 2 * β + 2) * (2 * β + 3) := by
        rw [sum_const, card_univ, smul_eq_mul]
        congr 1
        simp only [Tm, Kind, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit,
          Fintype.card_fin, ZMod.card]
        ring

theorem circ4_wires :
    (circ4 hβ F).wires ≤ 2 * n * β + n + (6 * β ^ 2 + 2 * β + 2) * (2 * β + 4) := by
  have h : (circ4 hβ F).wires = Fintype.card (I1 hβ ⊕ I2 hβ ⊕ Fin n) +
      Fintype.card (BW hβ) + Fintype.card (Tm β) := rfl
  have hT : Fintype.card (Tm β) = 6 * β ^ 2 + 2 * β + 2 := by
    simp only [Tm, Kind, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin, ZMod.card]
    ring
  rw [h, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hT]
  have h1 := card_I1 hβ
  have h2 := card_I2 hβ
  have h3 := card_BW hβ
  nlinarith

end circuit

/-! ### Proposition 4 -/

theorem exists_rep : ∀ x : ZMod 3, ∀ t : ZMod 2, ∃ g : S4, qx g = x ∧ qt g = t := by
  decide +kernel

/-- An element of `S4` with given image in `S3`. -/
noncomputable def rep (x : ZMod 3) (t : ZMod 2) : S4 := Classical.choose (exists_rep x t)

theorem rep_spec (x : ZMod 3) (t : ZMod 2) : qx (rep x t) = x ∧ qt (rep x t) = t :=
  Classical.choose_spec (exists_rep x t)

/-- **Proposition 4**, for any number `β` of blocks with `n ≤ β²`. -/
theorem prop4 (f : S4 → Bool) (hf : ∀ g k : S4, k ∈ V4 → f (g * k) = f g) (n β : ℕ)
    (hβ : n ≤ β * β) :
    ∃ Γ : GCircuit 6 (Fin n → S4), Γ.Local 1 ∧ Γ.offset = 0 ∧ Γ.negate = false ∧
      (∀ w, Γ.out w = f (List.ofFn w).prod) ∧
      Γ.wires ≤ 2 * n * β + n + (6 * β ^ 2 + 2 * β + 2) * (2 * β + 4) := by
  let F : ZMod 3 → ZMod 2 → ZMod 3 := fun x t => if f (rep x t) then 1 else 0
  refine ⟨circ4 hβ F, circ4_local hβ F, rfl, rfl, fun w => ?_, circ4_wires hβ F⟩
  rw [circ4_out_eq]
  set P := (List.ofFn w).prod
  obtain ⟨h1, h2⟩ := rep_spec (qx P) (qt P)
  obtain ⟨k, hk, hP⟩ := q_ker (rep (qx P) (qt P)) P h2 h1
  have : f P = f (rep (qx P) (qt P)) :=
    (congrArg f hP).trans (hf _ _ hk)
  simp only [F, this]
  by_cases h : f (rep (qx P) (qt P)) = true
  · simp [h]
  · simp [h]

/-- **Proposition 4** with `β = ⌈√n⌉`, as stated in the paper. -/
theorem prop4_ceil (f : S4 → Bool) (hf : ∀ g k : S4, k ∈ V4 → f (g * k) = f g) (n : ℕ) :
    ∃ Γ : GCircuit 6 (Fin n → S4), Γ.Local 1 ∧ Γ.offset = 0 ∧ Γ.negate = false ∧
      (∀ w, Γ.out w = f (List.ofFn w).prod) ∧
      Γ.wires ≤ 2 * n * Nat.ceil (Real.sqrt n) + n +
        (6 * Nat.ceil (Real.sqrt n) ^ 2 + 2 * Nat.ceil (Real.sqrt n) + 2) *
          (2 * Nat.ceil (Real.sqrt n) + 4) := by
  apply prop4 f hf
  have h1 : Real.sqrt n ≤ (Nat.ceil (Real.sqrt n) : ℝ) := Nat.le_ceil _
  have h2 : (n : ℝ) ≤ (Nat.ceil (Real.sqrt n) : ℝ) * (Nat.ceil (Real.sqrt n) : ℝ) := by
    have h0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
      _ ≤ _ := mul_le_mul h1 h1 h0 (h0.trans h1)
  exact_mod_cast h2

/-- The bound of Proposition 4 is `O(n^{3/2})`: at most `250 n √n` wires for `n ≥ 1`. -/
theorem prop4_three_halves (f : S4 → Bool) (hf : ∀ g k : S4, k ∈ V4 → f (g * k) = f g)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ Γ : GCircuit 6 (Fin n → S4), Γ.Local 1 ∧ (∀ w, Γ.out w = f (List.ofFn w).prod) ∧
      (Γ.wires : ℝ) ≤ 250 * n * Real.sqrt n := by
  obtain ⟨Γ, hl, -, -, ho, hw⟩ := prop4_ceil f hf n
  refine ⟨Γ, hl, ho, ?_⟩
  set s := Real.sqrt n with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hss : s * s = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hc : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc2 : (Nat.ceil s : ℝ) ≤ 2 * s := by linarith
  have hc0 : (0 : ℝ) ≤ Nat.ceil s := Nat.cast_nonneg _
  have hw' : (Γ.wires : ℝ) ≤ 2 * n * Nat.ceil s + n +
      (6 * (Nat.ceil s : ℝ) ^ 2 + 2 * Nat.ceil s + 2) * (2 * Nat.ceil s + 4) := by
    exact_mod_cast hw
  rw [← hss] at hw' ⊢
  have e1 : (6 * (Nat.ceil s : ℝ) ^ 2 + 2 * Nat.ceil s + 2) * (2 * Nat.ceil s + 4) ≤
      (6 * (2 * s) ^ 2 + 2 * (2 * s) + 2) * (2 * (2 * s) + 4) := by
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    nlinarith
  have e2 : 2 * (s * s) * (Nat.ceil s : ℝ) ≤ 2 * (s * s) * (2 * s) :=
    mul_le_mul_of_nonneg_left hc2 (by positivity)
  have h3 : s * s ≤ s * s * s := by nlinarith
  have h4 : s ≤ s * s * s := by nlinarith
  have h5 : 1 ≤ s * s * s := by nlinarith
  nlinarith

end DepthThree

#print axioms DepthThree.prop4
#print axioms DepthThree.prop4_ceil
#print axioms DepthThree.prop4_three_halves

