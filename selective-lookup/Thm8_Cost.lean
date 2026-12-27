module

public import Theorem8
public import Theorem9
public import Thm7_Entropy
public import CubeBound

/-!
# Theorem 8: fixed-fraction cost, including exact prediction and additive totals

The constants are uniform even in the fraction. At zero feedback the encoder's
padded stream is a fixed message, so the exact bound of Theorem 9 applies without
changing the probe model. For selected circuits only the chosen circuit's visible
bits have to be read, but these include every address literal in its bottom layer.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B t d : ℕ}

private def outputTree {P : Type} : PTree P (Bool × List Bool) → ProbeTree P
  | .ret z => .out z.1
  | .probe p k => .probe p (fun a => outputTree (k a))

private theorem outputTree_depth {P : Type} (T : PTree P (Bool × List Bool)) :
    (outputTree T).depth = T.depth := by
  induction T <;> simp_all [outputTree, ProbeTree.depth, PTree.depth]

private theorem outputTree_eval {P : Type} (T : PTree P (Bool × List Bool)) (w : P → Bool) :
    (outputTree T).eval w = (T.eval w).1 := by
  induction T with
  | ret => rfl
  | probe p k ih => exact ih (w p)

/-- With no feedback, the forward bits can all be sent before any probes.
The equality is pointwise, not merely an equality of correlations. -/
theorem exact_fixed_message (b B t : ℕ) :
    ∃ (enc : Tuple b B → Fin (2 ^ exactFwd b B t 0))
      (dec : Table b → Fin (2 ^ exactFwd b B t 0) → ProbeTree (Pos b B)),
      (∀ g m, (dec g m).depth ≤ t) ∧ Exact enc dec := by
  let s := exactFwd b B t 0
  have hm : s ∈ exactSet b B t 0 := Nat.sInf_mem ⟨_, mem_exactSet b B t 0⟩
  obtain ⟨T, e, D, ⟨hf, hz, he, hd, ht⟩, hex⟩ := hm
  let E : (Fin s → Bool) ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  let msg := fun x => encStream (e x) (streamOf [])
  refine ⟨fun x => E (restrF s (streamOf (msg x))),
    fun g m => outputTree (decForced (D g) (padf (E.symm m))), ?_, ?_⟩
  · intro g m
    rw [outputTree_depth]
    exact (decForced_depth _ _).trans (ht g)
  · intro g x
    obtain ⟨u, hu, hcons, _⟩ := proto_consistent (bits x) (D g) T (e x) (hd g) (he x)
    have hnil : ((decForced (D g) u).eval (bits x)).2 = [] :=
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
        ((decForced_response_length (bits x) (D g) T (hd g) u).trans hz))
    unfold ConsistentStr at hcons
    rw [hnil] at hcons
    have hlen : (msg x).length ≤ s := (encStream_length_le _ _ (he x) _).trans hf
    rw [outputTree_eval, E.symm_apply_apply, padf_restrF_streamOf hlen,
      show streamOf (msg x) = u from hcons.symm, ← hu, hex g x]

/-- The integral probe budget for a fraction of the address bits. -/
def fractionReads (b B : ℕ) (α : ℝ) : ℕ := ⌊α * B * b⌋₊

/-- Main term in bits. -/
def fractionCost (b B : ℕ) (α : ℝ) : ℝ := (1 - α) * B * lval b

private theorem fraction_rounding {α : ℝ} (ha : 0 ≤ α) (ha' : α < 1)
    (hb : 1 ≤ b) (hB : 1 ≤ B) :
    fractionReads b B α < B * b ∧
    fractionCost b B α ≤ aval b B (fractionReads b B α) * lval b ∧
    aval b B (fractionReads b B α) * lval b ≤ fractionCost b B α + 2 * B := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hl : 0 ≤ lval b := Real.logb_nonneg (by norm_num) (by exact_mod_cast hb)
  have hfloor : (fractionReads b B α : ℝ) ≤ α * B * b := Nat.floor_le (by positivity)
  have hlt : (fractionReads b B α : ℝ) < (B : ℝ) * b :=
    hfloor.trans_lt (mul_lt_mul_of_pos_right (by nlinarith) hb')
  refine ⟨by exact_mod_cast hlt, ?_, ?_⟩
  · unfold fractionCost aval
    exact mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ hb').mpr hfloor]) hl
  · have hrem : α * B - (fractionReads b B α : ℝ) / b ≤ 1 / (b : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hb']
      unfold fractionReads
      linarith [Nat.lt_floor_add_one (α * B * b)]
    have hlog : 1 / (b : ℝ) * lval b ≤ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb']
      exact lval_le_two_mul hb
    unfold fractionCost aval
    linarith [mul_le_mul_of_nonneg_right hrem hl]

/-- A correlation of at least `δ` requires the main term minus `K B` bits.
The main term plus `K B` bits suffices for exact prediction on *every* input.
The same constant works for all fractions, including zero, and all real budgets. -/
theorem theorem8_fraction_cost {c₀ C₀ δ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b B : ℕ) (α : ℝ), 1 ≤ b →
      c₀ * 2 ^ b / b ≤ (B : ℝ) → (B : ℝ) ≤ C₀ * 2 ^ b / b → 0 ≤ α → α < 1 →
      (∀ (t : ℕ) (r : ℝ), t ≤ fractionReads b B α → 0 ≤ r → δ ≤ Cstar b B t r →
        fractionCost b B α - K * B ≤ r) ∧
      (∀ r : ℝ, fractionCost b B α + K * B ≤ r →
        ∃ (n : ℕ) (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B)),
          (n : ℝ) ≤ (2 : ℝ) ^ r ∧ (∀ g m, (dec g m).depth ≤ fractionReads b B α) ∧
          Exact enc dec) := by
  obtain ⟨A, hA⟩ := theorem8.1 c₀ C₀ hc hC
  let L := max 0 (-(Real.logb 2 c₀))
  have hL : 0 ≤ L := le_max_left _ _
  let K := max (2 * A - 2 * Real.logb 2 δ) ((bthr c₀ C₀ : ℝ) + L + 2)
  refine ⟨K, le_trans (by positivity) (le_max_right _ _), ?_⟩
  intro b B α hb hlow hhigh ha ha'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hlow
  have hB : 1 ≤ B := by exact_mod_cast hB0
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  obtain ⟨ht, hlo, hhi⟩ := fraction_rounding ha ha' hb hB
  constructor
  · intro t r ht' hr hcorr
    have hu := (abs_le.mp (hA b B t r hb hlow hhigh (ht'.trans ht.le) hr).2).2
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hδ hcorr
    have hneg : Real.logb 2 δ ≤ 0 := by
      simpa using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hδ hδ'
    have haLe : aval b B (fractionReads b B α) ≤ aval b B t :=
      sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast ht') hb'.le) _
    have hl : 0 ≤ lval b := Real.logb_nonneg (by norm_num) (by exact_mod_cast hb)
    have hK : 2 * A - 2 * Real.logb 2 δ ≤ K := le_max_left _ _
    change Real.logb 2 (Cstar b B t r) + max 0 (aval b B t * lval b - r) / 2 ≤ A * B at hu
    linarith [mul_le_mul_of_nonneg_right haLe hl, le_max_right 0 (aval b B t * lval b - r),
      mul_le_mul_of_nonneg_right hK hB0.le, mul_le_mul_of_nonpos_left hB' hneg]
  · intro r hr
    let t := fractionReads b B α
    have hK : (bthr c₀ C₀ : ℝ) + L + 2 ≤ K := le_max_right _ _
    have hLam : Lam b B 0 ≤ lval b + L := Lam_le_lval hc hb hB hlow
    have hs : (exactFwd b B t 0 : ℝ) ≤ r := by
      change aval b B t * lval b ≤ _ at hhi
      linarith [exactFwd_upper (q := 0) hc hb hlow hhigh ht,
        mul_le_mul_of_nonneg_left hLam (aval_nonneg hb ht.le),
        mul_le_mul_of_nonneg_right (aval_le (b := b) (B := B) (t := t)) hL,
        mul_le_mul_of_nonneg_right hK hB0.le]
    obtain ⟨enc, dec, hd, he⟩ := exact_fixed_message b B t
    refine ⟨_, enc, dec, ?_, hd, he⟩
    push_cast
    exact (Real.rpow_natCast (2 : ℝ) (exactFwd b B t 0)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs)

/-! ## Selected circuits -/

/-- All address positions on literal pins, regardless of sign, sharing or skips. -/
def visibleBits (C : Circuit b B d) : Finset (Pos b B) :=
  univ.filter fun p => ∃ i < C.width 0, ∃ neg, (Var.addr p.1 p.2, neg) ∈ (C.bottom i).lits

theorem eval_of_visibleBits (C : Circuit b B d) (hC : C.WF) (g : Table b) (x y : Tuple b B)
    (h : ∀ p ∈ visibleBits C, bits x p = bits y p) : C.eval (g, x) = C.eval (g, y) := by
  have hd := hC.two_le
  suffices ∀ l < d, ∀ i < C.width l, C.vals (g, x) d l i = C.vals (g, y) d l i from
    this (d - 1) (by omega) 0 (by rw [hC.output]; omega)
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl i hi
    by_cases hz : l = 0
    · subst l
      rw [CubeCount.vals_bottom C _ (by omega), CubeCount.vals_bottom C _ (by omega)]
      refine CubeBound.val_congr_lits _ _ _ ?_
      rintro ⟨v, neg⟩ hm
      cases v with
      | table => rfl
      | addr a j => exact h (a, j) (mem_filter.mpr ⟨mem_univ _, i, hi, neg, hm⟩)
    · rw [CubeCount.vals_gate C hC _ (by omega) hl hi,
          CubeCount.vals_gate C hC _ (by omega) hl hi]
      refine CubeCount.upper_val_congr (C.upper l i) (C.vals (g, x) d) (C.vals (g, y) d) ?_
      intro l' i' neg hm
      obtain ⟨hl', hi'⟩ := hC.wires l (by omega) hl i hi l' i' neg hm
      exact ih l' hl' (hl'.trans hl) i' hi'

variable {G : Type*} [AddCommGroup G]

/-- Fixing any table translates the encoder image injectively into the totals. -/
theorem image_le_totals (u : Tuple b B → G) (v : Table b → G) (g : Table b) :
    (univ.image u).card ≤ (Thm7.totals u v).card := by
  refine card_le_card_of_injOn (fun z => z + v g) ?_ ?_
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact Thm7.mem_totals u v (g, x)
  · exact fun _ _ _ _ h => add_right_cancel h

/-- A fixed message of exactly the image size suffices to simulate the selected
circuit on every input. The decoder reconstructs the total before choosing pins. -/
theorem simulate_selected (u : Tuple b B → G) (v : Table b → G) (Cf : G → Circuit b B d)
    (hw : ∀ w ∈ Thm7.totals u v, (Cf w).WF)
    (ht : ∀ w ∈ Thm7.totals u v, (visibleBits (Cf w)).card ≤ t) :
    ∃ (enc : Tuple b B → Fin (univ.image u).card)
      (dec : Table b → Fin (univ.image u).card → ProbeTree (Pos b B)),
      (∀ g m, (dec g m).depth ≤ t) ∧
      (∀ g x, (dec g (enc x)).eval (bits x) = (Cf (u x + v g)).eval (g, x)) ∧
      corr enc dec = Thm7.selCorr u v Cf := by
  let E : ↥(univ.image u) ≃ Fin (univ.image u).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let enc := fun x => E ⟨u x, mem_image_of_mem u (mem_univ x)⟩
  let D := fun (g : Table b) (C : Circuit b B d) =>
    listTree (fun a : Pos b B → Bool => C.eval (g, fun i j => a (i, j)))
      (visibleBits C).toList (fun _ => false)
  let dec := fun g m => D g (Cf ((E.symm m).val + v g))
  have he : ∀ g x, (dec g (enc x)).eval (bits x) = (Cf (u x + v g)).eval (g, x) := by
    intro g x
    simp only [dec, enc, E.symm_apply_apply, D, listTree_eval]
    apply eval_of_visibleBits _ (hw _ (Thm7.mem_totals u v (g, x)))
    rintro ⟨i, j⟩ hp
    simp [bits, hp]
  refine ⟨enc, dec, ?_, he, ?_⟩
  · intro g m
    simp only [dec, D, listTree_depth, length_toList]
    apply ht
    obtain ⟨x, _, hx⟩ := mem_image.mp (E.symm m).property
    rw [← hx]
    exact Thm7.mem_totals u v (g, x)
  · unfold corr Thm7.selCorr
    rw [← univ_product_univ, expect_product]
    simp only [he, lookupSign]

/-- The full Theorem 8 converse transfers to the additive-total circuit model. -/
theorem selected_le_Cstar (u : Tuple b B → G) (v : Table b → G) (Cf : G → Circuit b B d)
    (hw : ∀ w ∈ Thm7.totals u v, (Cf w).WF)
    (ht : ∀ w ∈ Thm7.totals u v, (visibleBits (Cf w)).card ≤ t)
    {r : ℝ} (hr : ((Thm7.totals u v).card : ℝ) ≤ (2 : ℝ) ^ r) :
    Thm7.selCorr u v Cf ≤ Cstar b B t r := by
  obtain ⟨enc, dec, hd, _, he⟩ := simulate_selected u v Cf hw ht
  exact le_Cstar ⟨_, enc, dec, (Nat.cast_le.mpr (image_le_totals u v (fun _ => false))).trans hr,
    hd, he⟩

/-- In particular the logarithm of the number of *totals*, not the size of
the ambient group, must pay the fixed-fraction price. -/
theorem selected_fraction_cost {c₀ C₀ δ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b B d : ℕ) (α : ℝ), 1 ≤ b →
      c₀ * 2 ^ b / b ≤ (B : ℝ) → (B : ℝ) ≤ C₀ * 2 ^ b / b → 0 ≤ α → α < 1 →
      ∀ (u : Tuple b B → G) (v : Table b → G) (Cf : G → Circuit b B d),
        (∀ w ∈ Thm7.totals u v, (Cf w).WF) →
        (∀ w ∈ Thm7.totals u v, (visibleBits (Cf w)).card ≤ fractionReads b B α) →
        δ ≤ Thm7.selCorr u v Cf →
        fractionCost b B α - K * B ≤ Real.logb 2 (Thm7.totals u v).card := by
  obtain ⟨K, hK, h⟩ := theorem8_fraction_cost hc hC hδ hδ'
  refine ⟨K, hK, ?_⟩
  intro b B d α hb hlo hhi ha ha' u v Cf hw ht hcorr
  have hp : 0 < (Thm7.totals u v).card :=
    card_pos.mpr ⟨_, Thm7.mem_totals u v (fun _ => false, fun _ _ => false)⟩
  apply (h b B α hb hlo hhi ha ha').1 _ _ le_rfl
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hp)
  · refine hcorr.trans (selected_le_Cstar u v Cf hw ht ?_)
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hp)]

#print axioms selected_fraction_cost
#print axioms exact_fixed_message
#print axioms theorem8_fraction_cost
#print axioms simulate_selected
#print axioms selected_le_Cstar

end

end SelectiveLookup.ReadPrice
