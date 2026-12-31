module

public import MixedFamilies
public import SketchMain

@[expose] public section

/-!
# Parity recovery for one mixed comparison: the doubled instance

Paper, after Theorem 6 ("Parity recovery"): "in the prefix mass calculation the two copies have
total nonexempt read at most `2R`, even on the shared suffix. Keep the original cleared
coefficients and widths in both copies, so exempt masks stay exempt. The two additional weight
comparisons use only unary tables."

For one mixed comparison `P` on `n` bits, a level `lv`, a label `u` and an integer `l`, `double`
is the mixed instance on `2n` bits with four comparisons (`Sketch.Slot`): `P` read on the first
word (`left`), `P` read through `Sketch.mixMap lv` (`right`), and `H ≥ l`, `H ≥ l + 1` with
`H = Sketch.Hn lv u` (unary tables, no parities). Main facts:

* `double_answer_*`: its answers;
* `double_width_left/right`: both copies keep the original width;
* `double_readBound`: the original read bound `R` gives read bound `2R`, with the same `q`.
-/


namespace ThresholdCounting.Mixed
open Finset ParityScope ProductPanel

/-! ### Tables moved along an injection -/

section Tables
variable {I I' : Type} {d d' : ℕ}

/-- The table `t` read through the injection `g`. -/
def relabelT (g : I ↪ I') (t : RationalTable (fun _ : I => Bool) d) (hd : d ≤ d') :
    RationalTable (fun _ : I' => Bool) d' :=
  ⟨t.scope.map g, by rw [card_map]; exact t.size.trans hd,
    fun r' => t.entry fun i => r' ⟨g i, mem_map_of_mem g i.2⟩⟩

lemma relabelT_value (g : I ↪ I') (t : RationalTable (fun _ : I => Bool) d) (hd : d ≤ d')
    (x : Bits I') : (relabelT g t hd).value x = t.value (x ∘ g) := rfl

variable [DecidableEq I] [DecidableEq I']

/-- Assignments on the moved scope correspond to assignments on the scope. -/
noncomputable def assignEquiv (g : I ↪ I') (s : Finset I) :
    (∀ _ : (s.map g), Bool) ≃ (∀ _ : s, Bool) :=
  Equiv.ofBijective (fun r' i => r' ⟨g i, mem_map_of_mem g i.2⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun r1 r2 h => funext fun i' => ?_, ?_⟩
    · obtain ⟨i, hi, e⟩ := mem_map.mp i'.2
      have := congrFun h ⟨i, hi⟩
      have e' : (⟨g i, mem_map_of_mem g hi⟩ : (s.map g)) = i' := Subtype.ext e
      rw [← e']
      exact this
    · simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_coe,
        card_map])

lemma relabelT_entry (g : I ↪ I') (t : RationalTable (fun _ : I => Bool) d) (hd : d ≤ d')
    (r' : ∀ _ : (t.scope.map g), Bool) :
    (relabelT g t hd).entry r' = t.entry (assignEquiv g t.scope r') := rfl

lemma relabelT_den (g : I ↪ I') (t : RationalTable (fun _ : I => Bool) d) (hd : d ≤ d') :
    (relabelT g t hd).den = t.den := by
  unfold RationalTable.den
  exact Fintype.prod_equiv (assignEquiv g t.scope) _ _ fun r' => rfl

lemma relabelT_bits (g : I ↪ I') (t : RationalTable (fun _ : I => Bool) d) (hd : d ≤ d') :
    (relabelT g t hd).bits = t.bits := by
  unfold RationalTable.bits
  exact Fintype.sum_equiv (assignEquiv g t.scope) _ _ fun r' => rfl

lemma relabelT_cap (g : I ↪ I') (t : RationalTable (fun _ : I => Bool) d) (hd : d ≤ d') :
    (relabelT g t hd).fraction.cap = t.fraction.cap := by
  have hs (r' : ∀ _ : (t.scope.map g), Bool) :
      (relabelT g t hd).scaled r' = t.scaled (assignEquiv g t.scope r') := by
    unfold RationalTable.scaled
    rw [relabelT_den]
    rfl
  unfold RationalTable.fraction
  dsimp only
  refine le_antisymm (Finset.sup_le fun r' _ => ?_) (Finset.sup_le fun r _ => ?_)
  · exact (congrArg Int.natAbs (hs r')).trans_le
      (le_sup (f := fun r => (t.scaled r).natAbs) (mem_univ _))
  · have := le_sup (f := fun r' => ((relabelT g t hd).scaled r').natAbs)
      (mem_univ ((assignEquiv g t.scope).symm r))
    rw [hs, Equiv.apply_symm_apply] at this
    exact this

lemma relabelT_fden (g : I ↪ I') (t : RationalTable (fun _ : I => Bool) d) (hd : d ≤ d') :
    (relabelT g t hd).fraction.den = t.fraction.den := relabelT_den g t hd

/-- The zero table. -/
def zeroT : RationalTable (fun _ : I' => Bool) d' := ⟨∅, by simp, fun _ => 0⟩

omit [DecidableEq I'] in
lemma zeroT_value (x : Bits I') : (zeroT (d' := d')).value x = 0 := rfl

lemma zeroT_den : (zeroT (I' := I') (d' := d')).den = 1 := by
  simp [zeroT, RationalTable.den]

lemma zeroT_cap : (zeroT (I' := I') (d' := d')).fraction.cap = 0 := by
  simp [zeroT, RationalTable.fraction, RationalTable.scaled]

lemma zeroT_bits : (zeroT (I' := I') (d' := d')).bits = 2 := by
  have h1 : Fintype.card (∀ _ : (zeroT (I' := I') (d' := d')).scope, Bool) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨fun i => (Finset.notMem_empty _ i.2).elim,
      fun r => funext fun i => (Finset.notMem_empty _ i.2).elim⟩
  have h2 : ∀ r : (∀ _ : (zeroT (I' := I') (d' := d')).scope, Bool),
      scalarBits ((zeroT (I' := I') (d' := d')).entry r) = 2 := fun r => rfl
  unfold RationalTable.bits
  rw [sum_congr rfl fun r _ => h2 r, sum_const, card_univ, h1, smul_eq_mul]

/-- One bit `k`, counted when `on`. -/
def unitT (hd : 1 ≤ d') (on : Bool) (k : I') : RationalTable (fun _ : I' => Bool) d' :=
  ⟨{k}, by simpa using hd, fun r => if on && r ⟨k, mem_singleton_self k⟩ then 1 else 0⟩

omit [DecidableEq I'] in
lemma unitT_value (hd : 1 ≤ d') (on : Bool) (k : I') (x : Bits I') :
    (unitT hd on k).value x = if on && x k then 1 else 0 := rfl

lemma unitT_den (hd : 1 ≤ d') (on : Bool) (k : I') : (unitT hd on k).den = 1 := by
  unfold RationalTable.den
  refine prod_eq_one fun r _ => ?_
  simp only [unitT]
  split <;> simp

lemma unitT_cap (hd : 1 ≤ d') (on : Bool) (k : I') : (unitT hd on k).fraction.cap ≤ 1 := by
  unfold RationalTable.fraction
  dsimp only
  refine Finset.sup_le fun r _ => ?_
  simp only [RationalTable.scaled, unitT_den]
  simp only [unitT]
  split <;> simp

lemma unitT_bits (hd : 1 ≤ d') (on : Bool) (k : I') : (unitT hd on k).bits ≤ 4 := by
  unfold RationalTable.bits
  have h (r : ∀ _ : ({k} : Finset I'), Bool) : scalarBits ((unitT hd on k).entry r) ≤ 2 := by
    simp only [unitT]
    split <;> simp [scalarBits]
  calc _ ≤ ∑ _r : (∀ _ : ({k} : Finset I'), Bool), 2 := sum_le_sum fun r _ => h r
    _ = 4 := by simp [Fintype.card_pi, Fintype.card_bool]

end Tables

lemma chi_mapE {I I' : Type} [DecidableEq I'] (g : I ↪ I') (a : Finset I) (x : Bits I') :
    chi (a.map g) x = chi a (x ∘ g) := by
  unfold chi
  rw [prod_map]
  rfl

/-! ### Masks through their coefficient function -/

namespace MixedInput
variable {I K : Type} [DecidableEq I]
  {J : K → Type} {d : ℕ} (P : MixedInput I K J d) (ko : Order K)

section Coefficients
variable [∀ i, Fintype (J i)]

/-- The merged integer coefficient of an arbitrary mask. -/
def coefOf (i : K) (m : Finset I) : ℤ :=
  (((P.par i).filter fun t => t.1 = m).map fun t => scale t.2 (P.den i)).sum

lemma coef_eq_coefOf (i : K) (a : P.Mk ko) : P.coef ko i a = P.coefOf i (P.mask ko a) := rfl

omit [∀ i, Fintype (J i)] in
lemma mem_maskList_iff (m : Finset I) :
    m ∈ P.maskList ko ↔ m ≠ ∅ ∧ ∃ i, ∃ t ∈ P.par i, t.1 = m := by
  unfold maskList
  rw [List.mem_dedup, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h1
    obtain ⟨t, ht, e⟩ := List.mem_map.mp hi
    exact ⟨by simpa using h2, i, t, ht, e⟩
  · rintro ⟨hne, i, t, ht, e⟩
    exact ⟨List.mem_flatMap.mpr ⟨i, ko.all i, List.mem_map.mpr ⟨t, ht, e⟩⟩, by simpa using hne⟩

lemma coefOf_eq_zero {i : K} {m : Finset I} (h : ∀ t ∈ P.par i, t.1 ≠ m) : P.coefOf i m = 0 := by
  unfold coefOf
  rw [List.filter_eq_nil_iff.mpr (fun t ht => by simpa using h t ht)]
  rfl

end Coefficients

lemma mask_injective : Function.Injective (P.mask ko) := fun _ _ h =>
  (P.maskList_nodup ko).get_inj_iff.mp h

lemma mem_maskList_mask (a : P.Mk ko) : P.mask ko a ∈ P.maskList ko := List.get_mem _ _

/-- Sums over mask indices are sums over the finset of distinct masks. -/
lemma sum_mk {α : Type} [AddCommMonoid α] (g : Finset I → α) :
    ∑ a : P.Mk ko, g (P.mask ko a) = ∑ m ∈ (P.maskList ko).toFinset, g m := by
  rw [← Finset.sum_image (f := g) (s := univ) (g := P.mask ko)
    (fun _ _ _ _ h => P.mask_injective ko h)]
  congr 1
  ext m
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨a, rfl⟩; exact P.mem_maskList_mask ko a
  · intro hm
    obtain ⟨a, ha⟩ := List.get_of_mem hm
    exact ⟨a, ha⟩

lemma card_mk (p : Finset I → Prop) [DecidablePred p] :
    #{a : P.Mk ko | p (P.mask ko a)} = #{m ∈ (P.maskList ko).toFinset | p m} := by
  have := P.sum_mk ko (fun m => if p m then 1 else 0)
  simpa [Finset.sum_boole] using this

variable [∀ i, Fintype (J i)]

/-- Exemption as a predicate on masks: `2 c_i(m) / 2^{b_i} ∈ 2^{-q} ℤ` for every comparison. -/
def exemptM (q : ℕ) (m : Finset I) : Prop :=
  ∀ i, ((2 : ℚ) ^ q * (2 * (P.coefOf i m : ℚ) / (2 * half (P.width ko i)))).den = 1

variable [Fintype K]

instance (q : ℕ) (m : Finset I) : Decidable (P.exemptM ko q m) := by
  unfold exemptM; infer_instance

lemma mem_exempt_iff (q : ℕ) (a : P.Mk ko) :
    a ∈ P.exempt ko q ↔ P.exemptM ko q (P.mask ko a) := by
  constructor
  · intro h i
    exact (Finset.mem_filter.mp h).2 i
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => h i⟩

omit [Fintype K] in
lemma exemptM_of_zero {q : ℕ} {m : Finset I} (h : ∀ i, P.coefOf i m = 0) : P.exemptM ko q m := by
  intro i
  rw [h i]
  norm_num

/-- The read bound in terms of masks. -/
lemma readBound_card {q R : ℕ} (hR : P.ReadBound ko q R) (y : I) :
    #{m ∈ (P.maskList ko).toFinset | ¬ P.exemptM ko q m ∧ y ∈ m} ≤ R := by
  have := P.card_mk ko (fun m => ¬ P.exemptM ko q m ∧ y ∈ m)
  rw [← this]
  refine le_trans (le_of_eq ?_) (hR y)
  congr 1
  ext a
  simp [mem_exempt_iff]


end MixedInput

/-! ### The doubled instance -/

open Sketch (Slot Pair mixMap mixMap_injective onBit Hn pre)

/-- Summand index of the doubled instance: the original summands for the two copies of the
comparison, one bit for each weight comparison. -/
def dJ (Jt : Type) (n : ℕ) : Slot → Type
  | .left => Jt
  | .right => Jt
  | .low => Pair n
  | .high => Pair n

instance dJ_deq (Jt : Type) [DecidableEq Jt] (n : ℕ) : ∀ s : Slot, DecidableEq (dJ Jt n s)
  | .left => inferInstanceAs (DecidableEq Jt)
  | .right => inferInstanceAs (DecidableEq Jt)
  | .low => inferInstanceAs (DecidableEq (Pair n))
  | .high => inferInstanceAs (DecidableEq (Pair n))

instance dJ_fintype (Jt : Type) [Fintype Jt] (n : ℕ) : ∀ s : Slot, Fintype (dJ Jt n s)
  | .left => inferInstanceAs (Fintype Jt)
  | .right => inferInstanceAs (Fintype Jt)
  | .low => inferInstanceAs (Fintype (Pair n))
  | .high => inferInstanceAs (Fintype (Pair n))

/-- `Sum.inl` as an embedding. -/
def emInl (n : ℕ) : Fin n ↪ Pair n := ⟨Sum.inl, Sum.inl_injective⟩

/-- `mixMap lv` as an embedding. -/
def emMix (n lv : ℕ) : Fin n ↪ Pair n := ⟨mixMap lv, mixMap_injective lv⟩

@[simp] lemma emInl_apply (n : ℕ) (i : Fin n) : emInl n i = Sum.inl i := rfl
@[simp] lemma emMix_apply (n lv : ℕ) (i : Fin n) : emMix n lv i = mixMap lv i := rfl

section Double
variable {n d : ℕ} {Jt : Type}
  (P : MixedInput (Fin n) Unit (fun _ => Jt) d)
  (lv : ℕ) (u : Fin n → Bool) (l : ℕ)

/-- The tables of the doubled instance. -/
def dTab : ∀ s, dJ Jt n s → RationalTable (fun _ : Pair n => Bool) (max 1 d)
  | .left, j => relabelT (emInl n) (P.tab () j) (le_max_right 1 d)
  | .right, j => relabelT (emMix n lv) (P.tab () j) (le_max_right 1 d)
  | .low, k => unitT (le_max_left 1 d) (onBit lv u k) k
  | .high, k => unitT (le_max_left 1 d) (onBit lv u k) k

/-- The parity terms of the doubled instance. -/
def dPar : Slot → List (Finset (Pair n) × ℚ)
  | .left => (P.par ()).map fun t => (t.1.map (emInl n), t.2)
  | .right => (P.par ()).map fun t => (t.1.map (emMix n lv), t.2)
  | .low => []
  | .high => []

/-- The thresholds of the doubled instance. -/
def dThr : Slot → ℚ
  | .left => P.thr ()
  | .right => P.thr ()
  | .low => l
  | .high => l + 1

/-- Orientations: the two copies keep the original one, the weight comparisons are weak. -/
def dStrict : Slot → Bool
  | .left => P.strict ()
  | .right => P.strict ()
  | .low => false
  | .high => false

/-- **The doubled mixed instance** of the parity-recovery corollary: the comparison on the first
word, the comparison read through `mixMap lv`, and the two weight comparisons `H ≥ l`,
`H ≥ l + 1`, all on `2n` bits. -/
def double : MixedInput (Pair n) Slot (dJ Jt n) (max 1 d) where
  tab := dTab P lv u
  par := dPar P lv
  thr := dThr P l
  strict := dStrict P

@[simp] lemma double_tab (s : Slot) (j : dJ Jt n s) : (double P lv u l).tab s j = dTab P lv u s j :=
  rfl
@[simp] lemma double_par (s : Slot) : (double P lv u l).par s = dPar P lv s := rfl
@[simp] lemma double_thr (s : Slot) : (double P lv u l).thr s = dThr P l s := rfl
@[simp] lemma double_strict (s : Slot) : (double P lv u l).strict s = dStrict P s := rfl

/-! ### Its answers -/

lemma parSum_map {I I' : Type} [DecidableEq I'] (g : I ↪ I') (ll : List (Finset I × ℚ))
    (x : Bits I') : parSum (ll.map fun t => (t.1.map g, t.2)) x = parSum ll (x ∘ g) := by
  unfold parSum
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp [chi_mapE]

variable [Fintype Jt]

lemma double_total_left (x : Bits (Pair n)) :
    (double P lv u l).total x .left = P.total (x ∘ Sum.inl) () := by
  simp only [MixedInput.total, double_tab, double_par, dTab, dPar]
  rw [parSum_map]
  rfl

lemma double_total_right (x : Bits (Pair n)) :
    (double P lv u l).total x .right = P.total (x ∘ mixMap lv) () := by
  simp only [MixedInput.total, double_tab, double_par, dTab, dPar]
  rw [parSum_map]
  rfl

lemma double_total_weight (x : Bits (Pair n)) (s : Slot) (hs : s = .low ∨ s = .high) :
    (double P lv u l).total x s = Hn lv u x := by
  have hsum : ∑ j : dJ Jt n s, ((double P lv u l).tab s j).value x =
      ∑ k : Pair n, (if onBit lv u k && x k then 1 else 0 : ℚ) := by
    cases hs with
    | inl h => subst h
               exact sum_congr rfl fun k _ => unitT_value (le_max_left 1 d) _ k x
    | inr h => subst h
               exact sum_congr rfl fun k _ => unitT_value (le_max_left 1 d) _ k x
  have hpar : parSum ((double P lv u l).par s) x = 0 := by
    cases hs with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  unfold MixedInput.total
  rw [hsum, hpar, add_zero, Hn]
  push_cast
  exact (sum_congr rfl fun k _ => by split <;> simp).symm

/-- The answers of the doubled instance are exactly the four answers of the paper. -/
theorem double_answer (x : Bits (Pair n)) :
    (double P lv u l).answer x .left = P.answer (x ∘ Sum.inl) () ∧
    (double P lv u l).answer x .right = P.answer (x ∘ mixMap lv) () ∧
    (double P lv u l).answer x .low = decide ((l : ℚ) ≤ Hn lv u x) ∧
    (double P lv u l).answer x .high = decide (((l : ℚ) + 1) ≤ Hn lv u x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [MixedInput.answer, double_strict, dStrict, double_thr, dThr,
      double_total_left]
  · simp only [MixedInput.answer, double_strict, dStrict, double_thr, dThr,
      double_total_right]
  · simp only [MixedInput.answer, double_strict, dStrict, double_thr, dThr,
      double_total_weight P lv u l x .low (Or.inl rfl)]
    rfl
  · simp only [MixedInput.answer, double_strict, dStrict, double_thr, dThr,
      double_total_weight P lv u l x .high (Or.inr rfl)]
    rfl

end Double

/-! ### Denominators, constants and coefficients of the two copies -/

/-- The order of the four comparisons. -/
abbrev dOrder : Order Slot := Sketch.ordSlot

/-- The order of the single original comparison. -/
def ordUnit : Order Unit := ⟨[()], by simp, fun _ => by simp⟩

lemma mapped_sum {I I' : Type} [DecidableEq I] [DecidableEq I'] (g : I ↪ I')
    (L : List (Finset I × ℚ)) (D : ℕ) (m : Finset I) :
    (((L.map fun t => (t.1.map g, t.2)).filter fun t => t.1 = m.map g).map
        fun t => scale t.2 D).sum = ((L.filter fun t => t.1 = m).map fun t => scale t.2 D).sum := by
  rw [List.filter_map, List.map_map]
  have hp : ((fun t : Finset I' × ℚ => decide (t.1 = m.map g)) ∘
      fun t : Finset I × ℚ => (t.1.map g, t.2)) = fun t => decide (t.1 = m) := by
    funext t
    simp only [Function.comp_apply, decide_eq_decide]
    exact ⟨fun h => Finset.map_injective _ h, fun h => by rw [h]⟩
  rw [hp]
  rfl

section Copy
variable {n d : ℕ} {Jt : Type}
  (P : MixedInput (Fin n) Unit (fun _ => Jt) d) (lv : ℕ) (u : Fin n → Bool) (l : ℕ)

/-- The two copies are given by these embeddings. -/
def cpEm : Bool → (Fin n ↪ Pair n)
  | false => emInl n
  | true => emMix n lv

/-- Left is copy `false`, right is copy `true`. -/
def cpSlot : Bool → Slot
  | false => .left
  | true => .right

lemma dPar_cp (c : Bool) :
    (double P lv u l).par (cpSlot c) = (P.par ()).map fun t => (t.1.map (cpEm lv c), t.2) := by
  cases c <;> rfl

lemma dThr_cp (c : Bool) : (double P lv u l).thr (cpSlot c) = P.thr () := by cases c <;> rfl

lemma dStrict_cp (c : Bool) : (double P lv u l).strict (cpSlot c) = P.strict () := by
  cases c <;> rfl

variable [Fintype Jt]

lemma dTabProd_cp (c : Bool) :
    ∏ j : dJ Jt n (cpSlot c), ((double P lv u l).tab (cpSlot c) j).den = ∏ j, (P.tab () j).den := by
  cases c <;> simp only [cpSlot] <;>
    exact prod_congr rfl fun j _ => relabelT_den _ (P.tab () j) (le_max_right 1 d)

lemma dDen_cp (c : Bool) : (double P lv u l).den (cpSlot c) = P.den () := by
  unfold MixedInput.den
  rw [dTabProd_cp, dThr_cp, dPar_cp, List.map_map]
  rfl

lemma dConstant_cp (c : Bool) : (double P lv u l).constant (cpSlot c) = P.constant () := by
  unfold MixedInput.constant
  rw [dDen_cp, dThr_cp, dStrict_cp, dPar_cp]
  have h : (∅ : Finset (Fin n)).map (cpEm lv c) = ∅ := Finset.map_empty _
  rw [show (fun t : Finset (Pair n) × ℚ => decide (t.1 = ∅)) =
      (fun t => decide (t.1 = (∅ : Finset (Fin n)).map (cpEm lv c))) by rw [h]]
  rw [mapped_sum (cpEm lv c) (P.par ()) (P.den ()) ∅]

lemma dCoefOf_cp (c : Bool) (m : Finset (Pair n)) :
    (double P lv u l).coefOf (cpSlot c) m =
      (((P.par ()).filter fun t => t.1.map (cpEm lv c) = m).map
        fun t => scale t.2 (P.den ())).sum := by
  unfold MixedInput.coefOf
  rw [dPar_cp, List.filter_map, List.map_map, dDen_cp]
  rfl

lemma dCoefOf_cp_map (c : Bool) (a : Finset (Fin n)) :
    (double P lv u l).coefOf (cpSlot c) (a.map (cpEm lv c)) = P.coefOf () a := by
  unfold MixedInput.coefOf
  rw [dPar_cp, dDen_cp, mapped_sum (cpEm lv c) (P.par ()) (P.den ()) a]

lemma dCoefOf_cp_zero (c : Bool) {m : Finset (Pair n)} (hm : m ≠ ∅)
    (h : ∀ a ∈ P.maskList ordUnit, a.map (cpEm lv c) ≠ m) :
    (double P lv u l).coefOf (cpSlot c) m = 0 := by
  rw [dCoefOf_cp, List.filter_eq_nil_iff.mpr, List.map_nil]
  · rfl
  · intro t ht he
    simp only [decide_eq_true_eq] at he
    by_cases h0 : t.1 = ∅
    · rw [h0] at he; simp at he; exact hm he.symm
    · exact h t.1 ((P.mem_maskList_iff ordUnit t.1).mpr ⟨h0, (), t, ht, rfl⟩) he

lemma dCoefOf_weight (s : Slot) (hs : s = .low ∨ s = .high) (m : Finset (Pair n)) :
    (double P lv u l).coefOf s m = 0 := by
  unfold MixedInput.coefOf
  cases hs with
  | inl h => subst h; rfl
  | inr h => subst h; rfl

omit [Fintype Jt] in
/-- Masks of the doubled instance: the masks of `P`, moved by the two embeddings. -/
lemma dMask_mem {m : Finset (Pair n)} (hm : m ∈ (double P lv u l).maskList dOrder) :
    ∃ c : Bool, ∃ a ∈ P.maskList ordUnit, a.map (cpEm lv c) = m := by
  obtain ⟨hne, s, t, ht, rfl⟩ := ((double P lv u l).mem_maskList_iff dOrder m).mp hm
  have hcp : ∀ c : Bool, t ∈ (double P lv u l).par (cpSlot c) →
      ∃ c : Bool, ∃ a ∈ P.maskList ordUnit, a.map (cpEm lv c) = t.1 := by
    intro c hc
    rw [dPar_cp] at hc
    obtain ⟨t0, ht0, e⟩ := List.mem_map.mp hc
    have h0 : t0.1 ≠ ∅ := by
      intro h
      rw [← e] at hne
      simp [h] at hne
    refine ⟨c, t0.1, (P.mem_maskList_iff ordUnit t0.1).mpr ⟨h0, (), t0, ht0, rfl⟩, ?_⟩
    rw [← e]
  cases s with
  | left => exact hcp false ht
  | right => exact hcp true ht
  | low => exact absurd ht (by simp [double_par, dPar])
  | high => exact absurd ht (by simp [double_par, dPar])

omit [Fintype Jt] in
lemma dMask_of (c : Bool) {a : Finset (Fin n)} (ha : a ∈ P.maskList ordUnit) :
    a.map (cpEm lv c) ∈ (double P lv u l).maskList dOrder := by
  obtain ⟨hne, i, t, ht, e⟩ := (P.mem_maskList_iff ordUnit a).mp ha
  refine ((double P lv u l).mem_maskList_iff dOrder _).mpr ⟨?_, cpSlot c,
    (t.1.map (cpEm lv c), t.2), ?_, by rw [e]⟩
  · simp only [ne_eq, Finset.map_eq_empty]
    exact hne
  · rw [dPar_cp]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩

/-- The copies keep the original sum of absolute coefficients. -/
lemma dCoefSum_cp (c : Bool) :
    ∑ A : (double P lv u l).Mk dOrder,
        ((double P lv u l).coef dOrder (cpSlot c) A).natAbs =
      ∑ a : P.Mk ordUnit, (P.coef ordUnit () a).natAbs := by
  simp only [MixedInput.coef_eq_coefOf]
  rw [(double P lv u l).sum_mk dOrder
      (fun m => ((double P lv u l).coefOf (cpSlot c) m).natAbs),
    P.sum_mk ordUnit (fun m => (P.coefOf () m).natAbs)]
  have hsub : (P.maskList ordUnit).toFinset.image (fun a => a.map (cpEm lv c)) ⊆
      ((double P lv u l).maskList dOrder).toFinset := by
    intro m hm
    simp only [Finset.mem_image, List.mem_toFinset] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    exact List.mem_toFinset.mpr (dMask_of P lv u l c ha)
  have hzero : ∀ m ∈ ((double P lv u l).maskList dOrder).toFinset,
      m ∉ (P.maskList ordUnit).toFinset.image (fun a => a.map (cpEm lv c)) →
      ((double P lv u l).coefOf (cpSlot c) m).natAbs = 0 := by
    intro m hm hnot
    simp only [Finset.mem_image, List.mem_toFinset, not_exists, not_and] at hnot
    have hne : m ≠ ∅ :=
      (((double P lv u l).mem_maskList_iff dOrder m).mp (List.mem_toFinset.mp hm)).1
    rw [dCoefOf_cp_zero P lv u l c hne fun a ha e => hnot a ha e]
    rfl
  calc ∑ m ∈ ((double P lv u l).maskList dOrder).toFinset,
        ((double P lv u l).coefOf (cpSlot c) m).natAbs
      = ∑ m ∈ (P.maskList ordUnit).toFinset.image (fun a => a.map (cpEm lv c)),
          ((double P lv u l).coefOf (cpSlot c) m).natAbs :=
        (Finset.sum_subset hsub hzero).symm
    _ = ∑ a ∈ (P.maskList ordUnit).toFinset,
          ((double P lv u l).coefOf (cpSlot c) (a.map (cpEm lv c))).natAbs :=
        Finset.sum_image fun x _ y _ h => Finset.map_injective _ h
    _ = _ := sum_congr rfl fun a _ => by rw [dCoefOf_cp_map]

lemma dCapSum_cp (c : Bool) :
    ∑ j : dJ Jt n (cpSlot c), ((double P lv u l).tab (cpSlot c) j).fraction.cap *
        ((double P lv u l).den (cpSlot c) / ((double P lv u l).tab (cpSlot c) j).den) =
      ∑ j : Jt, (P.tab () j).fraction.cap * (P.den () / (P.tab () j).den) := by
  rw [dDen_cp]
  cases c <;> simp only [cpSlot] <;> refine sum_congr rfl fun j _ => ?_ <;>
    simp only [double_tab, dTab, relabelT_cap, relabelT_den]

/-- **Both copies keep the original width.** -/
theorem dWidth_cp (c : Bool) :
    (double P lv u l).width dOrder (cpSlot c) = P.width ordUnit () := by
  unfold MixedInput.width MixedInput.bound
  rw [dConstant_cp, dCoefSum_cp, dCapSum_cp]

end Copy

/-! ### The read bound of the doubled instance -/

/-- The original coordinate behind a coordinate of the doubled instance. -/
def idx {n : ℕ} : Pair n → Fin n := Sum.elim id id

lemma mem_map_emInl {n : ℕ} {a : Finset (Fin n)} {y : Pair n} (h : y ∈ a.map (emInl n)) :
    idx y ∈ a := by
  obtain ⟨i, hi, e⟩ := Finset.mem_map.mp h
  rw [← e]
  simpa [idx] using hi

lemma mem_map_emMix {n lv : ℕ} {a : Finset (Fin n)} {y : Pair n} (h : y ∈ a.map (emMix n lv)) :
    idx y ∈ a := by
  obtain ⟨i, hi, e⟩ := Finset.mem_map.mp h
  rw [← e]
  have : idx (mixMap lv i) = i := by
    unfold idx mixMap
    split <;> rfl
  rwa [emMix_apply, this]

lemma mem_map_cpEm {n lv : ℕ} {c : Bool} {a : Finset (Fin n)} {y : Pair n}
    (h : y ∈ a.map (cpEm lv c)) : idx y ∈ a := by
  cases c
  · exact mem_map_emInl h
  · exact mem_map_emMix h

section Read
variable {n d : ℕ} {Jt : Type} [Fintype Jt]
  (P : MixedInput (Fin n) Unit (fun _ => Jt) d) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (q : ℕ)

/-- A nonexempt mask of the doubled instance comes from a nonexempt mask of `P`. -/
lemma dNonexempt {m : Finset (Pair n)} (hm : m ∈ (double P lv u l).maskList dOrder)
    (hne : ¬ (double P lv u l).exemptM dOrder q m) :
    ∃ c : Bool, ∃ a ∈ P.maskList ordUnit, ¬ P.exemptM ordUnit q a ∧ a.map (cpEm lv c) = m := by
  have hm0 : m ≠ ∅ := (((double P lv u l).mem_maskList_iff dOrder m).mp hm).1
  by_contra hcon
  rw [not_exists] at hcon
  simp only [not_exists, not_and] at hcon
  refine hne fun s => ?_
  have hslot : ∀ c : Bool, ((2 : ℚ) ^ q * (2 * ((double P lv u l).coefOf (cpSlot c) m : ℚ) /
      (2 * half ((double P lv u l).width dOrder (cpSlot c))))).den = 1 := by
    intro c
    by_cases hex : ∃ a ∈ P.maskList ordUnit, a.map (cpEm lv c) = m
    · obtain ⟨a, ha, rfl⟩ := hex
      have hae : P.exemptM ordUnit q a := by
        by_contra hna
        exact (hcon c a ha hna) rfl
      rw [dCoefOf_cp_map, dWidth_cp]
      exact hae ()
    · simp only [not_exists, not_and] at hex
      rw [dCoefOf_cp_zero P lv u l c hm0 hex]
      norm_num
  cases s with
  | left => exact hslot false
  | right => exact hslot true
  | low =>
    rw [dCoefOf_weight P lv u l .low (Or.inl rfl)]
    norm_num
  | high =>
    rw [dCoefOf_weight P lv u l .high (Or.inr rfl)]
    norm_num

/-- **The doubled instance has read bound `2R` at the same `q`** (paper: "the two copies have
total nonexempt read at most `2R`, even on the shared suffix"). -/
theorem double_readBound {R : ℕ} (hR : P.ReadBound ordUnit q R) :
    (double P lv u l).ReadBound dOrder q (2 * R) := by
  intro y
  set A : Finset (Finset (Fin n)) :=
    {a ∈ (P.maskList ordUnit).toFinset | ¬ P.exemptM ordUnit q a ∧ idx y ∈ a} with hA
  have hcard : A.card ≤ R := P.readBound_card ordUnit hR (idx y)
  have hsub : #{a : (double P lv u l).Mk dOrder |
      a ∉ (double P lv u l).exempt dOrder q ∧ y ∈ (double P lv u l).mask dOrder a} ≤
      ((A.image fun a => a.map (emInl n)) ∪ (A.image fun a => a.map (emMix n lv))).card := by
    refine Finset.card_le_card_of_injOn ((double P lv u l).mask dOrder) (fun a ha => ?_)
      (fun x _ y _ h => (double P lv u l).mask_injective dOrder h)
    obtain ⟨hnex, hy⟩ := (Finset.mem_filter.mp ha).2
    rw [(double P lv u l).mem_exempt_iff dOrder q a] at hnex
    obtain ⟨c, a0, ha0, hna0, he⟩ := dNonexempt P lv u l q
      ((double P lv u l).mem_maskList_mask dOrder a) hnex
    have haA : a0 ∈ A := by
      rw [hA]
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha0, hna0, mem_map_cpEm (he ▸ hy)⟩
    cases c
    · exact Finset.mem_union_left _ (he ▸ Finset.mem_image_of_mem _ haA)
    · exact Finset.mem_union_right _ (he ▸ Finset.mem_image_of_mem _ haA)
  have hunion := Finset.card_union_le (A.image fun a => a.map (emInl n))
    (A.image fun a => a.map (emMix n lv))
  have h1 := (Finset.card_image_le (s := A) (f := fun a : Finset (Fin n) => a.map (emInl n)))
  have h2 := (Finset.card_image_le (s := A) (f := fun a : Finset (Fin n) => a.map (emMix n lv)))
  omega

end Read

end ThresholdCounting.Mixed
