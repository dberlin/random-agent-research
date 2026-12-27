module

public import MixedSelect

@[expose] public section

/-!
# Recursive estimation for mixed tests (Theorem 6, proof)

Paper, Theorem 6 proof: "Each Gram query is a test of the same kind ... A query at depth `D` has
scalar tables and integral exempt turns ... terminal: call the mean hypothesis at `γ/2` and round
to a dyadic value within `γ/2`; nonterminal: build a recursive list at `γ/2` and estimate the
empirical mean within `γ/2`, using exact turn summation and the Theorem 1 phase computation."

* `Sup p i`: supported letters of coordinate `i`; words of supported letters embed into bits.
* `tester p J M`: the mixed tests `ParityScope.Test I J M` as a `Tester`; it is lawful.
* `Shape ex R s g F`: table scopes `≤ s`, exempt turns on the `2^{-g}` grid, read bound `R`
  of the nonexempt rotations. Children lower `s` and `g` by one.
* `termRots`: the request handed to the mean hypothesis for a terminal test.
* `termEst`: oracle at `γ/2`, rounded to a dyadic within `γ/2`.
* `empEst`: empirical mean of the rational phases (`rationalTurn` at `γ/4`), rounded within `γ/4`.
* `mSel n`: the selection with recursion fuel `n`, error theorem `mSel_error`.
-/


namespace ThresholdCounting.Mixed
noncomputable section
open Finset ParityScope ProductPanel
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ### Supported alphabet -/

/-- The supported letters of coordinate `i`. -/
abbrev Sup (p : I → ℚ) (i : I) := {b : Bool // 0 < bitLaw p i b}

/-- A word of supported letters, as bits. -/
def emb {p : I → ℚ} (x : Word (Sup p)) : Bits I := fun i => (x i).val

/-- Rational weights of the supported letters. -/
def supWeight (p : I → ℚ) (i : I) (a : Sup p i) : ℚ := bitLaw p i a.val

/-- An explicit list of the supported letters. -/
def letters {p : I → ℚ} (_hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : I) : Roster (Sup p i) :=
  if h0 : 0 < bitLaw p i false then
    if h1 : 0 < bitLaw p i true then
      ⟨⟨false, h0⟩, [⟨true, h1⟩], by simp, by rintro ⟨b, hb⟩; cases b <;> simp⟩
    else ⟨⟨false, h0⟩, [], by simp, by
      rintro ⟨b, hb⟩; cases b
      · simp
      · exact absurd hb h1⟩
  else
    have h1 : 0 < bitLaw p i true := by
      have : ¬ 0 < 1 - p i := by simpa [bitLaw] using h0
      have : 0 < p i := by linarith
      simpa [bitLaw] using this
    ⟨⟨true, h1⟩, [], by simp, by
      rintro ⟨b, hb⟩; cases b
      · exact absurd hb h0
      · simp⟩

omit [Fintype I] in
lemma emb_pin {p : I → ℚ} (S : Finset I) (x z : Word (Sup p)) :
    emb (pin S x z) = pin S (emb x) (emb z) := by
  funext i; simp only [emb, pin]; split <;> rfl

lemma sum_sub {α β : Type} [Fintype α] [AddCommMonoid β] (P : α → Prop) [DecidablePred P]
    (f : α → β) (hf : ∀ a, ¬ P a → f a = 0) : ∑ a : {a // P a}, f a.val = ∑ a, f a := by
  rw [← Finset.sum_subtype (univ.filter P) (by simp) f]
  exact sum_filter_of_ne fun a _ h => by_contra fun hn => h (hf a hn)

omit [Fintype I] [DecidableEq I] in
lemma supWeight_total {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : I) :
    ∑ a : Sup p i, (supWeight p i a : ℝ) = 1 := by
  have h := sum_sub (fun b => 0 < bitLaw p i b) (fun b => (bitLaw p i b : ℝ))
    (fun b hb => by
      have := bitLaw_nonneg hp i b
      exact_mod_cast le_antisymm (not_lt.mp hb) this)
  simp only [supWeight]
  rw [h]
  exact_mod_cast bitLaw_total p i

omit [Fintype I] [DecidableEq I] in
lemma supWeight_nonneg {p : I → ℚ} (i : I) (a : Sup p i) : 0 ≤ (supWeight p i a : ℝ) := by
  exact_mod_cast a.2.le

/-- Means over supported words are means under the bit law. -/
lemma law_emb {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (G : Bits I → ℂ) :
    mix (law (fun i a => (supWeight p i a : ℝ))) (fun x => G (emb x)) =
      ∑ x : Bits I, (wordMass (bitLaw p) x : ℂ) * G x := by
  let F := fun y : Bits I => (wordMass (bitLaw p) y : ℂ) * G y
  have e1 : mix (law (fun i a => (supWeight p i a : ℝ))) (fun x => G (emb x)) =
      ∑ x : Word (Sup p), F (emb x) := by
    unfold mix
    refine sum_congr rfl fun x _ => ?_
    simp only [F, law, wordMass, supWeight, emb, Complex.real_smul]
    push_cast
    rfl
  let e := Equiv.subtypePiEquivPi (β := fun _ : I => Bool) (p := fun i b => 0 < bitLaw p i b)
  rw [e1, ← e.sum_comp]
  have e2 (y : {f : Bits I // ∀ i, 0 < bitLaw p i (f i)}) : emb (e y) = y.val := rfl
  simp only [e2]
  refine sum_sub (fun y : Bits I => ∀ i, 0 < bitLaw p i (y i)) F (fun y hy => ?_)
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  have z : bitLaw p i (y i) = 0 := le_antisymm hi (bitLaw_nonneg hp i _)
  simp only [F, wordMass]
  rw [prod_eq_zero (mem_univ i) z]
  simp

/-! ### Mixed tests as a lawful tester -/

variable {J M : Type} [Fintype J] [Fintype M] [DecidableEq M]

/-- The mixed tests on supported words. -/
def tester (p : I → ℚ) (J M : Type) [Fintype J] [Fintype M] : Tester (Sup p) (Test I J M) where
  val F x := F.value (emb x)
  chd F S x y := F.child ⟨S, emb x, emb y⟩

omit [Fintype I] [DecidableEq M] in
lemma tester_lawful (p : I → ℚ) : (tester p J M).Lawful where
  bound F x := by simp [tester, Test.value]
  child F S x y z := by
    simp only [tester]
    rw [Test.child_value, emb_pin, emb_pin]

/-! ### Shapes -/

/-- Table scopes at most `s`, exempt turns on the `2^{-g}` grid, nonexempt read at most `R`. -/
structure Shape (ex : Finset M) (R s g : ℕ) (F : Test I J M) : Prop where
  scope : ∀ j, (F.tab j).scope.card ≤ s
  grid : ∀ a ∈ ex, Grid g (F.rot a).u
  read : ∀ i, #{a | a ∉ ex ∧ i ∈ (F.rot a).mask} ≤ R

lemma grid_succ {g : ℕ} {u : ℚ} (h : Grid g u) : Grid (g+1) u := by
  obtain ⟨z, hz⟩ := h
  exact ⟨2 * z, by rw [pow_succ]; push_cast; rw [← hz]; ring⟩

lemma grid_mono {g g' : ℕ} {u : ℚ} (h : Grid g u) (hg : g ≤ g') : Grid g' u := by
  induction hg with
  | refl => exact h
  | step _ ih => exact grid_succ ih

omit [Fintype I] [Fintype J] in
lemma Shape.mono {ex : Finset M} {R s g s' g' : ℕ} {F : Test I J M} (h : Shape ex R s g F)
    (hs : s ≤ s') (hg : g ≤ g') : Shape ex R s' g' F :=
  ⟨fun j => (h.scope j).trans hs, fun a ha => grid_mono (h.grid a ha) hg, h.read⟩

omit [Fintype I] [Fintype J] in
lemma Shape.child {ex : Finset M} {R s g : ℕ} {F : Test I J M} (h : Shape ex R (s+1) (g+1) F)
    (z : Query I) : Shape ex R s g (F.child z) := by
  refine ⟨fun j => ?_, fun a ha => ?_, fun i => ?_⟩
  · have := Table.child_scope (F.tab j) z.fixed z.left z.right
    have := h.scope j
    simp only [Test.child]
    omega
  · exact (h.grid a ha).child z.fixed z.left z.right
  · refine (card_le_card ?_).trans (h.read i)
    intro a ha
    rw [mem_filter] at ha ⊢
    simp only [Test.child, Rotation.child] at ha
    exact ⟨mem_univ _, ha.2.1, (mem_sdiff.mp ha.2.2).1⟩

/-! ### Terminal tests and the mean hypothesis -/

/-- The scalar phase of a terminal test, in full turns. -/
def termConst (ex : Finset M) (F : Test I J M) : ℚ :=
  Int.fract ((∑ j, (F.tab j).angle (fun _ => false)) + ∑ a ∈ ex, (F.rot a).u / 2)

/-- A turn in units of `π` reduced modulo `2` (the phase is unchanged). -/
def redTurn (u : ℚ) : ℚ := 2 * Int.fract (u / 2)

lemma turn_redTurn (u : ℚ) (s : ℤ) :
    turn (((redTurn u) / 2 * s : ℚ) : ℝ) = turn ((u / 2 * s : ℚ) : ℝ) := by
  have e : (redTurn u) / 2 * s = u / 2 * s + ((-(⌊u / 2⌋ * s) : ℤ) : ℚ) := by
    simp only [redTurn, Int.fract]; push_cast; ring
  rw [e, Rat.cast_add, Rat.cast_intCast, turn_period]

/-- The rotations handed to the mean hypothesis: the scalar phase as an empty mask (turn in units
of `π`), then every nonexempt rotation, in the order `mo`. -/
def termRots (mo : Order M) (ex : Finset M) (F : Test I J M) : List (Finset I × ℚ) :=
  (∅, 2 * termConst ex F) ::
    (mo.items.filter fun a => a ∉ ex).map fun a => ((F.rot a).mask, redTurn (F.rot a).u)

lemma turn_finset_sum {T : Type} (s : Finset T) (g : T → ℝ) :
    turn (∑ i ∈ s, g i) = ∏ i ∈ s, turn (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, turn_add, ih]

lemma order_prod {T : Type} [Fintype T] [DecidableEq T] (mo : Order T) (P : T → Prop)
    [DecidablePred P] (f : T → ℂ) :
    ((mo.items.filter fun a => decide (P a)).map f).prod = ∏ a ∈ univ.filter P, f a := by
  rw [← List.prod_toFinset f (mo.unique.filter _)]
  congr 1
  ext a; simp [mo.all a]

lemma order_countP {T : Type} [Fintype T] [DecidableEq T] (mo : Order T) (P : T → Prop)
    [DecidablePred P] : mo.items.countP (fun a => decide (P a)) = #{a | P a} := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (mo.unique.filter _)]
  congr 1
  ext a; simp [mo.all a]

omit [Fintype I] in
lemma termRots_value (mo : Order M) {ex : Finset M} {R : ℕ} {F : Test I J M}
    (h : Shape ex R 0 0 F) (x : Bits I) :
    F.value x = ((termRots mo ex F).map fun t => rotFactor t.1 t.2 x).prod := by
  have hz (j : J) : (F.tab j).scope.card = 0 := Nat.eq_zero_of_le_zero (h.scope j)
  rw [F.terminal hz x, ← prod_filter_mul_prod_filter_not univ (fun a => a ∈ ex)]
  have hex : ∏ a ∈ univ.filter (fun a => a ∈ ex), turn ((F.rot a).angle x : ℝ) =
      ∏ a ∈ ex, turn (((F.rot a).u / 2 : ℚ) : ℝ) := by
    rw [filter_mem_eq_inter, univ_inter]
    exact prod_congr rfl fun a ha => Grid.constant (h.grid a ha) x
  rw [hex]
  simp only [termRots, List.map_cons, List.prod_cons, List.map_map]
  have hc : rotFactor ∅ (2 * termConst ex F) x =
      turn (((∑ j, (F.tab j).angle (fun _ => false)) : ℚ) : ℝ) *
        ∏ a ∈ ex, turn (((F.rot a).u / 2 : ℚ) : ℝ) := by
    rw [rotFactor_eq_turn, ← turn_finset_sum, ← turn_add]
    have e1 : ((Rotation.angle ⟨∅, 2 * termConst ex F⟩ x : ℚ) : ℝ) =
        ((termConst ex F : ℚ) : ℝ) := by
      simp [Rotation.angle, chi]
    rw [e1, termConst, turn_fract_rat]
    congr 1
    push_cast
    rfl
  rw [hc, mul_assoc]
  congr 2
  have e := order_prod mo (fun a => a ∉ ex) (fun a => turn ((F.rot a).angle x : ℝ))
  simp only [Function.comp_def]
  rw [show (fun a => rotFactor (F.rot a).mask (redTurn (F.rot a).u) x) =
      fun a => turn ((F.rot a).angle x : ℝ) from funext fun a => by
        rw [rotFactor_eq_turn]
        exact turn_redTurn _ _]
  exact e.symm

omit [Fintype I] in
lemma termRots_read (io : Order I) (mo : Order M) {ex : Finset M} {R s g : ℕ} {F : Test I J M}
    (h : Shape ex R s g F) (p : I → ℚ) (ξ : ℚ) (k : Fin io.items.length) :
    (orderRequest io p (termRots mo ex F) ξ).read k ≤ R := by
  rw [orderRequest_read]
  simp only [termRots, List.countP_cons, notMem_empty, decide_false, Bool.false_eq_true,
    ↓reduceIte, add_zero, List.countP_map, List.countP_filter]
  refine le_of_eq_of_le ?_ (h.read (orderEquiv io k))
  rw [← order_countP mo (fun a => a ∉ ex ∧ orderEquiv io k ∈ (F.rot a).mask)]
  congr 1
  funext a
  simp [Function.comp, Bool.and_comm]

/-- Round down to a multiple of `2^{-k}`. -/
def dround (k : ℕ) (q : ℚ) : ℚ := (⌊q * 2 ^ k⌋ : ℚ) / 2 ^ k

lemma dround_error (k : ℕ) (q : ℚ) : |(dround k q : ℝ) - q| ≤ (1 / 2 : ℝ) ^ k := by
  have hk : (0 : ℚ) < 2 ^ k := by positivity
  have h1 := Int.floor_le (q * 2 ^ k)
  have h2 := Int.lt_floor_add_one (q * 2 ^ k)
  have e : dround k q - q = ((⌊q * 2 ^ k⌋ : ℚ) - q * 2 ^ k) / 2 ^ k := by
    unfold dround; field_simp
  have hq : |dround k q - q| ≤ (1 / 2 : ℚ) ^ k := by
    rw [e, abs_div, abs_of_pos hk, div_le_iff₀ hk, div_pow, one_pow, div_mul_cancel₀ _ hk.ne']
    rw [abs_le]; constructor <;> linarith
  have := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at this
  exact this

lemma dround_prec {δ : ℚ} (hδ : 0 < δ) (q : ℚ) :
    |(dround (phasePrecision δ) q : ℝ) - q| ≤ δ :=
  (dround_error _ q).trans (phasePrecision_le hδ)

variable {R : ℕ}

/-- Terminal estimate: the mean hypothesis at `γ/2`, rounded down to a dyadic within `γ/2`. -/
def termEst (O : MeanOracle R) (io : Order I) (mo : Order M) (ex : Finset M) (p : I → ℚ)
    (γ : ℚ) (F : Test I J M) : ℚ :=
  dround (phasePrecision (γ / 2)) (O.run _ (orderRequest io p (termRots mo ex F) (γ / 2))).val.1

lemma re_le_norm_sub (z : ℚ × ℚ) (w : ℂ) {e : ℝ} (h : ‖phaseValue z - w‖ ≤ e) :
    |(z.1 : ℝ) - w.re| ≤ e := by
  have : (z.1 : ℝ) - w.re = (phaseValue z - w).re := by simp [phaseValue]
  rw [this]
  exact (Complex.abs_re_le_norm _).trans h

theorem termEst_good (O : MeanOracle R) (io : Order I) (mo : Order M) (ex : Finset M)
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {γ : ℚ} (hg : 0 < γ) (hg1 : γ ≤ 1)
    {F : Test I J M} (h : Shape ex R 0 0 F) :
    Good (tester p J M) (fun i a => (supWeight p i a : ℝ)) γ (termEst O io mo ex p γ F) F := by
  let r := orderRequest io p (termRots mo ex F) (γ / 2)
  have hxi : r.xi = γ / 2 := rfl
  have valid : r.Valid R :=
    ⟨fun k => hp _, fun k => termRots_read io mo h p _ k, by rw [hxi]; positivity,
      by rw [hxi]; linarith⟩
  have hacc := O.accurate _ r valid
  have hmean : mix (law (fun i a => (supWeight p i a : ℝ))) ((tester p J M).val F) = r.mean := by
    simp only [tester]
    rw [law_emb hp, orderRequest_mean]
    exact sum_congr rfl fun x _ => by rw [termRots_value mo h x]
  unfold Good
  rw [hmean]
  have e1 := dround_prec (_root_.half_pos hg) (O.run _ r).val.1
  have e2 := re_le_norm_sub _ _ hacc
  simp only [termEst]
  change |(dround (phasePrecision (γ / 2)) (O.run _ r).val.1 : ℝ) - r.mean.re| ≤ γ
  have : (r.xi : ℝ) = γ / 2 := by simp [r, orderRequest]
  rw [this] at e2
  calc _ ≤ |(dround (phasePrecision (γ / 2)) (O.run _ r).val.1 : ℝ) - (O.run _ r).val.1| +
        |((O.run _ r).val.1 : ℝ) - r.mean.re| := abs_sub_le _ _ _
    _ ≤ ((γ / 2 : ℚ) : ℝ) + γ / 2 := add_le_add e1 e2
    _ = γ := by push_cast; ring

/-! ### Empirical estimate -/

/-- Empirical mean of the rational phases on a list, rounded down to a dyadic. -/
def empEst {p : I → ℚ} (γ : ℚ) {m : ℕ} (D : Fin m → Word (Sup p)) (F : Test I J M) : ℚ :=
  dround (phasePrecision (γ / 4))
    (((List.finRange m).map fun j => (rationalTurn (phasePrecision (γ / 4)) (F.angle (emb (D j)))).1).sum / m)

omit [DecidableEq M] in
theorem empEst_good {p : I → ℚ} {γ : ℚ} (hg : 0 < γ) {m : ℕ}
    (hm : 0 < m) (D : Fin m → Word (Sup p)) (F : Test I J M)
    (hD : ‖mix (uniform m) (fun j => (tester p J M).val F (D j)) -
      mix (law (fun i a => (supWeight p i a : ℝ))) ((tester p J M).val F)‖ ≤ (γ : ℝ) / 2) :
    Good (tester p J M) (fun i a => (supWeight p i a : ℝ)) γ (empEst γ D F) F := by
  let k := phasePrecision (γ / 4)
  let z := fun j : Fin m => rationalTurn k (F.angle (emb (D j)))
  let S : ℚ := ((List.finRange m).map fun j => (z j).1).sum
  let E := mix (law (fun i a => (supWeight p i a : ℝ))) ((tester p J M).val F)
  let V := mix (uniform m) (fun j => (tester p J M).val F (D j))
  have hq : (0 : ℚ) < γ / 4 := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have e0 : ((S / m : ℚ) : ℝ) = (∑ j, ((z j).1 : ℝ)) / m := by
    simp only [S, Rat.cast_div, Rat.cast_natCast, Rat.cast_list_sum, List.map_map]
    rw [← Fin.sum_univ_def]; rfl
  have eV : V.re = (∑ j, (turn (F.angle (emb (D j)))).re) / m := by
    simp only [V, mix, uniform, tester, Test.value, Complex.re_sum, Complex.real_smul,
      Complex.re_ofReal_mul, sum_div]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  have e1 : |((S / m : ℚ) : ℝ) - V.re| ≤ γ / 4 := by
    rw [e0, eV, ← sub_div, abs_div, abs_of_pos hmR, div_le_iff₀ hmR, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _ : Fin m, ((γ / 4 : ℚ) : ℝ) := sum_le_sum fun j _ => by
          have := (rationalTurn_precision hq (F.angle (emb (D j)))).2
          rw [norm_sub_rev] at this
          have h := re_le_norm_sub (z j) _ this
          exact h
      _ = _ := by simp [mul_comm]
  have e2 : |V.re - E.re| ≤ γ / 2 := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hD
  have e3 := dround_prec hq (S / m)
  unfold Good
  change |(dround k (S / m) : ℝ) - E.re| ≤ γ
  calc _ ≤ |(dround k (S / m) : ℝ) - ((S / m : ℚ) : ℝ)| + |((S / m : ℚ) : ℝ) - V.re| +
        |V.re - E.re| := by
        have := abs_sub_le (dround k (S / m) : ℝ) ((S / m : ℚ) : ℝ) E.re
        have := abs_sub_le ((S / m : ℚ) : ℝ) V.re E.re
        linarith
    _ ≤ ((γ / 4 : ℚ) : ℝ) + γ / 4 + γ / 2 := add_le_add (add_le_add e3 e1) e2
    _ = γ := by push_cast; ring

/-! ### The recursion -/

lemma budget_le_one {n h : ℕ} {ρ : ℚ} (hh : 0 < h) (hp : 0 < ρ) (hr : ρ ≤ 1) :
    ProductPanel.budget n h ρ ≤ 1 := by
  unfold ProductPanel.budget
  have hm : (1 : ℚ) ≤ max 1 (n : ℚ) := le_max_left _ _
  have h1 : ρ / max 1 (n : ℚ) ≤ 1 := (div_le_one (by linarith)).mpr (hr.trans hm)
  have h2 : (ρ / max 1 (n : ℚ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
  have h3 : (1 : ℚ) ≤ 16 * h := by
    have : (1 : ℚ) ≤ h := by exact_mod_cast hh
    linarith
  exact (div_le_one (by linarith)).mpr (h2.trans h3)

/-- The selection with recursion fuel `n`: child means are estimated by the mean hypothesis when
`n = 0`, and otherwise by the empirical mean on a recursive list built with fuel `n - 1`. -/
def mSel (O : MeanOracle R) (io : Order I) (mo : Order M) (ex : Finset M) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (n : ℕ) → (ρ : ℚ) → 0 < ρ → {U : Type} → (us : Roster U) → (U → Test I J M) →
    Fin (count io.items.length us.items.length ρ) → Word (Sup p)
  | 0, ρ, hρ, _, us, tests =>
    gselect (tester p J M) (supWeight p) (letters hp) io ρ hρ us tests
      (termEst O io mo ex p (ProductPanel.budget io.items.length us.items.length ρ))
  | n+1, ρ, hρ, _, us, tests =>
    let γ := ProductPanel.budget io.items.length us.items.length ρ
    have hγ : 0 < γ / 2 := _root_.half_pos (budget_pos (roster_pos us) hρ)
    gselect (tester p J M) (supWeight p) (letters hp) io ρ hρ us tests
      (fun F => empEst γ (mSel O io mo ex hp n (γ / 2) hγ single (fun _ => F)) F)

omit [Fintype I] in
lemma mSel_zero (O : MeanOracle R) (io : Order I) (mo : Order M) (ex : Finset M) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ρ : ℚ) (hρ : 0 < ρ) {U : Type} (us : Roster U)
    (tests : U → Test I J M) :
    mSel O io mo ex hp 0 ρ hρ us tests =
      gselect (tester p J M) (supWeight p) (letters hp) io ρ hρ us tests
        (termEst O io mo ex p (ProductPanel.budget io.items.length us.items.length ρ)) := by
  rw [mSel]

omit [Fintype I] in
lemma mSel_succ (O : MeanOracle R) (io : Order I) (mo : Order M) (ex : Finset M) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) (ρ : ℚ) (hρ : 0 < ρ) {U : Type} (us : Roster U)
    (tests : U → Test I J M) :
    mSel O io mo ex hp (n+1) ρ hρ us tests =
      gselect (tester p J M) (supWeight p) (letters hp) io ρ hρ us tests
        (fun F => empEst (ProductPanel.budget io.items.length us.items.length ρ)
          (mSel O io mo ex hp n (ProductPanel.budget io.items.length us.items.length ρ / 2)
            (_root_.half_pos (budget_pos (roster_pos us) hρ)) single (fun _ => F)) F) := by
  rw [mSel]

/-- **Recursive selection error.** For tests of shape `n+1` and `0 < ρ ≤ 1` the list `mSel n`
approximates every test mean within `ρ`. -/
theorem mSel_error (O : MeanOracle R) (io : Order I) (mo : Order M) (ex : Finset M)
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) :
    ∀ (ρ : ℚ) (hρ : 0 < ρ), ρ ≤ 1 → ∀ {U : Type} [Fintype U] (us : Roster U) (tests : U → Test I J M),
      (∀ u, Shape ex R (n+1) (n+1) (tests u)) → ∀ u,
      ‖mix (uniform _) (fun j => (tester p J M).val (tests u) (mSel O io mo ex hp n ρ hρ us tests j)) -
        mix (law (fun i a => (supWeight p i a : ℝ))) ((tester p J M).val (tests u))‖ ≤ (ρ : ℝ) := by
  induction n with
  | zero =>
    intro ρ hρ hr U _ us tests ht u
    have : Nonempty U := ⟨us.head⟩
    rw [mSel_zero]
    refine gselect_error (tester_lawful p) (supWeight p) (letters hp) io
      (fun i a => supWeight_nonneg i a) (supWeight_total hp) ρ hρ us tests ?_ u
    intro u S x y
    exact termEst_good O io mo ex hp (budget_pos (roster_pos us) hρ)
      (budget_le_one (roster_pos us) hρ hr) ((ht u).child _)
  | succ n ih =>
    intro ρ hρ hr U _ us tests ht u
    have : Nonempty U := ⟨us.head⟩
    let γ := ProductPanel.budget io.items.length us.items.length ρ
    have hg : 0 < γ := budget_pos (roster_pos us) hρ
    have hg1 : γ ≤ 1 := budget_le_one (roster_pos us) hρ hr
    rw [mSel_succ]
    refine gselect_error (tester_lawful p) (supWeight p) (letters hp) io
      (fun i a => supWeight_nonneg i a) (supWeight_total hp) ρ hρ us tests ?_ u
    intro u S x y
    have hG : Shape ex R (n+1) (n+1) ((tester p J M).chd (tests u) S x y) := (ht u).child _
    have hl := ih (γ / 2) (_root_.half_pos hg) (by linarith) single
      (fun _ => (tester p J M).chd (tests u) S x y) (fun _ => hG) ()
    have : (((γ / 2 : ℚ)) : ℝ) = (γ : ℝ) / 2 := by push_cast; ring
    rw [this] at hl
    exact empEst_good hg (count_pos (roster_pos single) (_root_.half_pos hg))
      (mSel O io mo ex hp n (γ / 2) (_root_.half_pos hg) single
        (fun _ => (tester p J M).chd (tests u) S x y)) _ hl

end
end ThresholdCounting.Mixed
