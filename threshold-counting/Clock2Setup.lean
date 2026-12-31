module

public import ClockTables

@[expose] public section

/-! Instrumented setup of Theorem 1, replacing the former declared tally `setupCharge`:
the rows of every literal table are enumerated from the letter rosters and the coordinate
order; for every table its denominator and cap; for every comparison the common denominator,
the score bound, its binary length (the width) and the table of powers of two used to read
block lengths; finally the scalar parameters (number of boxes, precision, phase precision).
Every value is proved equal to the corresponding pure quantity used by `ProductPanel.tables`. -/
namespace ThresholdCounting
open Counted Finset

namespace ProductPanel
variable {K I : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}

section words
variable [DecidableEq I]

/-- All words that agree with the first letters outside `l`, built coordinate by coordinate. -/
def wordsOn (letters : ∀ i, Roster (A i)) : List I → List (Word A)
  | [] => [fun i => (letters i).head]
  | i :: l => (wordsOn letters l).flatMap fun x =>
      (letters i).items.map fun a => Function.update x i a

lemma wordsOn_out (letters : ∀ i, Roster (A i)) :
    ∀ (l : List I), ∀ x ∈ wordsOn letters l, ∀ j ∉ l, x j = (letters j).head
  | [], x, hx, j, _ => by
    simp only [wordsOn, List.mem_singleton] at hx; subst hx; rfl
  | i :: l, x, hx, j, hj => by
    simp only [wordsOn, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨y, hy, a, _, rfl⟩ := hx
    have hji : j ≠ i := fun e => hj (e ▸ List.mem_cons_self ..)
    rw [Function.update_of_ne hji]
    exact wordsOn_out letters l y hy j (fun h => hj (List.mem_cons_of_mem _ h))

lemma wordsOn_mem (letters : ∀ i, Roster (A i)) (l : List I) (x : Word A)
    (hx : ∀ j ∉ l, x j = (letters j).head) : x ∈ wordsOn letters l := by
  induction l generalizing x with
  | nil =>
    simp only [wordsOn, List.mem_singleton]
    funext j; exact hx j (by simp)
  | cons i l ih =>
    simp only [wordsOn, List.mem_flatMap, List.mem_map]
    refine ⟨Function.update x i (letters i).head, ih _ ?_, x i, (letters i).all _, ?_⟩
    · intro j hj
      by_cases h : j = i
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hx j (by simp [h, hj])
    · rw [Function.update_idem, Function.update_eq_self]

lemma wordsOn_nodup (letters : ∀ i, Roster (A i)) (l : List I) (hl : l.Nodup) :
    (wordsOn letters l).Nodup := by
  induction l with
  | nil => simp [wordsOn]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [wordsOn, List.nodup_flatMap]
    refine ⟨fun x _ => (letters i).unique.map (Function.update_injective x i), ?_⟩
    refine (ih hl.2).pairwise_of_forall_ne fun x hx y hy hxy => ?_
    intro z hzx hzy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hzx
    obtain ⟨b, _, e⟩ := List.mem_map.mp hzy
    apply hxy
    funext j
    by_cases h : j = i
    · subst h
      rw [wordsOn_out letters l x hx j hl.1, wordsOn_out letters l y hy j hl.1]
    · have := congrFun e j
      rw [Function.update_of_ne h, Function.update_of_ne h] at this
      exact this.symm

lemma wordsOn_length (letters : ∀ i, Roster (A i)) (l : List I) :
    (wordsOn letters l).length = (l.map fun i => (letters i).items.length).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [wordsOn, List.length_flatMap, List.length_map, List.map_cons, List.prod_cons]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, ih, mul_comm]

/-- The rows of a scope, in the order induced by the coordinate order and the letter rosters. -/
def rowList (letters : ∀ i, Roster (A i)) (io : Order I) (s : Finset I) : List (∀ k : s, A k) :=
  (wordsOn letters (io.items.filter fun i => decide (i ∈ s))).map fun x k => x k

def rowOrder (letters : ∀ i, Roster (A i)) (io : Order I) (s : Finset I) :
    Order (∀ k : s, A k) where
  items := rowList letters io s
  unique := by
    refine List.Nodup.map_on (fun x hx y hy e => ?_)
      (wordsOn_nodup letters _ (io.unique.filter _))
    funext j
    by_cases h : j ∈ s
    · exact congrFun e ⟨j, h⟩
    · have hj : j ∉ io.items.filter fun i => decide (i ∈ s) := by simp [h]
      rw [wordsOn_out letters _ x hx j hj, wordsOn_out letters _ y hy j hj]
  all := by
    intro r
    refine List.mem_map.mpr ⟨fun i => if h : i ∈ s then r ⟨i, h⟩ else (letters i).head,
      wordsOn_mem letters _ _ fun j hj => ?_, ?_⟩
    · have : j ∉ s := fun h => hj (by simp [h, io.all j])
      simp [this]
    · funext k; simp

/-- Each extension pays for the word, coordinate, prefix and letter visits,
    temporary cell and append read/write. Rosters are nonempty. -/
def cwordsOn (n : ℕ) (letters : ∀ i, Roster (A i)) : List I → Counted (List (Word A))
  | [] => do
    tick (n+1)
    pure [fun i => (letters i).head]
  | i :: l => do
    let r ← cwordsOn n letters l
    tick (r.length * (letters i).items.length * (n+6))
    pure (r.flatMap fun x => (letters i).items.map fun a => Function.update x i a)

lemma cwordsOn_val (n : ℕ) (letters : ∀ i, Roster (A i)) (l : List I) :
    (cwordsOn n letters l).val = wordsOn letters l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [cwordsOn, wordsOn, ih]

lemma cwordsOn_cost (n : ℕ) (letters : ∀ i, Roster (A i)) (l : List I) :
    (cwordsOn n letters l).cost ≤ (l.length + 1) * ((wordsOn letters l).length * (n+6)) := by
  induction l with
  | nil => simp [cwordsOn, wordsOn]
  | cons i l ih =>
    have hp : 1 ≤ (letters i).items.length := Nat.succ_le_of_lt (roster_pos _)
    have e : (wordsOn letters (i :: l)).length =
        (wordsOn letters l).length * (letters i).items.length := by
      rw [wordsOn_length, wordsOn_length]; simp [mul_comm]
    have h1 : (wordsOn letters l).length ≤ (wordsOn letters (i :: l)).length := by
      rw [e]; exact Nat.le_mul_of_pos_right _ hp
    simp only [cwordsOn, bind_cost, tick_cost, pure_cost, cwordsOn_val, List.length_cons]
    rw [← e]
    have h2 : (l.length + 1) * ((wordsOn letters l).length * (n+6)) ≤
        (l.length + 1) * ((wordsOn letters (i :: l)).length * (n+6)) := by gcongr
    rw [Nat.add_mul (l.length + 1) 1, one_mul, Nat.add_zero]
    exact Nat.add_le_add_right (ih.trans h2) _

/-- Instrumented row enumeration: the coordinate filter (one membership test per coordinate),
the words, and the restriction of every word to the scope. -/
def crowList (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (s : Finset I) :
    Counted (List (∀ k : s, A k)) := do
  tick (io.items.length * (s.card + 2))
  let W ← cwordsOn n letters (io.items.filter fun i => decide (i ∈ s))
  tick (W.length * (s.card + 2))
  pure (W.map fun x k => x k)

lemma crowList_val (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (s : Finset I) :
    (crowList n letters io s).val = (rowOrder letters io s).items := by
  simp [crowList, cwordsOn_val, rowOrder, rowList]

lemma crowList_cost (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (s : Finset I) :
    (crowList n letters io s).cost ≤ io.items.length * (s.card + 2) +
      (io.items.length + 1) * ((rowOrder letters io s).items.length * (n+6)) +
      (rowOrder letters io s).items.length * (s.card + 2) := by
  have h := cwordsOn_cost n letters (io.items.filter fun i => decide (i ∈ s))
  have hl : (io.items.filter fun i => decide (i ∈ s)).length ≤ io.items.length :=
    List.length_filter_le _ _
  have e : (wordsOn letters (io.items.filter fun i => decide (i ∈ s))).length =
      (rowOrder letters io s).items.length := by simp [rowOrder, rowList]
  simp only [crowList, bind_cost, tick_cost, pure_cost, cwordsOn_val]
  rw [e] at h ⊢
  have h2 : ((io.items.filter fun i => decide (i ∈ s)).length + 1) *
      ((rowOrder letters io s).items.length * (n+6)) ≤
      (io.items.length + 1) * ((rowOrder letters io s).items.length * (n+6)) := by gcongr
  omega

end words

section tables
variable [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- Instrumented table preparation: the denominator (product of the entry denominators, every
entry read at its address) and the cap (maximum of the absolute scaled numerators). -/
def ctableSetup (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (t : RationalTable A d) :
    Counted (ℕ × ℕ) := do
  let R ← crowList n letters io t.scope
  tick (2 * R.length)
  let D ← cprodM (fun r => do
    tick (wordAddr letters io t.scope + scalarBits (t.entry r))
    pure (t.entry r).den) R
  let C ← cmaxM (fun r => do
    tick (wordAddr letters io t.scope + scalarBits (t.entry r))
    let q ← ndivc D (t.entry r).den
    let z ← imulc (t.entry r).num q
    pure z.natAbs) R
  pure (D, C)

lemma ctableSetup_val (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (t : RationalTable A d) :
    (ctableSetup n letters io t).val = (t.den, t.fraction.cap) := by
  have hD : ((rowOrder letters io t.scope).items.map fun r => (t.entry r).den).prod = t.den :=
    (rowOrder letters io t.scope).prod_eq _
  simp only [ctableSetup, bind_val, pure_val, crowList_val, cprodM_val, cmaxM_val, ndivc_val,
    imulc_val, tick, hD]
  refine Prod.ext rfl ?_
  change _ = univ.sup fun r => (t.scaled r).natAbs
  rw [foldr_max_eq_sup (fun r => ((t.entry r).num * ((t.den / (t.entry r).den : ℕ) : ℤ)).natAbs),
    (rowOrder letters io t.scope).toFinset_eq]
  rfl

end tables

section comps
variable [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]

/-- Instrumented preparation of comparison `i`: the tables, the common denominator, the score
bound, the width (binary logarithm by halving) and the powers of two up to `2^(width+1)`. -/
def ccompSetup (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) : Counted (ℕ × ℕ) := do
  let ps ← cmapM (fun j => ctableSetup n letters io (f i j)) (js i).items
  tick (3 * (js i).items.length)
  let P ← cprodM (fun p => pure p.1) ps
  let cd ← nmulc (a i).den P
  let q0 ← ndivc cd (a i).den
  let t0 ← nmulc (a i).num.natAbs q0
  let S ← csumN (fun p => do
    let q ← ndivc cd p.1
    nmulc p.2 q) ps
  let sb ← naddc t0 S
  let w ← clog2 sb sb
  let _ ← cpowList (w + 2)
  pure (cd, w)

omit [(i : I) → DecidableEq (A i)] [Fintype K] [DecidableEq K] in
lemma commonDen_frac (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    commonDen (frac f a) i = (a i).den * ∏ j, (f i j).den := by
  rw [commonDen, Fintype.prod_option]; rfl

omit [(i : I) → DecidableEq (A i)] [Fintype K] [DecidableEq K] in
lemma scoreBound_frac (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    scoreBound (frac f a) i = (a i).num.natAbs * (commonDen (frac f a) i / (a i).den) +
      ∑ j, (f i j).fraction.cap * (commonDen (frac f a) i / (f i j).den) := by
  rw [scoreBound, Fintype.sum_option]; rfl

omit [Fintype K] [DecidableEq K] in
lemma ccompSetup_val (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    (ccompSetup n letters io js f a i).val = (commonDen (frac f a) i, widths f a i) := by
  set ps := (js i).items.map fun j => ((f i j).den, (f i j).fraction.cap) with hps
  have h1 : (cmapM (fun j => ctableSetup n letters io (f i j)) (js i).items).val = ps := by
    simp [ctableSetup_val, ps]
  have hP : (ps.map fun x => x.1).prod = ∏ j, (f i j).den := by
    simp only [ps, List.map_map, Function.comp_def]; exact (js i).prod_eq _
  have hS (C : ℕ) : (ps.map fun x => x.2 * (C / x.1)).sum =
      ∑ j, (f i j).fraction.cap * (C / (f i j).den) := by
    simp only [ps, List.map_map, Function.comp_def]; exact (js i).sum_eq' _
  simp only [ccompSetup, bind_val, h1, cprodM_val, pure_val, nmulc_val, ndivc_val, csumN_val,
    naddc_val, hP, hS, ← commonDen_frac]
  refine Prod.ext rfl ?_
  simp only
  rw [clog2_val _ _ le_rfl, ← scoreBound_frac]
  rfl

/-- The whole setup: every comparison in the given order. -/
def csetup (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :
    Counted (List (ℕ × ℕ)) := do
  tick ko.items.length
  cmapM (ccompSetup n letters io js f a) ko.items

omit [Fintype K] [DecidableEq K] in
lemma csetup_val (n : ℕ) (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) :
    (csetup n letters io ko js f a).val =
      ko.items.map fun i => (commonDen (frac f a) i, widths f a i) := by
  simp [csetup, ccompSetup_val]

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma termOrder_length' (ko : Order K) (js : ∀ i, Order (J i)) :
    (termOrder ko js).items.length = (ko.items.map fun i => (js i).items.length + 1).sum := by
  simp only [termOrder, List.length_sigma]
  simp

/-- Instrumented scalar parameters from the computed widths `ws`: the number of boxes, the
precision `ε / (4 · #boxes)`, the number of summands, the local accuracy and the phase
precision `log₂ ⌈1/δ⌉ + 1`. -/
def cparams (ko : Order K) (js : ∀ i, Order (J i)) (ε : ℚ) (ws : List ℕ) : Counted (ℚ × ℕ) := do
  let terms := (termOrder ko js).items
  tick (3 * ws.length + 7 * terms.length)
  let cb ← cprodM (fun w => do
    let x ← naddc w 2
    let y ← nmulc 2 x
    nsubc y 1) ws
  let c4 ← cmul 4 cb
  let ρ ← cdiv ε c4
  let len ← csumN (fun _ => pure 1) terms
  let e8 ← cmul 8 cb
  let l1 ← cadd len 1
  let dn ← cmul e8 l1
  let δ ← cdiv ε dn
  let iδ ← cdiv 1 δ
  let c ← cceil iδ
  let lg ← clog2 c c
  let phaseBits ← naddc lg 1
  pure (ρ, phaseBits)

lemma cardBox_eq (ko : Order K) (b : K → ℕ) :
    ((ko.items.map b).map fun w => 2 * (w + 2) - 1).prod = Fintype.card (Box b) := by
  rw [box_card, List.map_map]
  exact ko.prod_eq (fun i => 2 * (b i + 2) - 1)

omit [(i : K) → Fintype (J i)] in
lemma cparams_val (ko : Order K) (js : ∀ i, Order (J i)) (ε : ℚ) (b : K → ℕ) :
    (cparams ko js ε (ko.items.map b)).val = (precision b ε,
      phasePrecision (localAccuracy ε (Fintype.card (Box b)) (termOrder ko js).items.length)) := by
  have hc := cardBox_eq ko b
  have hl : ((termOrder ko js).items.map fun _ => (pure 1 : Counted ℕ).val).sum =
      (termOrder ko js).items.length := by simp
  simp only [cparams, bind_val, pure_val, cprodM_val, csumN_val, naddc_val, nmulc_val, nsubc_val,
    cmul_val, cdiv_val, cadd_val, List.map_map, Function.comp_def] at hc hl ⊢
  rw [hc, hl, cceil_val, clog2_val _ _ le_rfl]
  refine Prod.ext rfl ?_
  simp only [phasePrecision, localAccuracy]

end comps

/-! ### Cost bounds of the setup -/

section costs
variable [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype I]

omit [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma table_den_le (t : RationalTable A d) {V : ℕ} (hV : 2 * t.bits ≤ V) : t.den ≤ 2 ^ V := by
  have h := t.bits_bound
  have : t.fraction.den ≤ t.fraction.den * (t.fraction.cap + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact this.trans (h.trans (pow_le_pow_of hV))

omit [(i : I) → DecidableEq (A i)] [Fintype I] in
lemma table_cap_le (t : RationalTable A d) {V : ℕ} (hV : 2 * t.bits ≤ V) :
    t.fraction.cap ≤ 2 ^ V := by
  have h := t.bits_bound
  have : t.fraction.cap ≤ t.fraction.den * (t.fraction.cap + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ t.den_pos)
  exact this.trans (h.trans (pow_le_pow_of hV))

omit [Fintype I] in
lemma rowOrder_length (letters : ∀ i, Roster (A i)) (io : Order I) (t : RationalTable A d) :
    (rowOrder letters io t.scope).items.length ≤ t.bits :=
  ((rowOrder letters io t.scope).length).le.trans (rows_le_bits t)

/-- Bound for preparing one table. -/
abbrev tabB (n alpha V : ℕ) : ℕ :=
  n * (n+2) + (n+1) * (V * (n+6)) + V * (n+2) + 2 * V +
    V * ((n * n + (n * alpha + 1) + V) + opB V) +
    V * ((n * n + (n * alpha + 1) + V + 2 * opB V) + opB V)

lemma ctableSetup_cost (letters : ∀ i, Roster (A i)) (io : Order I) (t : RationalTable A d)
    {alpha V : ℕ} (ha : ∀ i, (letters i).items.length ≤ alpha) (hV : 2 * t.bits ≤ V) :
    (ctableSetup io.items.length letters io t).cost ≤ tabB io.items.length alpha V := by
  set n := io.items.length with hn
  set R := (rowOrder letters io t.scope).items with hR
  have hRl : R.length ≤ V := (rowOrder_length letters io t).trans (by omega)
  have hs : t.scope.card ≤ n := by rw [hn, io.length]; exact card_le_univ _
  have hrd : ∀ r : (∀ k : t.scope, A k), wordAddr letters io t.scope + scalarBits (t.entry r) ≤
      n * n + (n * alpha + 1) + V := fun r => by
    have h1 : wordAddr letters io t.scope ≤ n * n + (n * alpha + 1) := by
      rw [hn, io.length]; exact wordAddr_le ha io t.scope
    have h2 := entry_bits_le t r
    omega
  have hden : t.den ≤ 2 ^ V := table_den_le t hV
  have hed : ∀ r : (∀ k : t.scope, A k), (t.entry r).den ≤ 2 ^ V := fun r =>
    (rat_den_le _).trans (pow_le_pow_of ((entry_bits_le t r).trans (by omega)))
  have hen : ∀ r : (∀ k : t.scope, A k), (t.entry r).num.natAbs ≤ 2 ^ V := fun r =>
    (rat_num_le _).trans (pow_le_pow_of ((entry_bits_le t r).trans (by omega)))
  have c1 := crowList_cost n letters io t.scope
  rw [← hR, ← hn] at c1
  have hP : (R.map fun r => (t.entry r).den).prod = t.den := (rowOrder letters io t.scope).prod_eq _
  let g : (∀ k : t.scope, A k) → Counted ℕ := fun r => do
    tick (wordAddr letters io t.scope + scalarBits (t.entry r))
    pure (t.entry r).den
  have c2 : (cprodM g R).cost ≤ R.length * ((n * n + (n * alpha + 1) + V) + opB V) := by
    refine cprodM_cost g R (fun r _ => ?_) (fun r _ => ?_) (fun r _ => ?_) ?_
    · simp only [g, bind_cost, tick_cost, pure_cost]; exact hrd r
    · exact Rat.den_pos _
    · exact hed r
    · simp only [g, bind_val, pure_val, hP]; exact hden
  have hgv : (cprodM g R).val = t.den := by simp only [cprodM_val, g, bind_val, pure_val, hP]
  let h : ℕ → (∀ k : t.scope, A k) → Counted ℕ := fun D r => do
    tick (wordAddr letters io t.scope + scalarBits (t.entry r))
    let q ← ndivc D (t.entry r).den
    let z ← imulc (t.entry r).num q
    pure z.natAbs
  have c3 : (cmaxM (h t.den) R).cost ≤
      R.length * ((n * n + (n * alpha + 1) + V + 2 * opB V) + opB V) := by
    refine cmaxM_cost _ R (fun r _ => ?_) (fun r _ => ?_)
    · have hq : t.den / (t.entry r).den ≤ 2 ^ V := (Nat.div_le_self _ _).trans hden
      have e1 := opCost_nat hden (hed r)
      have e2 : opCost ((t.entry r).num : ℚ) (((t.den / (t.entry r).den : ℕ) : ℤ) : ℚ) ≤ opB V :=
        opCost_fits (fitsInt (hen r)) (fitsInt (by rw [Int.natAbs_natCast]; exact hq))
      simp only [h, bind_cost, tick_cost, pure_cost, ndivc_cost, imulc_cost, ndivc_val]
      have := hrd r
      omega
    · simp only [h, bind_val, pure_val, ndivc_val, imulc_val]
      exact (le_sup (f := fun r => (t.scaled r).natAbs) (mem_univ r)).trans (table_cap_le t hV)
  simp only [ctableSetup, bind_cost, tick_cost, pure_cost, crowList_val]
  rw [← hR]
  change (crowList n letters io t.scope).cost + (2 * R.length + ((cprodM g R).cost +
    ((cmaxM (h (cprodM g R).val) R).cost + 0))) ≤ _
  rw [hgv]
  have c4 : R.length * ((n * n + (n * alpha + 1) + V) + opB V) ≤ V * ((n * n + (n * alpha + 1) + V) + opB V) :=
    Nat.mul_le_mul_right _ hRl
  have c5 : R.length * ((n * n + (n * alpha + 1) + V + 2 * opB V) + opB V) ≤
      V * ((n * n + (n * alpha + 1) + V + 2 * opB V) + opB V) := Nat.mul_le_mul_right _ hRl
  have c6 : n * (t.scope.card + 2) ≤ n * (n+2) := by gcongr
  have c7 : (n + 1) * (R.length * (n + 6)) ≤ (n+1) * (V * (n+6)) := by gcongr
  have c8 : R.length * (t.scope.card + 2) ≤ V * (n+2) := Nat.mul_le_mul hRl (by omega)
  unfold tabB
  omega

private lemma sum_le_prod_succ' {T : Type} (s : Finset T) (f : T → ℕ) :
    ∑ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 1) := by
  classical
  suffices (∑ i ∈ s, f i) + 1 ≤ ∏ i ∈ s, (f i + 1) by omega
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (Nat.mul_le_mul_left (f i + 1) ih)
    rw [add_mul, one_mul, mul_add, mul_one]
    omega

variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]

omit [(i : I) → DecidableEq (A i)] [Fintype I] [DecidableEq K] in
lemma scoreBound_le (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) :
    scoreBound (frac f a) i ≤ 2 ^ tableBits f a := by
  let cost : Option (J i) → ℕ := fun j => j.elim (scalarBits (a i)) (fun r => 2 * (f i r).bits)
  have h : ∀ j, (frac f a i j).den * ((frac f a i j).cap + 1) ≤ 2 ^ cost j := by
    rintro (_ | j)
    · exact scalarBits_bound _
    · exact (f i j).bits_bound
  have hc : ∑ o, cost o = tableV f a i := by rw [Fintype.sum_option]; rfl
  calc scoreBound (frac f a) i
      ≤ ∑ j, (frac f a i j).cap * commonDen (frac f a) i :=
        sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ = (∑ j, (frac f a i j).cap) * commonDen (frac f a) i := (sum_mul ..).symm
    _ ≤ (∏ j, ((frac f a i j).cap + 1)) * commonDen (frac f a) i :=
        Nat.mul_le_mul_right _ (sum_le_prod_succ' _ _)
    _ = ∏ j, (frac f a i j).den * ((frac f a i j).cap + 1) := by
        rw [mul_comm, commonDen, prod_mul_distrib]
    _ ≤ ∏ j, 2 ^ cost j := prod_le_prod fun j _ => h j
    _ = 2 ^ tableV f a i := by rw [prod_pow_eq_pow_sum, hc]
    _ ≤ _ := pow_le_pow_of (tableV_le f a i)

/-- Bound for preparing one comparison. -/
abbrev compB (lj n alpha V : ℕ) : ℕ :=
  lj * (tabB n alpha V + 4) + lj * opB V + 3 * opB V + lj * (2 * opB V + opB V) + opB V +
    (V + 1) * (3 * opB V) + (V + 2) * (opB (V + 3) + 1)

omit [DecidableEq K] in
lemma ccompSetup_cost (letters : ∀ i, Roster (A i)) (io : Order I) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (i : K) {alpha lj : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (hl : (js i).items.length ≤ lj) :
    (ccompSetup io.items.length letters io js f a i).cost ≤
      compB lj io.items.length alpha (tableBits f a) := by
  set V := tableBits f a
  set n := io.items.length
  have hbV : ∀ j, 2 * (f i j).bits ≤ V := fun j => (bits_le_tableV f a i j).trans (tableV_le f a i)
  have hcd : commonDen (frac f a) i ≤ 2 ^ V := commonDen_le f a i
  have hsb : scoreBound (frac f a) i ≤ 2 ^ V := scoreBound_le f a i
  have hsbV : scalarBits (a i) ≤ V := (Nat.le_add_right _ _).trans (tableV_le f a i)
  set ps := (js i).items.map fun j => ((f i j).den, (f i j).fraction.cap) with hps
  have h1 : (cmapM (fun j => ctableSetup n letters io (f i j)) (js i).items).val = ps := by
    simp [ctableSetup_val, ps]
  have hP : (ps.map fun x => x.1).prod = ∏ j, (f i j).den := by
    simp only [ps, List.map_map, Function.comp_def]; exact (js i).prod_eq _
  have hS (C : ℕ) : (ps.map fun x => x.2 * (C / x.1)).sum =
      ∑ j, (f i j).fraction.cap * (C / (f i j).den) := by
    simp only [ps, List.map_map, Function.comp_def]; exact (js i).sum_eq' _
  have hcd' : (a i).den * ∏ j, (f i j).den = commonDen (frac f a) i := (commonDen_frac f a i).symm
  have hprod_le : ∏ j, (f i j).den ≤ 2 ^ V :=
    (Nat.le_mul_of_pos_left _ (a i).den_pos).trans (hcd'.le.trans hcd)
  have hS_le : ∑ j, (f i j).fraction.cap * (commonDen (frac f a) i / (f i j).den) ≤ 2 ^ V := by
    have := scoreBound_frac f a i; omega
  have ht0_le : (a i).num.natAbs * (commonDen (frac f a) i / (a i).den) ≤ 2 ^ V := by
    have := scoreBound_frac f a i; omega
  -- the individual charges
  have c1 : (cmapM (fun j => ctableSetup n letters io (f i j)) (js i).items).cost ≤
      lj * (tabB n alpha V + 1) :=
    (cmapM_cost _ _ (fun j _ => ctableSetup_cost letters io (f i j) ha (hbV j))).trans
      (Nat.mul_le_mul_right _ hl)
  have c2 : (cprodM (fun p => (pure p.1 : Counted ℕ)) ps).cost ≤ lj * (0 + opB V) := by
    refine (cprodM_cost (fun p => (pure p.1 : Counted ℕ)) ps (c := 0) (G := V) (fun _ _ => le_rfl)
      (fun p hp => ?_) (fun p hp => ?_) ?_).trans ?_
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; exact (f i j).den_pos
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      exact (Nat.le_of_dvd (prod_pos fun _ _ => (f i _).den_pos)
        (dvd_prod_of_mem (fun j => (f i j).den) (mem_univ j))).trans hprod_le
    · simp only [pure_val]; rw [hP]; exact hprod_le
    · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl
  have c3 : ∀ cd, cd = commonDen (frac f a) i →
      (csumN (fun p => do
        let q ← ndivc cd p.1
        nmulc p.2 q) ps).cost ≤ lj * (2 * opB V + opB V) := by
    rintro cd rfl
    refine (csumN_cost _ ps (c := 2 * opB V) (G := V) (fun p hp => ?_) ?_).trans ?_
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have e1 := opCost_nat hcd (table_den_le (f i j) (hbV j))
      have e2 := opCost_nat (table_cap_le (f i j) (hbV j))
        ((Nat.div_le_self _ (f i j).den).trans hcd)
      simp only [bind_cost, ndivc_cost, nmulc_cost, ndivc_val]
      omega
    · simp only [bind_val, ndivc_val, nmulc_val]; rw [hS]; exact hS_le
    · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl
  have hw : widths f a i ≤ V := (width_le_tableV f a i).trans (tableV_le f a i)
  have c4 : ∀ sb, sb = scoreBound (frac f a) i → (clog2 sb sb).cost ≤ (V + 1) * (3 * opB V) := by
    rintro sb rfl
    refine (clog2_cost _ _ hsb).trans (Nat.mul_le_mul_right _ ?_)
    have := Nat.log_mono_right (b := 2) hsb
    rw [Nat.log_pow (by decide)] at this; omega
  have c5 : ∀ w, w = widths f a i → (cpowList (w + 2)).cost ≤ (V + 2) * (opB (V + 3) + 1) := by
    rintro w rfl
    refine (cpowList_cost _).trans ?_
    have : opB (widths f a i + 2 + 1) ≤ opB (V + 3) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (by
        have := Nat.add_le_add_right hw 3; exact this)) 5) 2
    exact Nat.mul_le_mul (Nat.add_le_add_right hw 2) (Nat.add_le_add_right this 1)
  have e5 := opCost_nat (x := (a i).den) (y := ∏ j, (f i j).den) (G := V)
    ((rat_den_le _).trans (pow_le_pow_of hsbV)) hprod_le
  have e6 := opCost_nat (x := commonDen (frac f a) i) (y := (a i).den) (G := V) hcd
    ((rat_den_le _).trans (pow_le_pow_of hsbV))
  have e7 := opCost_nat (x := (a i).num.natAbs) (y := commonDen (frac f a) i / (a i).den) (G := V)
    ((rat_num_le _).trans (pow_le_pow_of hsbV)) ((Nat.div_le_self _ _).trans hcd)
  have e8 := opCost_nat
    (x := (a i).num.natAbs * (commonDen (frac f a) i / (a i).den))
    (y := ∑ j, (f i j).fraction.cap * (commonDen (frac f a) i / (f i j).den)) (G := V) ht0_le hS_le
  have hsbe : (a i).num.natAbs * (commonDen (frac f a) i / (a i).den) +
      ∑ j, (f i j).fraction.cap * (commonDen (frac f a) i / (f i j).den) =
      scoreBound (frac f a) i := (scoreBound_frac f a i).symm
  have hwe : (clog2 (scoreBound (frac f a) i) (scoreBound (frac f a) i)).val = widths f a i :=
    clog2_val _ _ le_rfl
  simp only [ccompSetup, bind_cost, tick_cost, pure_cost, nmulc_cost, ndivc_cost, naddc_cost, h1, bind_val,
    cprodM_val, pure_val, nmulc_val, ndivc_val, csumN_val, naddc_val, hP, hS, hcd', hsbe, hwe]
  have := c3 _ rfl
  have := c4 _ rfl
  have := c5 _ rfl
  simp only [zero_add] at c2
  unfold compB
  rw [Nat.mul_add lj (tabB n alpha V) 4]
  rw [Nat.mul_add lj (tabB n alpha V) 1] at c1
  omega

omit [DecidableEq K] in
/-- Bound for the whole setup. -/
lemma csetup_cost (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) {alpha lj : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ alpha) (hl : ∀ i, (js i).items.length ≤ lj) :
    (csetup io.items.length letters io ko js f a).cost ≤
      ko.items.length * (compB lj io.items.length alpha (tableBits f a) + 2) := by
  simp only [csetup, bind_cost, tick_cost]
  have h := cmapM_cost (ccompSetup io.items.length letters io js f a) ko.items
    (fun i _ => ccompSetup_cost letters io js f a i ha (hl i))
  rw [Nat.mul_add _ _ 2]
  rw [Nat.mul_add _ _ 1] at h
  omega

/-- Bound for the scalar parameters. -/
abbrev paramsB (k len G : ℕ) : ℕ :=
  3 * k + 7 * len + k * (3 * opB G + opB G) + len * (0 + opB G) + 7 * opB (3 * G + 5) +
    (8 * (3 * G + 5) + 13) ^ 2 + (3 * G + 7) * (3 * opB (3 * G + 6)) + opB (3 * G + 6)

omit [(i : K) → Fintype (J i)] in
lemma cparams_cost (ko : Order K) (js : ∀ i, Order (J i)) (ε : ℚ) (b : K → ℕ) {G : ℕ}
    (hb : ∀ i, 2 * (b i + 2) ≤ 2 ^ G) (hcb : Fintype.card (Box b) ≤ 2 ^ G) (hε : Fits ε G)
    (hlen : (termOrder ko js).items.length ≤ G) (h1 : 1 ≤ G) :
    (cparams ko js ε (ko.items.map b)).cost ≤
      paramsB ko.items.length (termOrder ko js).items.length G := by
  have h2 : (2:ℕ) ≤ 2 ^ G := by calc (2:ℕ) = 2 ^ 1 := rfl
    _ ≤ 2 ^ G := pow_le_pow_of h1
  -- the product of the block counts
  have hcbE := cardBox_eq ko b
  let g : ℕ → Counted ℕ := fun w => do
    let x ← naddc w 2
    let y ← nmulc 2 x
    nsubc y 1
  have hg : ∀ w, (g w).val = 2 * (w + 2) - 1 := fun w => rfl
  have c1 : (cprodM g (ko.items.map b)).cost ≤ ko.items.length * (3 * opB G + opB G) := by
    refine (cprodM_cost g _ (c := 3 * opB G) (G := G) (fun w hw => ?_) (fun w hw => ?_)
      (fun w hw => ?_) ?_).trans (by rw [List.length_map])
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      have := hb i
      have e1 := opCost_nat (x := b i) (y := 2) (G := G) (by omega) h2
      have e2 := opCost_nat (x := 2) (y := b i + 2) (G := G) h2 (by omega)
      have e3 := opCost_nat (x := 2 * (b i + 2)) (y := 1) (G := G) this (by omega)
      simp only [g, bind_cost, naddc_cost, nmulc_cost, nsubc_cost, naddc_val, nmulc_val]
      omega
    · rw [hg]; omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      rw [hg]; have := hb i; omega
    · simp only [hg]; rw [hcbE]; exact hcb
  have hcbv : (cprodM g (ko.items.map b)).val = Fintype.card (Box b) := by
    rw [cprodM_val]; simp only [hg]; exact hcbE
  have c2 : (csumN (fun _ => (pure 1 : Counted ℕ)) (termOrder ko js).items).cost ≤
      (termOrder ko js).items.length * (0 + opB G) := by
    refine csumN_cost _ _ (fun _ _ => le_rfl) ?_
    simp only [pure_val, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    exact hlen.trans (le_two_pow_self G)
  have hlv : (csumN (fun _ => (pure 1 : Counted ℕ)) (termOrder ko js).items).val =
      (termOrder ko js).items.length := by simp
  -- sizes of the rational operands
  set cb := Fintype.card (Box b)
  set len := (termOrder ko js).items.length
  have fcb : Fits (cb : ℚ) G := Fits.nat hcb
  have f4 : Fits (4 : ℚ) 4 := fits_lit4
  have f8 : Fits (8 : ℚ) 3 := by simpa using Fits.nat (k := 8) (n := 3) (by decide)
  have fl : Fits (len : ℚ) G := Fits.natLe hlen
  have fc4 := f4.mul fcb
  have fρ := hε.div fc4
  have fe8 := f8.mul fcb
  have fl1 := fl.add Fits.one
  have fdn := fe8.mul fl1
  have fδ := hε.div fdn
  have fiδ := Fits.one.div fδ
  have k1 := opCost_le' f4 fcb (G := (3 * G + 5)) (by omega) (by omega)
  have k2 := opCost_le' hε fc4 (G := (3 * G + 5)) (by omega) (by omega)
  have k3 := opCost_le' f8 fcb (G := (3 * G + 5)) (by omega) (by omega)
  have k4 := opCost_le' fl Fits.one (G := (3 * G + 5)) (by omega) (by omega)
  have k5 := opCost_le' fe8 fl1 (G := (3 * G + 5)) (by omega) (by omega)
  have k6 := opCost_le' hε fdn (G := (3 * G + 5)) (by omega) (by omega)
  have k7 := opCost_le' Fits.one fδ (G := (3 * G + 5)) (by omega) (by omega)
  have k8 := cceil_cost_le (fiδ.mono (show 0 + (G + (3 + G + (G + 0 + 1))) ≤ (3 * G + 5) by omega))
  have hc : ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ ≤ 2 ^ ((3 * G + 5) + 1) := by
    have ha := fiδ.abs_le
    have hle : (1 : ℚ) / (ε / (8 * cb * (len + 1))) ≤ 2 ^ ((3 * G + 5)) := by
      refine (le_abs_self _).trans (ha.trans ?_)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have := Nat.ceil_le_floor_add_one ((1 : ℚ) / (ε / (8 * cb * (len + 1))))
    have h3 : ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ ≤ 2 ^ (3 * G + 5) + 1 := by
      rw [Nat.ceil_le]; push_cast
      linarith
    have : 2 ^ (3 * G + 5) + 1 ≤ 2 ^ ((3 * G + 5) + 1) := by
      rw [pow_succ 2 (3 * G + 5)]; have := Nat.one_le_two_pow (n := (3 * G + 5)); omega
    omega
  have k9 := clog2_cost (⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊)
    (⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊) hc
  have hlog : Nat.log 2 ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ ≤ (3 * G + 5) + 1 := by
    have := Nat.log_mono_right (b := 2) hc
    rwa [Nat.log_pow (by decide)] at this
  simp only [cparams, bind_cost, pure_cost, cmul_cost, cdiv_cost, cadd_cost, cmul_val,
    cdiv_val, cadd_val, cceil_val, tick_cost, List.length_map, naddc_cost]
  change 3 * ko.items.length + 7 * (termOrder ko js).items.length +
    ((cprodM g (ko.items.map b)).cost + _) ≤ _
  rw [hcbv, hlv, clog2_val _ _ le_rfl]
  have k10 : (Nat.log 2 ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ + 1) * (3 * opB ((3 * G + 5) + 1)) ≤
      (3 * G + 7) * (3 * opB (3 * G + 6)) := Nat.mul_le_mul_right _ (by omega)
  have k11 : opB ((3 * G + 5) + 1) = opB (3 * G + 6) := rfl
  rw [k11] at k9 k10
  have k12 : opB (3 * G + 5) = (4 * (3 * G + 5) + 5) ^ 2 := rfl
  have k13 := opCost_nat (hlog.trans (Nat.lt_two_pow_self (n := 3 * G + 6)).le)
    (Nat.one_le_two_pow (n := 3 * G + 6))
  simp only [one_div] at k9 k10 k7 k8 k13 ⊢
  unfold paramsB
  omega

end costs

end ProductPanel
end ThresholdCounting
