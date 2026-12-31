module

public import MixedSelect
public import ClockStep

@[expose] public section

/-!
# Instrumented selection engine of Theorem 6

`cgselect` is the instrumented twin of `gselect` for an abstract tester: the child tests are
built by a counted procedure `cchd` (value `C.chd`), child means are estimated by a counted
estimator `cest`. The Gram kernel is cached (every entry computed once), the draws use the
instrumented `crationalDraws` of Theorem 3. The value is `gselect` with the estimator
`fun t => (cest t).val` (`cgselect_val`); the cost bound `cgselect_cost` is in terms of a bound
`Cc` for building one child, `Ec` for one estimate and `Ks` for the size of an estimate.

`gselect_congr`: the selection depends on the tester and the tests only through the estimates of
the children, so two testers with equal child estimates give the same list.
-/


namespace ThresholdCounting.Mixed
open Counted Finset ProductPanel

variable {I U T : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)] {m : ℕ}

/-- Instrumented Gram kernel: one test-table lookup, child and estimate per row, a sum and a division. -/
def cgkernel (cchd : T → Finset I → Word A → Word A → Counted T) (cest : T → Counted ℚ)
    (us : Roster U) (tests : U → T) (S : Finset I) (x y : Word A) : Counted ℚ := do
  tick (lengthScan us.items.length + us.items.length * us.items.length)
  let s ← csum (fun u => do
    let c ← cchd (tests u) S y x
    cest c) us.items
  cdiv s us.items.length

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] in
lemma cgkernel_val (C : Tester A T) (cchd : T → Finset I → Word A → Word A → Counted T)
    (hc : ∀ t S x y, (cchd t S x y).val = C.chd t S x y) (cest : T → Counted ℚ)
    (us : Roster U) (tests : U → T) (S : Finset I) (x y : Word A) :
    (cgkernel cchd cest us tests S x y).val =
      gkernel C us tests S (fun t => (cest t).val) x y := by
  simp only [cgkernel, bind_val, cdiv_val, csum_val, hc, gkernel, Roster.total]
  rfl

variable [Fintype I]

/-- Instrumented coordinate step (the structure of `ProductPanel.cstep`). -/
def cgstep (cchd : T → Finset I → Word A → Word A → Counted T) (cest : T → Counted ℚ)
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T)
    (S : Finset I) (i : I) (hm : 0 < m) (D : Fin m → Word A) : Counted (Fin m → Word A) := do
  let a := (Roster.indices hm).pairs (letters i)
  tick (2 * lengthScan m + 2 * a.items.length + 1)
  let x := extend D i
  let K ← ccache a fun p => ccache a fun q => do
    tick (2 * (m + Fintype.card I + 1))
    cgkernel cchd cest us tests (insert i S) (x p) (x q)
  let J ← crationalDraws a K (cweight w letters i m) m
  selectedWords hm D i J.2

lemma cgstep_val (C : Tester A T) (cchd : T → Finset I → Word A → Word A → Counted T)
    (hc : ∀ t S x y, (cchd t S x y).val = C.chd t S x y) (cest : T → Counted ℚ)
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T)
    (S : Finset I) (i : I) (hm : 0 < m) (D : Fin m → Word A) :
    (cgstep cchd cest w letters us tests S i hm D).val =
      gstep C w letters us tests (fun t => (cest t).val) S i hm D := by
  simp only [cgstep, gstep, bind_val, selectedWords_val, ccache_val, crationalDraws_val, cweight_val,
    cgkernel_val C cchd hc]

/-- Instrumented selection loop. -/
def cgloop (cchd : T → Finset I → Word A → Word A → Counted T) (cest : T → Counted ℚ)
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T)
    (hm : 0 < m) : List I → Counted (Fin m → Word A)
  | [] => do
    tick (m * (Fintype.card I + 1) + 1)
    pure (fun _ i => (letters i).head)
  | i :: is => do
    let D ← cgloop cchd cest w letters us tests hm is
    tick (is.length + 1)
    cgstep cchd cest w letters us tests is.toFinset i hm D

lemma cgloop_val (C : Tester A T) (cchd : T → Finset I → Word A → Word A → Counted T)
    (hc : ∀ t S x y, (cchd t S x y).val = C.chd t S x y) (cest : T → Counted ℚ)
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T)
    (hm : 0 < m) (is : List I) :
    (cgloop cchd cest w letters us tests hm is).val =
      gloop C w letters us tests (fun t => (cest t).val) hm is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [cgloop, gloop, bind_val, cgstep_val C cchd hc, ih]

/-- Instrumented selection. -/
def cgselect (cchd : T → Finset I → Word A → Word A → Counted T) (cest : T → Counted ℚ)
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I) (ρ : ℚ) (hp : 0 < ρ)
    (us : Roster U) (tests : U → T) :
    Counted (Fin (count order.items.length us.items.length ρ) → Word A) :=
  cgloop cchd cest w letters us tests (count_pos (roster_pos us) hp) order.items

theorem cgselect_val (C : Tester A T) (cchd : T → Finset I → Word A → Word A → Counted T)
    (hc : ∀ t S x y, (cchd t S x y).val = C.chd t S x y) (cest : T → Counted ℚ)
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I) (ρ : ℚ) (hp : 0 < ρ)
    (us : Roster U) (tests : U → T) :
    (cgselect cchd cest w letters order ρ hp us tests).val =
      gselect C w letters order ρ hp us tests (fun t => (cest t).val) :=
  cgloop_val C cchd hc cest w letters us tests _ _

/-! ### Congruence -/

section congr
variable {T' : Type}

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] in
omit [Fintype I] in
lemma gkernel_congr (C : Tester A T) (C' : Tester A T') (us : Roster U) (tests : U → T)
    (tests' : U → T') (est : T → ℚ) (est' : T' → ℚ)
    (h : ∀ u S x y, est (C.chd (tests u) S x y) = est' (C'.chd (tests' u) S x y))
    (S : Finset I) (x y : Word A) :
    gkernel C us tests S est x y = gkernel C' us tests' S est' x y := by
  simp only [gkernel, Roster.total, h]

omit [Fintype I] in
lemma gstep_congr (C : Tester A T) (C' : Tester A T') (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T) (tests' : U → T')
    (est : T → ℚ) (est' : T' → ℚ)
    (h : ∀ u S x y, est (C.chd (tests u) S x y) = est' (C'.chd (tests' u) S x y))
    (S : Finset I) (i : I) (hm : 0 < m) (D : Fin m → Word A) :
    gstep C w letters us tests est S i hm D = gstep C' w letters us tests' est' S i hm D := by
  simp only [gstep, gkernel_congr C C' us tests tests' est est' h]

omit [Fintype I] in
lemma gloop_congr (C : Tester A T) (C' : Tester A T') (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (us : Roster U) (tests : U → T) (tests' : U → T')
    (est : T → ℚ) (est' : T' → ℚ)
    (h : ∀ u S x y, est (C.chd (tests u) S x y) = est' (C'.chd (tests' u) S x y))
    (hm : 0 < m) (is : List I) :
    gloop C w letters us tests est hm is = gloop C' w letters us tests' est' hm is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [gloop, ih, gstep_congr C C' w letters us tests tests' est est' h]

omit [Fintype I] in
theorem gselect_congr (C : Tester A T) (C' : Tester A T') (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (order : Order I) (ρ : ℚ) (hp : 0 < ρ) (us : Roster U)
    (tests : U → T) (tests' : U → T') (est : T → ℚ) (est' : T' → ℚ)
    (h : ∀ u S x y, est (C.chd (tests u) S x y) = est' (C'.chd (tests' u) S x y)) :
    gselect C w letters order ρ hp us tests est = gselect C' w letters order ρ hp us tests' est' :=
  gloop_congr C C' w letters us tests tests' est est' h _ _

end congr

/-! ### Cost -/

abbrev kerS (h Ks : ℕ) : ℕ := (Ks + 1) * h + h
abbrev kerB (h Ks Cc Ec : ℕ) : ℕ := (lengthScan h + h * h) + (sumB h (Cc + Ec) Ks + (4 * kerS h Ks + 5)^2)

section cost
variable {cchd : T → Finset I → Word A → Word A → Counted T} {cest : T → Counted ℚ}
  {us : Roster U} {tests : U → T} {h Ks Cc Ec : ℕ}

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] in
omit [Fintype I] in
lemma cgkernel_fits (hh : us.items.length ≤ h)
    (hE : ∀ u S x y, Fits (cest (cchd (tests u) S x y).val).val Ks) (S : Finset I) (x y : Word A) :
    Fits (cgkernel cchd cest us tests S x y).val (kerS h Ks) := by
  have s := csum_fits' (fun u => do
    let c ← cchd (tests u) S y x
    cest c) us.items hh (s := Ks) (fun u _ => by simpa using hE u S y x)
  exact s.div (Fits.natLe hh)

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] in
omit [Fintype I] in
lemma cgkernel_cost (hh : us.items.length ≤ h)
    (hC : ∀ u S x y, (cchd (tests u) S x y).cost ≤ Cc)
    (hE : ∀ u S x y, (cest (cchd (tests u) S x y).val).cost ≤ Ec ∧
      Fits (cest (cchd (tests u) S x y).val).val Ks) (S : Finset I) (x y : Word A) :
    (cgkernel cchd cest us tests S x y).cost ≤ kerB h Ks Cc Ec := by
  have s := csum_fits' (fun u => do
    let c ← cchd (tests u) S y x
    cest c) us.items hh (s := Ks) (fun u _ => by simpa using (hE u S y x).2)
  have c := csum_cost' (fun u => do
    let c ← cchd (tests u) S y x
    cest c) us.items hh (c := Cc + Ec) (s := Ks)
    (fun u _ => by
      have a := hC u S y x
      have b := (hE u S y x).1
      simp only [bind_cost]; omega)
    (fun u _ => by simpa using (hE u S y x).2)
  have d := opCost_le' s (Fits.natLe hh) (G := kerS h Ks) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)
  simp only [cgkernel, bind_cost, tick_cost, cdiv_cost]
  have hs : lengthScan us.items.length ≤ lengthScan h := by unfold lengthScan; gcongr
  exact Nat.add_le_add (Nat.add_le_add hs (Nat.mul_le_mul hh hh)) (Nat.add_le_add c d)

abbrev gcellB (m n h Ks Cc Ec : ℕ) : ℕ := 2 * (m + n + 1) + kerB h Ks Cc Ec

abbrev gstepB (n alpha h m W Ks Cc Ec : ℕ) : ℕ :=
  (2 * lengthScan m + 2 * (m * alpha) + 1) + (m * alpha) * ((m * alpha) * (gcellB m n h Ks Cc Ec + 1) + 1) +
    m * drawB (m * alpha) m (weightReads n alpha + (4 * (W + m) + 5)^2) (W + m) (kerS h Ks) +
    m * (2*m + 2 + 1)

variable {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {alpha W : ℕ}

lemma cgstep_cost (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W)
    (hh : us.items.length ≤ h)
    (hC : ∀ u S x y, (cchd (tests u) S x y).cost ≤ Cc)
    (hE : ∀ u S x y, (cest (cchd (tests u) S x y).val).cost ≤ Ec ∧
      Fits (cest (cchd (tests u) S x y).val).val Ks)
    (S : Finset I) (i : I) (hm : 0 < m) (D : Fin m → Word A) :
    (cgstep cchd cest w letters us tests S i hm D).cost ≤
      gstepB (Fintype.card I) alpha h m W Ks Cc Ec := by
  simp only [cgstep, bind_cost, tick_cost, selectedWords_cost, gstepB]
  set a := (Roster.indices hm).pairs (letters i) with ha'
  have hL : a.items.length ≤ m * alpha := by
    rw [ha', Roster.pairs_length, Roster.indices_length]
    exact Nat.mul_le_mul_left _ (ha i)
  have c1 : ∀ p q, (do
      tick (2 * (m + Fintype.card I + 1))
      cgkernel cchd cest us tests (insert i S) (extend D i p) (extend D i q) : Counted ℚ).cost ≤
      gcellB m (Fintype.card I) h Ks Cc Ec := fun p q => by
    have := cgkernel_cost hh hC hE (insert i S) (extend D i p) (extend D i q)
    simp only [bind_cost, tick_cost, gcellB]; omega
  have c2' : ∀ p, (ccache a (fun q => (do
      tick (2 * (m + Fintype.card I + 1))
      cgkernel cchd cest us tests (insert i S) (extend D i p) (extend D i q) : Counted ℚ))).cost ≤
      (m * alpha) * (gcellB m (Fintype.card I) h Ks Cc Ec + 1) := fun p =>
    (ccache_cost a _ (c1 p)).trans (Nat.mul_le_mul_right _ hL)
  have c3 := (ccache_cost a _ c2').trans (Nat.mul_le_mul_right _ hL)
  have kf : ∀ p q, Fits ((ccache a fun p => ccache a fun q => (do
      tick (2 * (m + Fintype.card I + 1))
      cgkernel cchd cest us tests (insert i S) (extend D i p) (extend D i q) : Counted ℚ)).val p q)
      (kerS h Ks) := fun p q => by
    simp only [ccache_val]
    exact cgkernel_fits hh (fun u S x y => (hE u S x y).2) _ _ _
  have wc : ∀ p, (cweight w letters i m p).cost ≤ weightReads (Fintype.card I) alpha + (4 * (W + m) + 5)^2 := fun p => by
    have := opCost_le' (hW i p.2) (Fits.natSelf m) (G := W + m) (Nat.le_add_right _ _)
      (Nat.le_add_left _ _)
    have := ha i
    simp only [cweight, bind_cost, tick_cost, cdiv_cost, weightReads]; omega
  have wf : ∀ p, Fits (cweight w letters i m p).val (W + m) := fun p =>
    (hW i p.2).div (Fits.natSelf m)
  have c4 := crationalDraws_cost hL wc wf kf m (le_refl m)
  omega

abbrev gloopB (n alpha h m W Ks Cc Ec : ℕ) : ℕ :=
  (m * (n + 1) + 1) + n * (n + 1 + gstepB n alpha h m W Ks Cc Ec)

lemma cgloop_cost (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W)
    (hh : us.items.length ≤ h)
    (hC : ∀ u S x y, (cchd (tests u) S x y).cost ≤ Cc)
    (hE : ∀ u S x y, (cest (cchd (tests u) S x y).val).cost ≤ Ec ∧
      Fits (cest (cchd (tests u) S x y).val).val Ks)
    (hm : 0 < m) (is : List I) (his : is.length ≤ Fintype.card I) :
    (cgloop cchd cest w letters us tests hm is).cost ≤
      gloopB (Fintype.card I) alpha h m W Ks Cc Ec := by
  have main : (cgloop cchd cest w letters us tests hm is).cost ≤
      (m * (Fintype.card I + 1) + 1) + is.length *
        (Fintype.card I + 1 + gstepB (Fintype.card I) alpha h m W Ks Cc Ec) := by
    induction is with
    | nil => simp [cgloop]
    | cons i is ih =>
      have h1 := ih (by simp at his; omega)
      have h2 := cgstep_cost ha hW hh hC hE is.toFinset i hm
        (cgloop cchd cest w letters us tests hm is).val
      simp only [List.length_cons] at his
      simp only [cgloop, bind_cost, tick_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact main.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ his) _)

lemma cgselect_cost (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W)
    (order : Order I) (ρ : ℚ) (hp : 0 < ρ)
    (hC : ∀ u S x y, (cchd (tests u) S x y).cost ≤ Cc)
    (hE : ∀ u S x y, (cest (cchd (tests u) S x y).val).cost ≤ Ec ∧
      Fits (cest (cchd (tests u) S x y).val).val Ks) :
    (cgselect cchd cest w letters order ρ hp us tests).cost ≤
      gloopB (Fintype.card I) alpha us.items.length
        (count order.items.length us.items.length ρ) W Ks Cc Ec :=
  cgloop_cost ha hW le_rfl hC hE _ _ order.length.le

end cost

end ThresholdCounting.Mixed
