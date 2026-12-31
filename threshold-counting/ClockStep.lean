module

public import ClockProduct

@[expose] public section

/-! Instrumented Gram entries, greedy draws, one coordinate step, the coordinate loop and the
recursive compressor `ccompress`, the twin of `ProductPanel.compress`. -/
namespace ThresholdCounting
open Counted Finset

/-- A charged run retaining the number of rows as data. The index `n` is
only the specification; downstream loops inspect `size`, not `n`. -/
structure SizedRun (n : ℕ) (α : Type) extends Counted α where
  size : ℕ
  size_eq : size = n

namespace SizedRun
variable {n : ℕ} {α β γ : Type}

def indices (r : SizedRun n α) : List (Fin n) :=
  Eq.mp (congrArg (fun m => List (Fin m)) r.size_eq) (List.finRange r.size)

lemma indices_eq (r : SizedRun n α) : r.indices = List.finRange n := by
  obtain ⟨v, m, rfl⟩ := r
  rfl

/-- Use the recorded row count for a scan of a single word column. -/
def scan (r : SizedRun n (Fin n → α))
    (k : ∀ m, (Fin m → α) → Counted γ) : Counted γ := do
  let p ← r.toCounted
  k r.size (fun j => p (Fin.cast r.size_eq j))

lemma scan_eq (r : SizedRun n (Fin n → α)) (k : ∀ m, (Fin m → α) → Counted γ) :
    r.scan k = (r.toCounted >>= k n) := by
  obtain ⟨v, m, rfl⟩ := r
  rfl

/-- Run a consumer at the returned size, reindexing both answer columns
by the same erased equality. -/
def readout (r : SizedRun n ((Fin n → α) × (Fin n → β)))
    (k : ∀ m, ((Fin m → α) × (Fin m → β)) → Counted γ) : Counted γ := do
  let p ← r.toCounted
  k r.size (fun j => p.1 (Fin.cast r.size_eq j), fun j => p.2 (Fin.cast r.size_eq j))

lemma readout_eq (r : SizedRun n ((Fin n → α) × (Fin n → β)))
    (k : ∀ m, ((Fin m → α) × (Fin m → β)) → Counted γ) :
    r.readout k = (r.toCounted >>= k n) := by
  obtain ⟨v, m, rfl⟩ := r
  rfl

end SizedRun

namespace Roster
variable {P Q : Type}

lemma fromList_items (l : List P) (ne : l ≠ []) (nd : l.Nodup) (full : ∀ p, p ∈ l) :
    (fromList l ne nd full).items = l := by
  cases l with
  | nil => exact (ne rfl).elim
  | cons h t => rfl

lemma indices_length {m : ℕ} (hm : 0 < m) : (indices hm).items.length = m := by
  rw [indices, fromList_items, List.length_finRange]

lemma pairs_length (a : Roster P) (b : Roster Q) :
    (a.pairs b).items.length = a.items.length * b.items.length := by
  have key : ∀ (l : List (P × Q)) ne nd full, (fromList l ne nd full).items.length = l.length :=
    fun l ne nd full => by rw [fromList_items]
  unfold pairs
  exact (key _ _ _ _).trans (List.length_product ..)

lemma tail_length_le (a : Roster P) : a.tail.length ≤ a.items.length := by
  simp [items]

end Roster

section draws
variable {P : Type}

/-- Instrumented `drawScore`. Every summand is charged three table lookups (count, weight,
matrix entry; a table with `n` entries is charged `n`), the weight computation and three
arithmetic operations. -/
def cdrawScore (a : Roster P) (K : P → P → ℚ) (w : P → Counted ℚ) (c : P → ℕ) (j : ℕ) (q : P) :
    Counted ℚ := do
  let s ← csum (fun p => do
    tick (3 * a.items.length + j)
    let wp ← w p
    let t ← cmul j wp
    let u ← csub (c p) t
    cmul u (K p q)) a.items
  let d ← cmul 2 s
  tick (2 * a.items.length)
  cadd d (K q q)

lemma cdrawScore_val (a : Roster P) (K : P → P → ℚ) (w : P → Counted ℚ) (c : P → ℕ) (j : ℕ)
    (q : P) : (cdrawScore a K w c j q).val = drawScore a K (fun p => (w p).val) c j q := by
  simp [cdrawScore, drawScore, Roster.total, csum_val, Roster.items]

abbrev termS (M Ws Ks : ℕ) : ℕ := (M + (M + Ws) + 1) + Ks
abbrev termB (L M cw Ws Ks : ℕ) : ℕ := 3 * L + M + cw + 3 * (4 * termS M Ws Ks + 5)^2
abbrev scoreS (L M Ws Ks : ℕ) : ℕ := (1 + (termS M Ws Ks + 1) * L) + Ks + 1
abbrev scoreB (L M cw Ws Ks : ℕ) : ℕ :=
  sumB L (termB L M cw Ws Ks) (termS M Ws Ks) + 2 * (4 * scoreS L M Ws Ks + 5)^2 + 2 * L

section
variable {a : Roster P} {K : P → P → ℚ} {w : P → Counted ℚ} {c : P → ℕ} {j : ℕ}
  {L M cw Ws Ks : ℕ}

lemma cdrawScore_term_fits (hw : ∀ p, Fits (w p).val Ws) (hK : ∀ p q, Fits (K p q) Ks)
    (hc : ∀ p, c p ≤ M) (hj : j ≤ M) (p q : P) :
    Fits ((((c p : ℚ) - j * (w p).val)) * K p q) (termS M Ws Ks) :=
  ((Fits.natLe (hc p)).sub ((Fits.natLe hj).mul (hw p))).mul (hK p q)

lemma cdrawScore_fits (hL : a.items.length ≤ L) (hw : ∀ p, Fits (w p).val Ws)
    (hK : ∀ p q, Fits (K p q) Ks) (hc : ∀ p, c p ≤ M) (hj : j ≤ M) (q : P) :
    Fits (cdrawScore a K w c j q).val (scoreS L M Ws Ks) := by
  have s := csum_fits' (fun p => do
    tick (3 * a.items.length + j)
    let wp ← w p
    let t ← cmul j wp
    let u ← csub (c p) t
    cmul u (K p q)) a.items hL (s := termS M Ws Ks)
    (fun p _ => by simpa using cdrawScore_term_fits hw hK hc hj p q)
  simpa [cdrawScore] using ((Fits.two.mul s).add (hK q q))

lemma cdrawScore_cost (hL : a.items.length ≤ L) (hcw : ∀ p, (w p).cost ≤ cw)
    (hw : ∀ p, Fits (w p).val Ws) (hK : ∀ p q, Fits (K p q) Ks) (hc : ∀ p, c p ≤ M) (hj : j ≤ M)
    (q : P) : (cdrawScore a K w c j q).cost ≤ scoreB L M cw Ws Ks := by
  have tf := fun p => cdrawScore_term_fits hw hK hc hj p q
  have s := csum_fits' (fun p => do
    tick (3 * a.items.length + j)
    let wp ← w p
    let t ← cmul j wp
    let u ← csub (c p) t
    cmul u (K p q)) a.items hL (s := termS M Ws Ks) (fun p _ => by simpa using tf p)
  have cs := csum_cost' (fun p => do
    tick (3 * a.items.length + j)
    let wp ← w p
    let t ← cmul j wp
    let u ← csub (c p) t
    cmul u (K p q)) a.items hL (c := termB L M cw Ws Ks) (s := termS M Ws Ks)
    (fun p _ => by
      have e1 := opCost_le' (Fits.natLe hj) (hw p) (G := termS M Ws Ks)
        (by unfold termS; omega) (by unfold termS; omega)
      have e2 := opCost_le' (Fits.natLe (hc p)) ((Fits.natLe hj).mul (hw p)) (G := termS M Ws Ks)
        (by unfold termS; omega) (by unfold termS; omega)
      have e3 := opCost_le' ((Fits.natLe (hc p)).sub ((Fits.natLe hj).mul (hw p))) (hK p q)
        (G := termS M Ws Ks) (by unfold termS; omega) (by unfold termS; omega)
      have e4 := hcw p
      simp only [bind_cost, tick_cost, cmul_cost, csub_cost, cmul_val, csub_val, termB]
      omega)
    (fun p _ => by simpa using tf p)
  have d1 := opCost_le' Fits.two s (G := scoreS L M Ws Ks) (by unfold scoreS; omega)
    (by unfold scoreS; omega)
  have d2 := opCost_le' (Fits.two.mul s) (hK q q) (G := scoreS L M Ws Ks)
    (by unfold scoreS; omega) (by unfold scoreS; omega)
  simp only [cdrawScore, bind_cost, tick_cost, cmul_cost, cadd_cost, cmul_val, scoreB]
  omega

end

variable [DecidableEq P]

/-- Instrumented `rationalDraws`. -/
def crationalDraws (a : Roster P) (K : P → P → ℚ) (w : P → Counted ℚ) :
    (m : ℕ) → Counted ((P → ℕ) × (Fin m → P))
  | 0 => pure (fun _ => 0, Fin.elim0)
  | j+1 => do
    let prev ← crationalDraws a K w j
    let q ← cfirstMinimum (cdrawScore a K w prev.1 (j+1)) a.head a.tail
    let old := prev.1 q
    tick (j + 3 + opCost old 1 + opCost j 1)
    let updated := old + 1
    pure (Function.update prev.1 q updated, Fin.cons q prev.2)

lemma crationalDraws_val (a : Roster P) (K : P → P → ℚ) (w : P → Counted ℚ) (m : ℕ) :
    (crationalDraws a K w m).val = rationalDraws a K (fun p => (w p).val) m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    simp only [crationalDraws, rationalDraws, bind_val, pure_val, ih, cfirstMinimum_val,
      cdrawScore_val]
    have update (c : P → ℕ) (q : P) : Function.update c q (c q + 1) =
        fun p => c p + if p = q then 1 else 0 := by
      funext p
      by_cases eq : p = q
      · subst p; simp
      · simp [eq]
    rw [update]

lemma rationalDraws_count_le (a : Roster P) (K : P → P → ℚ) (w : P → ℚ) (m : ℕ) (p : P) :
    (rationalDraws a K w m).1 p ≤ m := by
  induction m with
  | zero => simp [rationalDraws]
  | succ j ih =>
    simp only [rationalDraws]
    split <;> omega

abbrev drawB (L M cw Ws Ks : ℕ) : ℕ :=
  L * (2 * scoreB L M cw Ws Ks + (4 * scoreS L M Ws Ks + 5)^2 + 1) + (M + 3 + (4 * M + 5)^2 + (4 * M + 5)^2)

lemma crationalDraws_cost {a : Roster P} {K : P → P → ℚ} {w : P → Counted ℚ}
    {L M cw Ws Ks : ℕ} (hL : a.items.length ≤ L) (hcw : ∀ p, (w p).cost ≤ cw)
    (hw : ∀ p, Fits (w p).val Ws) (hK : ∀ p q, Fits (K p q) Ks) (j : ℕ) (hj : j ≤ M) :
    (crationalDraws a K w j).cost ≤ j * drawB L M cw Ws Ks := by
  induction j with
  | zero => simp [crationalDraws]
  | succ j ih =>
    have h1 := ih (by omega)
    have hc : ∀ p, (crationalDraws a K w j).val.1 p ≤ M := fun p => by
      rw [crationalDraws_val]; exact (rationalDraws_count_le a K _ j p).trans (by omega)
    have h2 := cfirstMinimum_cost (cdrawScore a K w (crationalDraws a K w j).val.1 (j+1))
      a.head a.tail (fun q => cdrawScore_cost hL hcw hw hK hc hj q)
      (fun q => cdrawScore_fits hL hw hK hc hj q)
    have h3 : a.tail.length * (2 * scoreB L M cw Ws Ks + (4 * scoreS L M Ws Ks + 5)^2 + 1) ≤
        L * (2 * scoreB L M cw Ws Ks + (4 * scoreS L M Ws Ks + 5)^2 + 1) :=
      Nat.mul_le_mul_right _ (a.tail_length_le.trans hL)
    have h4 := fun q => opCost_le' (Fits.natLe (hc q)) Fits.one (G := M) le_rfl (Nat.zero_le _)
    have h5 := h4 (cfirstMinimum (cdrawScore a K w (crationalDraws a K w j).val.1 (j+1))
      a.head a.tail).val
    have h6 := opCost_le' (Fits.natLe (show j ≤ M by omega)) Fits.one (G := M) le_rfl (Nat.zero_le _)
    simp only [crationalDraws, bind_cost, tick_cost, pure_cost, drawB] at h1 ⊢
    rw [Nat.succ_mul]
    omega

end draws

namespace ProductPanel
variable {I U : Type} {A : I → Type} [Fintype I] [DecidableEq I] {m : ℕ}

/-- Instrumented Gram entry (`measure`/`kernel`): one child per test, one estimate per child. -/
def cmeasure (us : Roster U) (tests : U → CTest A) (S : Finset I) (cest : CTest A → Counted ℚ)
    (x y : Word A) : Counted ℚ := do
  let s ← csum (fun u => do
    let c ← cchild (tests u) S x y
    cest c) us.items
  let h := us.items.length
  tick (lengthScan h)
  cdiv s h

omit [Fintype I] in
lemma cmeasure_val' (us : Roster U) (tests : U → Test A) (S : Finset I)
    (est : Test A → ℚ × ℕ) (x y : Word A) :
    kernel us tests S (fun l => (est l).1) x y =
      (us.items.map fun u => (est (child (tests u) S x y)).1).sum / us.items.length := rfl

lemma cmeasure_val (us : Roster U) (tests : U → CTest A) (S : Finset I)
    (cest : CTest A → Counted ℚ) (est : Test A → ℚ × ℕ)
    (hest : ∀ l, (cest l).val = (est (erase l)).1) (x y : Word A) :
    (cmeasure us tests S cest x y).val =
      kernel us (fun u => erase (tests u)) S (fun l => (est l).1) x y := by
  rw [cmeasure_val']
  simp only [cmeasure, bind_val, cdiv_val, csum_val, hest, cchild_val]

abbrev measS (h Ks : ℕ) : ℕ := (Ks + 1) * h + h
abbrev measB (n len h Ks Ec : ℕ) : ℕ :=
  sumB h (childB n len + Ec) Ks + (lengthScan h + (4 * measS h Ks + 5)^2)

section
variable {us : Roster U} {tests : U → CTest A} {cest : CTest A → Counted ℚ}
  {h len e R Ks Ec : ℕ}

lemma cmeasure_fits (S : Finset I) (hh : us.items.length ≤ h) (ht : ∀ u, Bdd (tests u) len e R)
    (hE : ∀ l', Bdd l' (2 * len) (childE (Fintype.card I) e R) R →
      (cest l').cost ≤ Ec ∧ Fits (cest l').val Ks) (x y : Word A) :
    Fits (cmeasure us tests S cest x y).val (measS h Ks) := by
  have s := csum_fits' (fun u => do
    let c ← cchild (tests u) S x y
    cest c) us.items hh (s := Ks)
    (fun u _ => by simpa using (hE _ (cchild_bdd S x y (ht u))).2)
  exact s.div (Fits.natLe hh)

lemma cmeasure_cost (S : Finset I) (hh : us.items.length ≤ h) (ht : ∀ u, Bdd (tests u) len e R)
    (hE : ∀ l', Bdd l' (2 * len) (childE (Fintype.card I) e R) R →
      (cest l').cost ≤ Ec ∧ Fits (cest l').val Ks) (x y : Word A) :
    (cmeasure us tests S cest x y).cost ≤ measB (Fintype.card I) len h Ks Ec := by
  have s := csum_fits' (fun u => do
    let c ← cchild (tests u) S x y
    cest c) us.items hh (s := Ks)
    (fun u _ => by simpa using (hE _ (cchild_bdd S x y (ht u))).2)
  have c := csum_cost' (fun u => do
    let c ← cchild (tests u) S x y
    cest c) us.items hh (c := childB (Fintype.card I) len + Ec) (s := Ks)
    (fun u _ => by
      have a := cchild_cost S x y (ht u)
      have b := (hE _ (cchild_bdd S x y (ht u))).1
      simp only [bind_cost]; omega)
    (fun u _ => by simpa using (hE _ (cchild_bdd S x y (ht u))).2)
  have d := opCost_le' s (Fits.natLe hh) (G := measS h Ks) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)
  simp only [cmeasure, bind_cost, tick_cost, cdiv_cost]
  have scan : lengthScan us.items.length ≤ lengthScan h := by unfold lengthScan; gcongr
  exact Nat.add_le_add c (Nat.add_le_add scan d)

end

/-- Each of the two possible pins (the fixed prefix and the signed key)
can scan the mask and its word before reaching the letter table. -/
abbrev weightReads (n alpha : ℕ) := 4 * n + 4 + alpha

/-- Instrumented `weight`: a possibly pinned marginal and a division. -/
def cweight (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (i : I) (m : ℕ)
    (p : Fin m × A i) : Counted ℚ := do
  tick (weightReads (Fintype.card I) (letters i).items.length)
  cdiv (w i p.2) m

omit [DecidableEq I] in
lemma cweight_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (i : I) (m : ℕ)
    (p : Fin m × A i) : (cweight w letters i m p).val = weight w i p := rfl

/-- Materialize the selected words. The draw history and previous word
array each have at most m updates. The new word adds one coordinate
update, not a thunk that reruns a search. -/
def selectedWords (hm : 0 < m) (D : Fin m → Word A) (i : I) (J : Fin m → Fin m × A i) :
    Counted (Fin m → Word A) :=
  ccache (Roster.indices hm) fun j => do
    tick (2 * m + 2)
    let p := J j
    let word := D p.1
    pure (Function.update word i p.2)

omit [Fintype I] in
lemma selectedWords_val (hm : 0 < m) (D : Fin m → Word A) (i : I) (J : Fin m → Fin m × A i) :
    (selectedWords hm D i J).val = fun j => extend D i (J j) := by
  simp only [selectedWords, ccache_val, bind_val, pure_val, extend]

private lemma fill_fixed {P Q : Type} [DecidableEq P] (v : P → Counted Q) (c : ℕ)
    (h : ∀ p, (v p).cost = c) (p : P) (l : List P) :
    (cfill v p l).cost = (l.length + 1) * (c+1) := by
  induction l generalizing p with
  | nil => simp [cfill, h]
  | cons q l ih =>
    simp only [cfill, bind_cost, tick_cost, pure_cost, h, ih, List.length_cons]
    rw [Nat.succ_mul (l.length + 1)]
    omega

omit [Fintype I] in
lemma selectedWords_cost (hm : 0 < m) (D : Fin m → Word A) (i : I) (J : Fin m → Fin m × A i) :
    (selectedWords hm D i J).cost = m * (2 * m + 2 + 1) := by
  unfold selectedWords ccache
  rw [fill_fixed _ (2*m+2) (fun _ => by simp only [bind_cost, tick_cost, pure_cost, Nat.add_zero])]
  exact congrArg (· * (2*m+2+1)) (Roster.indices_length hm)

variable [∀ i, DecidableEq (A i)]

/-- Instrumented `step`. -/
def cstep (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → CTest A) (cest : CTest A → Counted ℚ) (S : Finset I) (i : I) (hm : 0 < m)
    (D : Fin m → Word A) : Counted (Fin m → Word A) := do
  let a := (Roster.indices hm).pairs (letters i)
  tick (2 * lengthScan m + 2 * a.items.length + 1)
  let x := extend D i
  let K ← ccache a fun p => ccache a fun q => do
    tick (2 * (m + Fintype.card I + 1))
    cmeasure us tests (insert i S) cest (x p) (x q)
  let J ← crationalDraws a K (cweight w letters i m) m
  selectedWords hm D i J.2

lemma cstep_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → CTest A) (cest : CTest A → Counted ℚ) (est : Test A → ℚ × ℕ)
    (hest : ∀ l, (cest l).val = (est (erase l)).1) (S : Finset I) (i : I) (hm : 0 < m)
    (D : Fin m → Word A) :
    (cstep w letters us tests cest S i hm D).val =
      (step w letters us (fun u => erase (tests u)) est S i hm D).1 := by
  simp only [cstep, step, bind_val, selectedWords_val, ccache_val, crationalDraws_val, Roster.cache_eq,
    measure_eq, cmeasure_val _ _ _ _ est hest, cweight_val]

abbrev cellB (m n len h Ks Ec : ℕ) : ℕ := 2 * (m + n + 1) + measB n len h Ks Ec

abbrev stepB (n alpha h len m W Ks Ec : ℕ) : ℕ :=
  (2 * lengthScan m + 2 * (m * alpha) + 1) + (m * alpha) * ((m * alpha) * (cellB m n len h Ks Ec + 1) + 1) +
    m * drawB (m * alpha) m (weightReads n alpha + (4 * (W + m) + 5)^2) (W + m) (measS h Ks) +
    m * (2*m + 2 + 1)

section
variable {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {us : Roster U}
  {tests : U → CTest A} {cest : CTest A → Counted ℚ} {alpha W h len e R Ks Ec : ℕ}

lemma cstep_cost (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W)
    (hh : us.items.length ≤ h) (ht : ∀ u, Bdd (tests u) len e R)
    (hE : ∀ l', Bdd l' (2 * len) (childE (Fintype.card I) e R) R →
      (cest l').cost ≤ Ec ∧ Fits (cest l').val Ks)
    (S : Finset I) (i : I) (hm : 0 < m) (D : Fin m → Word A) :
    (cstep w letters us tests cest S i hm D).cost ≤
      stepB (Fintype.card I) alpha h len m W Ks Ec := by
  simp only [cstep, bind_cost, tick_cost, selectedWords_cost, stepB]
  set a := (Roster.indices hm).pairs (letters i) with ha'
  have hL : a.items.length ≤ m * alpha := by
    rw [ha', Roster.pairs_length, Roster.indices_length]
    exact Nat.mul_le_mul_left _ (ha i)
  have c1 : ∀ p q, (do
      tick (2 * (m + Fintype.card I + 1))
      cmeasure us tests (insert i S) cest (extend D i p) (extend D i q) : Counted ℚ).cost ≤
      cellB m (Fintype.card I) len h Ks Ec := fun p q => by
    have := cmeasure_cost (insert i S) hh ht hE (extend D i p) (extend D i q)
    simp only [bind_cost, tick_cost, cellB]; omega
  have c2 := fun p => ccache_cost a (fun q => (do
      tick (2 * (m + Fintype.card I + 1))
      cmeasure us tests (insert i S) cest (extend D i p) (extend D i q) : Counted ℚ)) (c1 p)
  have c2' : ∀ p, (ccache a (fun q => (do
      tick (2 * (m + Fintype.card I + 1))
      cmeasure us tests (insert i S) cest (extend D i p) (extend D i q) : Counted ℚ))).cost ≤
      (m * alpha) * (cellB m (Fintype.card I) len h Ks Ec + 1) := fun p =>
    (c2 p).trans (Nat.mul_le_mul_right _ hL)
  have c3 := (ccache_cost a _ c2').trans (Nat.mul_le_mul_right _ hL)
  have kf : ∀ p q, Fits ((ccache a fun p => ccache a fun q => (do
      tick (2 * (m + Fintype.card I + 1))
      cmeasure us tests (insert i S) cest (extend D i p) (extend D i q) : Counted ℚ)).val p q)
      (measS h Ks) := fun p q => by
    simp only [ccache_val]
    exact cmeasure_fits (insert i S) hh ht hE _ _
  have wc : ∀ p, (cweight w letters i m p).cost ≤ weightReads (Fintype.card I) alpha + (4 * (W + m) + 5)^2 := fun p => by
    have := opCost_le' (hW i p.2) (Fits.natSelf m) (G := W + m) (Nat.le_add_right _ _)
      (Nat.le_add_left _ _)
    have := ha i
    simp only [cweight, bind_cost, tick_cost, cdiv_cost, weightReads]; omega
  have wf : ∀ p, Fits (cweight w letters i m p).val (W + m) := fun p =>
    (hW i p.2).div (Fits.natSelf m)
  have c4 := crationalDraws_cost hL wc wf kf m (le_refl m)
  omega

end

/-- Instrumented `loop`. -/
def cloop (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → CTest A) (cest : CTest A → Counted ℚ) (hm : 0 < m) :
    List I → Counted (Fin m → Word A)
  | [] => do
    tick (m * (Fintype.card I + 1) + 1)
    pure (fun _ i => (letters i).head)
  | i :: is => do
    let D ← cloop w letters us tests cest hm is
    tick (is.length + 1)
    cstep w letters us tests cest is.toFinset i hm D

lemma cloop_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (us : Roster U)
    (tests : U → CTest A) (cest : CTest A → Counted ℚ) (est : Test A → ℚ × ℕ)
    (hest : ∀ l, (cest l).val = (est (erase l)).1) (hm : 0 < m) (is : List I) :
    (cloop w letters us tests cest hm is).val =
      (loop w letters us (fun u => erase (tests u)) est hm is).1 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [cloop, loop, bind_val, cstep_val w letters us tests cest est hest, ih]

abbrev loopB (n alpha h len m W Ks Ec : ℕ) : ℕ :=
  (m * (n + 1) + 1) + n * (n + 1 + stepB n alpha h len m W Ks Ec)

section
variable {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {us : Roster U}
  {tests : U → CTest A} {cest : CTest A → Counted ℚ} {alpha W h len e R Ks Ec : ℕ}

lemma cloop_cost (ha : ∀ i, (letters i).items.length ≤ alpha) (hW : ∀ i a, Fits (w i a) W)
    (hh : us.items.length ≤ h) (ht : ∀ u, Bdd (tests u) len e R)
    (hE : ∀ l', Bdd l' (2 * len) (childE (Fintype.card I) e R) R →
      (cest l').cost ≤ Ec ∧ Fits (cest l').val Ks)
    (hm : 0 < m) (is : List I) (his : is.length ≤ Fintype.card I) :
    (cloop w letters us tests cest hm is).cost ≤
      loopB (Fintype.card I) alpha h len m W Ks Ec := by
  have main : (cloop w letters us tests cest hm is).cost ≤
      (m * (Fintype.card I + 1) + 1) + is.length *
        (Fintype.card I + 1 + stepB (Fintype.card I) alpha h len m W Ks Ec) := by
    induction is with
    | nil => simp [cloop]
    | cons i is ih =>
      have h1 := ih (by simp at his; omega)
      have h2 := cstep_cost ha hW hh ht hE is.toFinset i hm
        (cloop w letters us tests cest hm is).val
      simp only [List.length_cons] at his
      simp only [cloop, bind_cost, tick_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact main.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ his) _)

end

/-- Charge for computing the list length and the child tolerance from `ρ`: eleven rational
operations on the displayed operands. -/
def paramCost (n h : ℕ) (ρ : ℚ) : ℕ :=
  opCost 1 n + opCost 4 h + opCost (max 1 (n : ℚ)) (max 1 (n : ℚ)) +
    opCost (4 * h) ((max 1 (n : ℚ))^2) + opCost ρ ρ +
    opCost (4 * h * (max 1 (n : ℚ))^2) (ρ^2) + opCost (4 * h * (max 1 (n : ℚ))^2 / ρ^2) 1 +
    opCost ρ (max 1 (n : ℚ)) + opCost (ρ / max 1 (n : ℚ)) (ρ / max 1 (n : ℚ)) +
    opCost 16 h + opCost ((ρ / max 1 (n : ℚ))^2) (16 * h)

def compressionSetup (n h : ℕ) (ρ : ℚ) : ℕ :=
  lengthScan n + lengthScan h + paramCost n h ρ

/-- Instrumented `compress`. -/
def ccompress (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) {U : Type} (us : Roster U) (tests : U → CTest A) :
    SizedRun (count order.items.length us.items.length ρ)
      (Fin (count order.items.length us.items.length ρ) → Word A) :=
  let n := order.items.length
  let h := us.items.length
  let m := count n h ρ
  let run : Counted (Fin m → Word A) := match d with
    | 0 => do
      tick (compressionSetup n h ρ)
      tick (m * (n + 1) + 1)
      pure (fun _ i => (letters i).head)
    | d+1 => do
      tick (compressionSetup n h ρ)
      let child := budget n h ρ
      let cest := fun l : CTest A =>
        (ccompress w letters order d child
          (budget_pos (roster_pos us) hp) single (fun _ => l)).scan fun _ => crealMean l
      cloop (m := m) w letters us tests cest (count_pos (roster_pos us) hp) order.items
  ⟨run, m, rfl⟩

/-- The instrumented compressor returns exactly the list of `compress`. -/
theorem ccompress_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (d : ℕ) (ρ : ℚ) (hp : 0 < ρ) {U : Type} (us : Roster U) (tests : U → CTest A) :
    (ccompress w letters order d ρ hp us tests).val =
      (compress w letters order d ρ hp us (fun u => erase (tests u))).1 := by
  induction d generalizing U ρ with
  | zero => rfl
  | succ d ih =>
    rw [ccompress, compress]
    simp only [bind_val]
    exact cloop_val w letters us tests _ _ (fun l => by
      simp only [SizedRun.scan_eq, bind_val, crealMean_val, ih]) _ _

end ProductPanel
end ThresholdCounting
