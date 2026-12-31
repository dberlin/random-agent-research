module

public import ClockModel
public import RationalStep

@[expose] public section

/-! Instrumented list combinators: counted sums, caches and first minima. -/
namespace ThresholdCounting
open Counted

variable {P Q : Type}

/-- Sum the counted terms, charging every addition. Mirrors `List.sum` (a right fold). -/
def csum (f : P → Counted ℚ) : List P → Counted ℚ
  | [] => pure 0
  | p :: ps => do
    let a ← f p
    let r ← csum f ps
    cadd a r

lemma csum_val (f : P → Counted ℚ) (l : List P) :
    (csum f l).val = (l.map fun p => (f p).val).sum := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [csum, ih]

lemma csum_fits (f : P → Counted ℚ) (l : List P) {s : ℕ} (hs : ∀ p ∈ l, Fits (f p).val s) :
    Fits (csum f l).val ((s+1) * l.length) := by
  induction l with
  | nil => exact Fits.zero
  | cons p ps ih =>
    have h := (hs p (by simp)).add (ih fun q hq => hs q (List.mem_cons_of_mem _ hq))
    simp only [csum, bind_val, cadd_val, List.length_cons]
    exact h.mono (by rw [Nat.mul_succ]; omega)

abbrev sumB (len c s : ℕ) : ℕ := len * (c + (2 * (s+1) + 2 * ((s+1)*len+1) + 1)^2)

lemma sumB_mono {len L c s : ℕ} (h : len ≤ L) : sumB len c s ≤ sumB L c s := by
  unfold sumB; gcongr

lemma csum_cost (f : P → Counted ℚ) (l : List P) {c s : ℕ} (hc : ∀ p ∈ l, (f p).cost ≤ c)
    (hs : ∀ p ∈ l, Fits (f p).val s) : (csum f l).cost ≤ sumB l.length c s := by
  induction l with
  | nil => simp [csum]
  | cons p ps ih =>
    have h1 := hc p (by simp)
    have h2 := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have h3 := opCost_le (hs p (by simp))
      (csum_fits f ps fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have h4 : (2 * (s+1) + 2 * ((s+1)*ps.length+1) + 1)^2 ≤
        (2 * (s+1) + 2 * ((s+1)*(ps.length+1)+1) + 1)^2 := by gcongr; omega
    simp only [csum, bind_cost, cadd_cost, List.length_cons, sumB] at h2 ⊢
    generalize (2 * (s+1) + 2 * ((s+1)*(ps.length+1)+1) + 1)^2 = Q' at h4 ⊢
    generalize (2 * (s+1) + 2 * ((s+1)*ps.length+1) + 1)^2 = Q0 at h2 h3 h4
    have h5 : ps.length * (c + Q0) ≤ ps.length * (c + Q') := by gcongr
    rw [Nat.succ_mul]
    omega

lemma csum_cost' (f : P → Counted ℚ) (l : List P) {L c s : ℕ} (hl : l.length ≤ L)
    (hc : ∀ p ∈ l, (f p).cost ≤ c) (hs : ∀ p ∈ l, Fits (f p).val s) :
    (csum f l).cost ≤ sumB L c s := (csum_cost f l hc hs).trans (sumB_mono hl)

lemma csum_fits' (f : P → Counted ℚ) (l : List P) {L s : ℕ} (hl : l.length ≤ L)
    (hs : ∀ p ∈ l, Fits (f p).val s) : Fits (csum f l).val ((s+1) * L) :=
  (csum_fits f l hs).mono (Nat.mul_le_mul_left _ hl)

/-- Instrumented `Roster.fill`: one stored entry per listed item. -/
def cfill [DecidableEq P] (v : P → Counted Q) (p : P) : List P → Counted (P → Q)
  | [] => do
    let r ← v p
    tick 1
    pure (Function.const P r)
  | q :: qs => do
    let r ← v p
    let rest ← cfill v q qs
    tick 1
    pure (Function.update rest p r)

def ccache [DecidableEq P] (a : Roster P) (v : P → Counted Q) : Counted (P → Q) :=
  cfill v a.head a.tail

lemma cfill_val [DecidableEq P] (v : P → Counted Q) (p : P) (l : List P) :
    (cfill v p l).val = (Roster.fill (fun p => ((v p).val, 0)) p l).1 := by
  induction l generalizing p with
  | nil => rfl
  | cons q qs ih => simp [cfill, Roster.fill, ih]

lemma ccache_val [DecidableEq P] (a : Roster P) (v : P → Counted Q) :
    (ccache a v).val = fun p => (v p).val := by
  rw [ccache, cfill_val]
  exact Roster.cache_eq a _

lemma cfill_cost [DecidableEq P] (v : P → Counted Q) (p : P) (l : List P) {c : ℕ}
    (hc : ∀ p, (v p).cost ≤ c) : (cfill v p l).cost ≤ (l.length + 1) * (c + 1) := by
  induction l generalizing p with
  | nil => simpa [cfill] using hc p
  | cons q qs ih =>
    have h1 := hc p
    have h2 := ih q
    simp only [cfill, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega

lemma ccache_cost [DecidableEq P] (a : Roster P) (v : P → Counted Q) {c : ℕ}
    (hc : ∀ p, (v p).cost ≤ c) : (ccache a v).cost ≤ a.items.length * (c + 1) :=
  cfill_cost v a.head a.tail hc

/-- Instrumented `firstMinimum`: both scores are recomputed at every comparison, as in the
pure program. -/
def cfirstMinimum (cost : P → Counted ℚ) (p : P) : List P → Counted P
  | [] => pure p
  | q :: qs => do
    tick 1
    let r ← cfirstMinimum cost q qs
    let a ← cost p
    let b ← cost r
    let t ← cle a b
    pure (if t then p else r)

lemma cfirstMinimum_val (cost : P → Counted ℚ) (p : P) (l : List P) :
    (cfirstMinimum cost p l).val = firstMinimum (fun p => (cost p).val) p l := by
  induction l generalizing p with
  | nil => rfl
  | cons q qs ih => simp [cfirstMinimum, firstMinimum, ih]

lemma cfirstMinimum_cost (cost : P → Counted ℚ) (p : P) (l : List P) {c s : ℕ}
    (hc : ∀ p, (cost p).cost ≤ c) (hs : ∀ p, Fits (cost p).val s) :
    (cfirstMinimum cost p l).cost ≤ l.length * (2 * c + (4 * s + 5)^2 + 1) := by
  induction l generalizing p with
  | nil => simp [cfirstMinimum]
  | cons q qs ih =>
    have h1 := ih q
    have h2 := hc p
    have h3 := hc (cfirstMinimum cost q qs).val
    have h4 := opCost_le' (hs p) (hs (cfirstMinimum cost q qs).val) le_rfl le_rfl
    simp only [cfirstMinimum, bind_cost, tick_cost, cle_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega


end ThresholdCounting
