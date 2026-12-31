module

public import ClockList
public import RationalSupport

@[expose] public section

/-! Instrumented products of rational factors: evaluation, restriction, conjugation,
children and empirical real means. -/
namespace ThresholdCounting
open Counted Finset
namespace ProductPanel

/-- Each of the two lengths is a scan, not an input field. At step i
both i and 1 fit the scan length plus one. Include one visited cell per
increment, then the arithmetic on the retained lengths. -/
abbrev lengthScan (n : ℕ) := n * (1 + (4 * (n + 1) + 5)^2)

end ProductPanel

namespace SizedRun
/-- Construct the row index list and fetch each stored input row once.
The dictionary read is shared across all columns of that row. -/
abbrev storeReads (m : ℕ) := ProductPanel.lengthScan m + m * m

end SizedRun

namespace ProductPanel

variable {I : Type} {A : I → Type}

/-- A factor together with the charge of each of its evaluations. -/
structure CFactor (A : I → Type) where
  scope : Finset I
  eval : Word A → Counted (ℚ × ℚ)

def CFactor.erase (t : CFactor A) : RationalFactor A := ⟨t.scope, fun x => (t.eval x).val⟩

abbrev CTest (A : I → Type) := List (CFactor A)

def erase (l : CTest A) : Test A := l.map CFactor.erase

/-- Six charged operations for one complex multiplication. -/
def cmulPair (a b : ℚ × ℚ) : Counted (ℚ × ℚ) := do
  let p ← cmul a.1 b.1
  let q ← cmul a.2 b.2
  let r ← csub p q
  let s ← cmul a.1 b.2
  let t ← cmul a.2 b.1
  let u ← cadd s t
  pure (r, u)

lemma cmulPair_val (a b : ℚ × ℚ) : (cmulPair a b).val = mul a b := rfl

lemma cmulPair_cost {a b : ℚ × ℚ} {r s : ℕ} (h1 : Fits a.1 r) (h2 : Fits a.2 r)
    (h3 : Fits b.1 s) (h4 : Fits b.2 s) : (cmulPair a b).cost ≤ 6 * (4 * (r+s) + 5)^2 := by
  have e1 := opCost_le' h1 h3 (Nat.le_add_right r s) (Nat.le_add_left s r)
  have e2 := opCost_le' h2 h4 (Nat.le_add_right r s) (Nat.le_add_left s r)
  have e3 := opCost_le' (h1.mul h3) (h2.mul h4) le_rfl le_rfl
  have e4 := opCost_le' h1 h4 (Nat.le_add_right r s) (Nat.le_add_left s r)
  have e5 := opCost_le' h2 h3 (Nat.le_add_right r s) (Nat.le_add_left s r)
  have e6 := opCost_le' (h1.mul h4) (h2.mul h3) le_rfl le_rfl
  simp only [cmulPair, bind_cost, cmul_cost, csub_cost, cadd_cost, pure_cost, cmul_val]
  omega

def ceval (x : Word A) : CTest A → Counted (ℚ × ℚ)
  | [] => pure (1, 0)
  | t :: l => do
    let a ← t.eval x
    let b ← ceval x l
    cmulPair a b

lemma ceval_val (x : Word A) (l : CTest A) : (ceval x l).val = eval x (erase l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [ceval, bind_val, cmulPair_val, ih]
    rfl

/-- Length, charge per evaluation and binary payload of every factor. -/
structure Bdd (l : CTest A) (len e R : ℕ) : Prop where
  length : l.length ≤ len
  cost : ∀ t ∈ l, ∀ x, (t.eval x).cost ≤ e
  bits : ∀ t ∈ l, ∀ x, scalarBits (t.eval x).val.1 + scalarBits (t.eval x).val.2 ≤ R

lemma Bdd.tail {t : CFactor A} {l : CTest A} {len e R : ℕ} (h : Bdd (t :: l) len e R) :
    Bdd l len e R :=
  ⟨(Nat.le_succ _).trans h.length, fun s hs => h.cost s (List.mem_cons_of_mem _ hs),
    fun s hs => h.bits s (List.mem_cons_of_mem _ hs)⟩

lemma den_mul_le (q r : ℚ) : q.den * r.den ≤ 2 ^ (scalarBits q + scalarBits r) := by
  have a := scalarBits_bound q
  have b := scalarBits_bound r
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans a)
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans b)

lemma ceval_over (x : Word A) (l : CTest A) {R : ℕ}
    (hb : ∀ t ∈ l, ∀ x, scalarBits (t.eval x).val.1 + scalarBits (t.eval x).val.2 ≤ R) :
    ∃ D, 0 < D ∧ D ≤ 2 ^ (R * l.length) ∧ Over (ceval x l).val D ∧
      |(ceval x l).val.1| ≤ 2 ^ ((R+1) * l.length) ∧ |(ceval x l).val.2| ≤ 2 ^ ((R+1) * l.length) := by
  induction l with
  | nil => exact ⟨1, by decide, by simp, by simp [ceval, Over], by simp [ceval], by simp [ceval]⟩
  | cons t l ih =>
    obtain ⟨D, hD, hle, hov, h1, h2⟩ := ih fun s hs => hb s (List.mem_cons_of_mem _ hs)
    have hR := hb t (by simp) x
    set a := (t.eval x).val with ha
    set b := (ceval x l).val with hb'
    have fa1 : |a.1| ≤ 2 ^ R := (Fits.ofBits (Nat.le_of_add_right_le hR)).abs_le
    have fa2 : |a.2| ≤ 2 ^ R := (Fits.ofBits (Nat.le_of_add_left_le hR)).abs_le
    have oa : Over a (a.1.den * a.2.den) := ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
    have key (p q r s : ℚ) (hp : |p| ≤ 2 ^ R) (hq : |q| ≤ 2 ^ R)
        (hr : |r| ≤ 2 ^ ((R+1) * l.length)) (hs : |s| ≤ 2 ^ ((R+1) * l.length)) :
        |p * r| + |q * s| ≤ 2 ^ ((R+1) * (l.length + 1)) := by
      have e : (2:ℚ) ^ ((R+1) * (l.length + 1)) =
          2 * (2 ^ R * 2 ^ ((R+1) * l.length)) := by
        rw [← pow_add, ← pow_succ']; congr 1; ring
      rw [e, abs_mul, abs_mul, two_mul]
      exact add_le_add (mul_le_mul hp hr (abs_nonneg _) (by positivity))
        (mul_le_mul hq hs (abs_nonneg _) (by positivity))
    refine ⟨(a.1.den * a.2.den) * D, by have := a.1.den_pos; have := a.2.den_pos; positivity, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, Nat.mul_succ, pow_add, mul_comm (2 ^ (R * l.length))]
      exact Nat.mul_le_mul ((den_mul_le _ _).trans (Nat.pow_le_pow_right (by decide) hR)) hle
    · simpa only [ceval, bind_val, cmulPair_val] using over_mul oa hov
    · simp only [ceval, bind_val, cmulPair_val, mul, List.length_cons]
      exact (abs_sub _ _).trans (key _ _ _ _ fa1 fa2 h1 h2)
    · simp only [ceval, bind_val, cmulPair_val, mul, List.length_cons]
      exact (abs_add_le _ _).trans (key _ _ _ _ fa1 fa2 h2 h1)

lemma ceval_fits (x : Word A) {l : CTest A} {len e R : ℕ} (h : Bdd l len e R) :
    Fits (ceval x l).val.1 ((2*R+1) * len) ∧ Fits (ceval x l).val.2 ((2*R+1) * len) := by
  obtain ⟨D, hD, hle, hov, h1, h2⟩ := ceval_over x l h.bits
  have e : R * l.length + (R+1) * l.length ≤ (2*R+1) * len := by
    calc _ = (2*R+1) * l.length := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h.length
  exact ⟨(fits_of_over hov.1 hD hle h1).mono e, (fits_of_over hov.2 hD hle h2).mono e⟩

abbrev evalB (len e R : ℕ) : ℕ := len * (e + 6 * (4 * (R + (2*R+1) * len) + 5)^2)

lemma ceval_cost (x : Word A) {l : CTest A} {len e R : ℕ} (h : Bdd l len e R) :
    (ceval x l).cost ≤ evalB len e R := by
  have main : (ceval x l).cost ≤ l.length * (e + 6 * (4 * (R + (2*R+1) * len) + 5)^2) := by
    induction l with
    | nil => simp [ceval]
    | cons t l ih =>
      have h1 := h.cost t (by simp) x
      have hR := h.bits t (by simp) x
      have h2 := ih h.tail
      have f := ceval_fits x h.tail
      have h3 := cmulPair_cost (Fits.ofBits (Nat.le_of_add_right_le hR))
        (Fits.ofBits (Nat.le_of_add_left_le hR)) f.1 f.2
      simp only [ceval, bind_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact main.trans (Nat.mul_le_mul_right _ h.length)

/-! ### Restriction, conjugation and children -/

def cbar (t : CFactor A) : CFactor A :=
  ⟨t.scope, fun x => do
    let z ← t.eval x
    let i ← cneg z.2
    pure (z.1, i)⟩

lemma cbar_erase (t : CFactor A) : (cbar t).erase = bar t.erase := rfl

variable [Fintype I] [DecidableEq I]

/-- Materializing a pinned word: every coordinate is tested for membership in `S`. -/
def pinCost (S : Finset I) : ℕ := Fintype.card I * (S.card + 1) + 1

abbrev pinB (n : ℕ) : ℕ := n * (n + 1) + 1

omit [DecidableEq I] in
lemma pinCost_le (S : Finset I) : pinCost S ≤ pinB (Fintype.card I) := by
  unfold pinCost pinB
  have := card_le_univ S
  gcongr

def cactive (S : Finset I) (x : Word A) : CTest A → Counted (CTest A)
  | [] => pure []
  | t :: l => do
    tick (t.scope.card * S.card + 1)
    let r ← cactive S x l
    pure (if Disjoint t.scope S then r
      else ⟨t.scope \ S, fun y => do tick (pinCost S); t.eval (pin S x y)⟩ :: r)

lemma cactive_val (S : Finset I) (x : Word A) (l : CTest A) :
    erase (cactive S x l).val = active S x (erase l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [cactive, bind_val, pure_val, erase, List.map_cons, active, CFactor.erase] at ih ⊢
    split
    · exact ih
    · rw [List.map_cons, ih]; rfl

lemma cactive_bdd (S : Finset I) (x : Word A) {l : CTest A} {len e R : ℕ} (h : Bdd l len e R) :
    Bdd (cactive S x l).val len (e + pinB (Fintype.card I)) R := by
  have main : (cactive S x l).val.length ≤ l.length ∧
      (∀ t ∈ (cactive S x l).val, ∀ y, (t.eval y).cost ≤ e + pinB (Fintype.card I)) ∧
      ∀ t ∈ (cactive S x l).val, ∀ y,
        scalarBits (t.eval y).val.1 + scalarBits (t.eval y).val.2 ≤ R := by
    induction l with
    | nil => simp [cactive]
    | cons t l ih =>
      obtain ⟨a, b, c⟩ := ih h.tail
      simp only [cactive, bind_val, pure_val]
      split
      · exact ⟨a.trans (Nat.le_succ _), b, c⟩
      · refine ⟨by simpa using a, fun s hs y => ?_, fun s hs y => ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hs
          · have := h.cost t (by simp) (pin S x y)
            have := pinCost_le S
            simp only [bind_cost, tick_cost]; omega
          · exact b s hs y
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact h.bits t (by simp) (pin S x y)
          · exact c s hs y
  exact ⟨main.1.trans h.length, main.2.1, main.2.2⟩

lemma cactive_cost (S : Finset I) (x : Word A) {l : CTest A} {len e R : ℕ} (h : Bdd l len e R) :
    (cactive S x l).cost ≤ len * (Fintype.card I * Fintype.card I + 1) := by
  have main : (cactive S x l).cost ≤ l.length * (Fintype.card I * Fintype.card I + 1) := by
    clear h
    induction l with
    | nil => simp [cactive]
    | cons t l ih =>
      have h1 : t.scope.card * S.card ≤ Fintype.card I * Fintype.card I :=
        Nat.mul_le_mul (card_le_univ _) (card_le_univ _)
      simp only [cactive, bind_cost, tick_cost, pure_cost, List.length_cons]
      rw [Nat.succ_mul]
      omega
  exact main.trans (Nat.mul_le_mul_right _ h.length)

def cchild (l : CTest A) (S : Finset I) (x y : Word A) : Counted (CTest A) := do
  let a ← cactive S y l
  let b ← cactive S x l
  tick (a.length + b.length + 1)
  pure (a ++ b.map cbar)

lemma cchild_val (l : CTest A) (S : Finset I) (x y : Word A) :
    erase (cchild l S x y).val = child (erase l) S x y := by
  simp only [cchild, bind_val, pure_val, child, ← cactive_val]
  simp only [erase, List.map_append, List.map_map]
  rfl

abbrev childE (n e R : ℕ) : ℕ := e + pinB n + (R + 3)^2

lemma cchild_bdd (S : Finset I) (x y : Word A) {l : CTest A} {len e R : ℕ} (h : Bdd l len e R) :
    Bdd (cchild l S x y).val (2 * len) (childE (Fintype.card I) e R) R := by
  have a := cactive_bdd S y h
  have b := cactive_bdd S x h
  simp only [cchild, bind_val, pure_val]
  refine ⟨?_, fun t ht z => ?_, fun t ht z => ?_⟩
  · have := a.length; have := b.length
    simp only [List.length_append, List.length_map]; omega
  · rcases List.mem_append.mp ht with ht | ht
    · exact (a.cost t ht z).trans (Nat.le_add_right _ _)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have c1 := b.cost s hs z
      have c2 := b.bits s hs z
      simp only [cbar, bind_cost, cneg_cost, pure_cost, opCost, scalarBits_zero]
      have : (scalarBits (s.eval z).val.2 + 2 + 1)^2 ≤ (R + 3)^2 :=
        Nat.pow_le_pow_left (by omega) 2
      unfold childE
      omega
  · rcases List.mem_append.mp ht with ht | ht
    · exact a.bits t ht z
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      simpa [cbar] using b.bits s hs z

abbrev childB (n len : ℕ) : ℕ := 2 * (len * (n * n + 1)) + 2 * len + 1

lemma cchild_cost (S : Finset I) (x y : Word A) {l : CTest A} {len e R : ℕ} (h : Bdd l len e R) :
    (cchild l S x y).cost ≤ childB (Fintype.card I) len := by
  have a := cactive_cost S y h
  have b := cactive_cost S x h
  have a' := (cactive_bdd S y h).length
  have b' := (cactive_bdd S x h).length
  simp only [cchild, bind_cost, tick_cost, pure_cost, childB]
  omega

/-! ### Empirical real mean -/

omit [Fintype I] [DecidableEq I] in
/-- Instrumented `realMean`: every list word is visited, the product is evaluated factor by
factor, the real parts are added and the sum is divided by the length. -/
def crealMean {m : ℕ} (l : CTest A) (D : Fin m → Word A) : Counted ℚ := do
  tick (SizedRun.storeReads m)
  let s ← csum (fun i => do
    tick 1
    let z ← ceval (D i) l
    pure z.1) (List.finRange m)
  cdiv s m

omit [Fintype I] [DecidableEq I] in
lemma crealMean_val {m : ℕ} (l : CTest A) (D : Fin m → Word A) :
    (crealMean l D).val = realMean (erase l) D := by
  simp [crealMean, realMean, csum_val, ceval_val]

abbrev meanS (m len R : ℕ) : ℕ := ((2*R+1) * len + 1) * m + m

abbrev meanB (m len e R : ℕ) : ℕ :=
  SizedRun.storeReads m + (sumB m (1 + evalB len e R) ((2*R+1) * len) + (4 * (meanS m len R) + 5)^2)

omit [Fintype I] [DecidableEq I] in
lemma crealMean_fits {m : ℕ} {l : CTest A} (D : Fin m → Word A) {len e R : ℕ}
    (h : Bdd l len e R) : Fits (crealMean l D).val (meanS m len R) := by
  have s := csum_fits (fun i => do tick 1; let z ← ceval (D i) l; pure z.1) (List.finRange m)
    (s := (2*R+1) * len) (fun i _ => by simpa using (ceval_fits (D i) h).1)
  rw [List.length_finRange] at s
  exact s.div (Fits.natSelf m)

omit [Fintype I] [DecidableEq I] in
lemma crealMean_cost {m : ℕ} {l : CTest A} (D : Fin m → Word A) {len e R : ℕ}
    (h : Bdd l len e R) : (crealMean l D).cost ≤ meanB m len e R := by
  have s := csum_fits (fun i => do tick 1; let z ← ceval (D i) l; pure z.1) (List.finRange m)
    (s := (2*R+1) * len) (fun i _ => by simpa using (ceval_fits (D i) h).1)
  have c := csum_cost (fun i => do tick 1; let z ← ceval (D i) l; pure z.1) (List.finRange m)
    (c := 1 + evalB len e R) (s := (2*R+1) * len)
    (fun i _ => by simpa using ceval_cost (D i) h)
    (fun i _ => by simpa using (ceval_fits (D i) h).1)
  rw [List.length_finRange] at s c
  have d := opCost_le' s (Fits.natSelf m) (G := meanS m len R) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)
  simp only [crealMean, bind_cost, tick_cost, cdiv_cost]
  exact Nat.add_le_add le_rfl (Nat.add_le_add c d)

end ProductPanel
end ThresholdCounting
