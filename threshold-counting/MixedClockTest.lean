module

public import MixedClockSel
public import MixedEstimate
public import Clock2Basic

@[expose] public section

/-!
# Instrumented mixed tests

A mixed test after a path of Gram queries is stored as
* the index `root` of its root test `F0 root` (a panel test),
* the expansion of its tables: a list of signed pinned words `(s, A, w)`; table `j` of the test
  has angle `y ↦ Σ ± (F0 root).tab j (pin A w y)`,
* its rotations, explicitly (masks and turns).

A Gram query doubles the list of terms (`pin A w (pin S p y) = pin (A ∪ S) (pin A w p) y`) and
replaces every rotation by its child. `Rep` relates a stored test to the mathematical test, it
is preserved by children (`Rep.child`); the instrumented angle `cangle` equals the angle of the
represented test (`cangle_val`).
-/


namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

variable {I J M R0 : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype M]

/-- A stored mixed test. -/
structure MT (R0 I M : Type) where
  root : R0
  terms : List (Bool × Finset I × Bits I)
  rots : M → Rotation I

def sg (b : Bool) : ℚ := if b then 1 else -1

omit [Fintype I] in
lemma pin_pin (A S : Finset I) (w p y : Bits I) :
    pin A w (pin S p y) = pin (A ∪ S) (pin A w p) y := by
  funext i
  by_cases ha : i ∈ A <;> by_cases hs : i ∈ S <;> simp [pin, ha, hs]

/-- The terms after one Gram query. -/
def childTerms (S : Finset I) (p q : Bits I) (l : List (Bool × Finset I × Bits I)) :
    List (Bool × Finset I × Bits I) :=
  l.flatMap fun τ => [(τ.1, τ.2.1 ∪ S, pin τ.2.1 τ.2.2 p), (!τ.1, τ.2.1 ∪ S, pin τ.2.1 τ.2.2 q)]

/-- The stored child. -/
def tchild (t : MT R0 I M) (S : Finset I) (p q : Bits I) : MT R0 I M :=
  ⟨t.root, childTerms S p q t.terms, fun a => (t.rots a).child S p q⟩

/-- The stored root test. -/
def troot (F0 : R0 → Test I J M) (r : R0) : MT R0 I M :=
  ⟨r, [(true, ∅, fun _ => false)], (F0 r).rot⟩

/-- `t` stores the test `G`. -/
def Rep (F0 : R0 → Test I J M) (t : MT R0 I M) (G : Test I J M) : Prop :=
  (∀ j y, (G.tab j).angle y =
    (t.terms.map fun τ => sg τ.1 * ((F0 t.root).tab j).angle (pin τ.2.1 τ.2.2 y)).sum) ∧
  G.rot = t.rots

omit [Fintype I] in
lemma pin_empty' (w y : Bits I) : pin ∅ w y = y := by
  funext i; simp [pin]

omit [Fintype I] [Fintype J] [Fintype M] in
lemma Rep.root (F0 : R0 → Test I J M) (r : R0) : Rep F0 (troot F0 r) (F0 r) := by
  refine ⟨fun j y => ?_, rfl⟩
  simp [troot, sg, pin_empty']

omit [Fintype I] in
lemma sum_childTerms (F : Bits I → ℚ) (S : Finset I) (p q y : Bits I)
    (l : List (Bool × Finset I × Bits I)) :
    ((childTerms S p q l).map fun τ => sg τ.1 * F (pin τ.2.1 τ.2.2 y)).sum =
      (l.map fun τ => sg τ.1 * F (pin τ.2.1 τ.2.2 (pin S p y))).sum -
      (l.map fun τ => sg τ.1 * F (pin τ.2.1 τ.2.2 (pin S q y))).sum := by
  induction l with
  | nil => simp [childTerms]
  | cons τ l ih =>
    simp only [childTerms, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pin_pin, sg]
    cases τ.1 <;> simp <;> ring

lemma list_sum_comm {T : Type} (l : List T) (c : T → ℚ) (f : T → J → ℚ) :
    (l.map fun τ => c τ * ∑ j, f τ j).sum = ∑ j, (l.map fun τ => c τ * f τ j).sum := by
  induction l with
  | nil => simp
  | cons τ l ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]
    rw [mul_sum]

omit [Fintype I] [Fintype J] [Fintype M] in
lemma Rep.child {F0 : R0 → Test I J M} {t : MT R0 I M} {G : Test I J M} (h : Rep F0 t G)
    (S : Finset I) (p q : Bits I) : Rep F0 (tchild t S p q) (G.child ⟨S, p, q⟩) := by
  refine ⟨fun j y => ?_, ?_⟩
  · simp only [Test.child, Table.child, h.1, tchild]
    rw [sum_childTerms]
  · funext a
    simp only [Test.child, h.2, tchild]

/-! ### Instrumented operations -/

variable (io : Order I) (jo : Order J) (mo : Order M)

/-- Character of a mask: every coordinate is tested for membership in the mask (a list of at
most `n` entries, charged `n`) and the sign flipped. -/
def cchi (a : Finset I) (y : Bits I) : Counted ℤ :=
  ⟨chi a y, io.items.length * (io.items.length + 1)⟩

/-- Instrumented child: per term two pinned words and two unions (`4 n (n+1) + 2` cell
operations), per rotation a visit, an indexed fetch, a write, the two characters, the intersection and difference of masks, and two
arithmetic operations. -/
def cchild (t : MT R0 I M) (S : Finset I) (p q : Bits I) : Counted (MT R0 I M) :=
  ⟨tchild t S p q,
    mo.items.length * (mo.items.length + 2) + t.terms.length * (4 * io.items.length * (io.items.length + 1) + 2) +
    (mo.items.map fun a =>
      (cchi io ((t.rots a).mask ∩ S) p).cost + (cchi io ((t.rots a).mask ∩ S) q).cost +
      2 * io.items.length * (io.items.length + 1) +
      opCost (chi ((t.rots a).mask ∩ S) p) (chi ((t.rots a).mask ∩ S) q) +
      opCost (t.rots a).u (chi ((t.rots a).mask ∩ S) p - (chi ((t.rots a).mask ∩ S) q : ℚ))).sum⟩

/-- Instrumented angle of a stored test at a word. -/
def cangle (reval : R0 → J → Bits I → Counted ℚ) (t : MT R0 I M) (y : Bits I) : Counted ℚ := do
  let s ← csum (fun τ => do
      tick (io.items.length * (io.items.length + 1))
      let v ← csum (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items
      cmul (sg τ.1) v) t.terms
  tick (mo.items.length * mo.items.length)
  let r ← csum (fun a => do
      let c ← cchi io (t.rots a).mask y
      let h ← cdiv (t.rots a).u 2
      cmul h c) mo.items
  cadd s r

omit [Fintype I] in
lemma cangle_val {F0 : R0 → Test I J M} {reval : R0 → J → Bits I → Counted ℚ}
    (hr : ∀ r j y, (reval r j y).val = ((F0 r).tab j).angle y) {t : MT R0 I M}
    {G : Test I J M} (h : Rep F0 t G) (y : Bits I) :
    (cangle io jo mo reval t y).val = G.angle y := by
  simp only [cangle, bind_val, csum_val, cadd_val, cmul_val, cdiv_val, tick, hr,
    Order.sum_eq', Test.angle, h.1, cchi]
  congr 1
  · exact list_sum_comm _ _ _
  · rw [h.2]
    simp only [Rotation.angle]

/-! ### Bounds -/

/-- Size invariant of a stored test: at most `len` terms, every turn fits in `e` bits. -/
def MBd (t : MT R0 I M) (len e : ℕ) : Prop :=
  t.terms.length ≤ len ∧ ∀ a, Fits (t.rots a).u e

omit [Fintype I] in
lemma childTerms_length (S : Finset I) (p q : Bits I) (l : List (Bool × Finset I × Bits I)) :
    (childTerms S p q l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons τ l ih =>
    simp only [childTerms, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

omit [Fintype I] [DecidableEq I] in
lemma chi_fits (a : Finset I) (y : Bits I) : Fits ((chi a y : ℤ) : ℚ) 0 :=
  fitsInt (by rcases chi_sign a y with h | h <;> simp [h])

omit [Fintype I] [DecidableEq I] in
lemma chi_diff_fits (a : Finset I) (p q : Bits I) :
    Fits ((chi a p : ℚ) - (chi a q : ℚ)) 1 := by
  have e : ((chi a p : ℚ) - (chi a q : ℚ)) = ((chi a p - chi a q : ℤ) : ℚ) := by push_cast; ring
  rw [e]
  exact fitsInt (by rcases chi_sign a p with h | h <;> rcases chi_sign a q with g | g <;>
    simp [h, g])

omit [Fintype I] [Fintype M] in
lemma MBd.child {t : MT R0 I M} {len e : ℕ} (h : MBd t len e) (S : Finset I) (p q : Bits I) :
    MBd (tchild t S p q) (2 * len) (e + 1) := by
  refine ⟨?_, fun a => ?_⟩
  · simp only [tchild, childTerms_length]; have := h.1; omega
  · simp only [tchild, Rotation.child]
    exact (h.2 a).mul (chi_diff_fits _ p q)

abbrev chiB (n : ℕ) : ℕ := n * (n + 1)
abbrev tchildB (n nm len e : ℕ) : ℕ :=
  nm * (nm + 2) + len * (4 * n * (n + 1) + 2) + nm * (4 * chiB n + 2 * opB (e + 1))

omit [Fintype I] [Fintype M] in
lemma cchild_val (t : MT R0 I M) (S : Finset I) (p q : Bits I) :
    (cchild io mo t S p q).val = tchild t S p q := rfl

omit [Fintype I] [Fintype M] in
lemma cchild_cost {t : MT R0 I M} {len e : ℕ} (h : MBd t len e) (S : Finset I) (p q : Bits I) :
    (cchild io mo t S p q).cost ≤ tchildB io.items.length mo.items.length len e := by
  have h1 : t.terms.length * (4 * io.items.length * (io.items.length + 1) + 2) ≤
      len * (4 * io.items.length * (io.items.length + 1) + 2) := Nat.mul_le_mul_right _ h.1
  have h2 := List.sum_map_le_mul mo.items (fun a =>
      (cchi io ((t.rots a).mask ∩ S) p).cost + (cchi io ((t.rots a).mask ∩ S) q).cost +
      2 * io.items.length * (io.items.length + 1) +
      opCost (chi ((t.rots a).mask ∩ S) p) (chi ((t.rots a).mask ∩ S) q) +
      opCost (t.rots a).u (chi ((t.rots a).mask ∩ S) p - (chi ((t.rots a).mask ∩ S) q : ℚ)))
    (c := 4 * chiB io.items.length + 2 * opB (e + 1)) (fun a _ => by
      have c1 := opCost_fits ((chi_fits ((t.rots a).mask ∩ S) p).mono (Nat.zero_le (e+1)))
        ((chi_fits ((t.rots a).mask ∩ S) q).mono (Nat.zero_le (e+1)))
      have c2 := opCost_fits ((h.2 a).mono (by omega : e ≤ e + 1))
        ((chi_diff_fits ((t.rots a).mask ∩ S) p q).mono (by omega : 1 ≤ e + 1))
      simp only [cchi, chiB]
      have : 2 * io.items.length * (io.items.length + 1) =
          2 * (io.items.length * (io.items.length + 1)) := by ring
      omega)
  simp only [cchild, tchildB]
  omega

abbrev tangV (nj e0 : ℕ) : ℕ := (e0 + 1) * nj
abbrev tangS (nj nm len e e0 : ℕ) : ℕ := (tangV nj e0 + 1) * len + (e + 2) * nm + 1
abbrev tangB (n nj nm len e c0 e0 : ℕ) : ℕ :=
  sumB len (chiB n + sumB nj c0 e0 + opB (tangV nj e0)) (tangV nj e0) +
    nm * nm + sumB nm (chiB n + 2 * opB (e + 1)) (e + 1) + opB (tangS nj nm len e e0)

section angle
variable {reval : R0 → J → Bits I → Counted ℚ} {c0 e0 : ℕ}

lemma sg_fits (b : Bool) : Fits (sg b) 0 := by
  cases b
  · simpa [sg] using Fits.one.neg
  · simpa [sg] using Fits.one

omit [Fintype I] [Fintype J] [Fintype M] in
lemma cangle_spec (hc : ∀ r j y, (reval r j y).cost ≤ c0) (hf : ∀ r j y, Fits (reval r j y).val e0)
    {t : MT R0 I M} {len e : ℕ} (h : MBd t len e) (y : Bits I) :
    (cangle io jo mo reval t y).cost ≤
      tangB io.items.length jo.items.length mo.items.length len e c0 e0 ∧
    Fits (cangle io jo mo reval t y).val (tangS jo.items.length mo.items.length len e e0) := by
  set n := io.items.length with hn
  set nj := jo.items.length
  set nm := mo.items.length with hnm
  have inner := fun (τ : Bool × Finset I × Bits I) =>
    csum_fits' (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items (L := nj) le_rfl
      (fun j _ => hf _ _ _)
  have innerc := fun (τ : Bool × Finset I × Bits I) =>
    csum_cost' (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items (L := nj) le_rfl
      (fun j _ => hc _ _ _) (fun j _ => hf _ _ _)
  let tf := fun τ : Bool × Finset I × Bits I => (do
      tick (n * (n + 1))
      let v ← csum (fun j => reval t.root j (pin τ.2.1 τ.2.2 y)) jo.items
      cmul (sg τ.1) v : Counted ℚ)
  have tfits : ∀ τ, Fits (tf τ).val (tangV nj e0) := fun τ => by
    have := (sg_fits τ.1).mul (inner τ)
    simpa [tf] using this
  have tcost : ∀ τ, (tf τ).cost ≤ chiB n + sumB nj c0 e0 + opB (tangV nj e0) := fun τ => by
    have a := innerc τ
    have b := opCost_fits ((sg_fits τ.1).mono (Nat.zero_le _)) (inner τ)
    simp only [tf, bind_cost, tick_cost, cmul_cost, chiB, tangV] at b ⊢
    omega
  have sfits := csum_fits' tf t.terms h.1 (fun τ _ => tfits τ)
  have scost := csum_cost' tf t.terms h.1 (fun τ _ => tcost τ) (fun τ _ => tfits τ)
  let rf := fun a : M => (do
      let c ← cchi io (t.rots a).mask y
      let hh ← cdiv (t.rots a).u 2
      cmul hh c : Counted ℚ)
  have rfits : ∀ a, Fits (rf a).val (e + 1) := fun a => by
    have := ((h.2 a).div Fits.two).mul (chi_fits (t.rots a).mask y)
    simpa [rf, cchi] using this
  have rcost : ∀ a, (rf a).cost ≤ chiB n + 2 * opB (e + 1) := fun a => by
    have c1 := opCost_fits ((h.2 a).mono (by omega : e ≤ e + 1)) (Fits.two.mono (by omega : 1 ≤ e + 1))
    have c2 := opCost_fits ((h.2 a).div Fits.two)
      ((chi_fits (t.rots a).mask y).mono (Nat.zero_le (e + 1)))
    simp only [rf, cchi, bind_cost, cdiv_cost, cmul_cost, cdiv_val, chiB, ← hn] at c2 ⊢
    omega
  have rfits' := csum_fits' rf mo.items (L := nm) le_rfl (fun a _ => rfits a)
  have rcost' := csum_cost' rf mo.items (L := nm) le_rfl (fun a _ => rcost a) (fun a _ => rfits a)
  have af := sfits.add rfits'
  have ac := opCost_fits (sfits.mono (by unfold tangS; omega : (tangV nj e0 + 1) * len ≤
      tangS nj nm len e e0))
    (rfits'.mono (by have e2 : (e + 1 + 1) * nm = (e+2)*nm := by ring
                     unfold tangS; omega : (e + 1 + 1) * nm ≤ tangS nj nm len e e0))
  constructor
  · simp only [cangle, bind_cost, tick_cost, cadd_cost, tangB, ← hn, ← hnm]
    have := Nat.add_le_add (Nat.add_le_add scost rcost') ac
    simp only [tf, rf] at this
    omega
  · simp only [cangle, bind_val, cadd_val]
    exact af.mono (le_of_eq (by unfold tangS; ring))

end angle

end ThresholdCounting.Mixed
