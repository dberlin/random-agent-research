module

public import Clock2Corollary
public import GaussianClear
public import ClockFeed

@[expose] public section

/-! Theorem 2, bit time: an instrumented twin `cestimate` of `Normal.estimate` (the Gaussian
algorithm whose error is `Normal.estimate_spec`). Every step is an instrumented computation:
the tolerance and the radius, the midpoints and the rational weights of the grid (every
arithmetic operation charged on its actual operands, powers by repeated multiplication), the
normalisation, the tabulation of every monomial on its grid coordinates, Theorem 1's
`ctables`, and the final frequency count. -/
namespace ThresholdCounting
open Counted Finset ProductPanel

/-- Power by repeated multiplication. -/
def cpowQ (x : ℚ) : ℕ → Counted ℚ
  | 0 => pure 1
  | n+1 => do
    let r ← cpowQ x n
    cmul r x

@[simp] lemma cpowQ_val (x : ℚ) (n : ℕ) : (cpowQ x n).val = x ^ n := by
  induction n with
  | zero => simp [cpowQ]
  | succ n ih => simp [cpowQ, ih, pow_succ]

/-- Sum of a list of rationals (right fold), each addition charged. -/
def csumQ : List ℚ → Counted ℚ
  | [] => pure 0
  | x :: xs => do
    let s ← csumQ xs
    cadd x s

@[simp] lemma csumQ_val (l : List ℚ) : (csumQ l).val = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [csumQ, ih]

lemma opB_mono {a b : ℕ} (h : a ≤ b) : opB a ≤ opB b := by
  unfold opB; exact Nat.pow_le_pow_left (by omega) 2

lemma cpowQ_cost {x : ℚ} {s : ℕ} (hx : Fits x s) {N : ℕ} (n : ℕ) (hn : n ≤ N) :
    (cpowQ x n).cost ≤ n * opB (s * N) := by
  induction n with
  | zero => simp [cpowQ]
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : opCost (x ^ n) x ≤ opB (s * N) :=
      opCost_le' (hx.pow n) hx (Nat.mul_le_mul_left _ (by omega))
        (by nlinarith)
    simp only [cpowQ, bind_cost, cmul_cost, cpowQ_val]
    rw [Nat.succ_mul]; omega

lemma csumQ_fits (l : List ℚ) {s : ℕ} (hs : ∀ x ∈ l, Fits x s) :
    Fits (csumQ l).val ((s+1) * l.length) := by
  induction l with
  | nil => simpa [csumQ] using Fits.zero
  | cons x xs ih =>
    have h := (hs x (by simp)).add (ih fun y hy => hs y (List.mem_cons_of_mem _ hy))
    simp only [csumQ, bind_val, cadd_val, List.length_cons]
    exact h.mono (by rw [Nat.mul_succ]; omega)

lemma csumQ_cost (l : List ℚ) {s : ℕ} (hs : ∀ x ∈ l, Fits x s) :
    (csumQ l).cost ≤ l.length * opB ((s+1) * l.length) := by
  induction l with
  | nil => simp [csumQ]
  | cons x xs ih =>
    have h2 := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have h3 := opCost_le' (hs x (by simp))
      (csumQ_fits xs fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (G := (s+1) * (xs.length + 1)) (by nlinarith) (by nlinarith)
    have h4 : opB ((s+1) * xs.length) ≤ opB ((s+1) * (xs.length + 1)) :=
      opB_mono (Nat.mul_le_mul_left _ (by omega))
    have h5 : xs.length * opB ((s+1) * xs.length) ≤ xs.length * opB ((s+1) * (xs.length + 1)) :=
      Nat.mul_le_mul_left _ h4
    have h3' : opCost x (csumQ xs).val ≤ opB ((s+1) * (xs.length + 1)) := h3
    simp only [csumQ, bind_cost, cadd_cost, List.length_cons]
    rw [Nat.succ_mul xs.length]; omega

namespace Normal

/-- The tolerance `ε / (64 max(1, v k d))`. -/
def ctol (v k d : ℕ) (ε : ℚ) : Counted ℚ := do
  let vk ← nmulc v k
  let vkd ← nmulc vk d
  let M ← nmaxc 1 vkd
  let q ← cmul 64 (M : ℚ)
  cdiv ε q

lemma ctol_val (v k d : ℕ) (ε : ℚ) : (ctol v k d ε).val = Grid.tolerance v k d ε := by
  simp [ctol, Grid.tolerance]

/-- The radius `⌈4/η⌉`. -/
def cradius (η : ℚ) : Counted ℕ := do
  let t ← cdiv 4 η
  cceil t

lemma cradius_val (η : ℚ) : (cradius η).val = radius η := by
  simp [cradius, radius, cceil_val]

/-- One midpoint `-A + (2j+1) A / m`, with `m` the computed number of cells. -/
def cmid (A m : ℕ) (j : ℕ) : Counted ℚ := do
  let t1 ← cmul 2 (j : ℚ)
  let t2 ← cadd t1 1
  let t3 ← cmul t2 (A : ℚ)
  let t4 ← cdiv t3 (m : ℚ)
  let t5 ← cneg (A : ℚ)
  cadd t5 t4

lemma cmid_val (A : ℕ) (j : Fin (cells A)) : (cmid A (cells A) j.val).val = midpoint A j := by
  simp [cmid, midpoint]

/-- The weight `(1 + x^2/2/(2p))⁻¹ ^ (2p)`, with `2p` computed. -/
def capprox (p : ℕ) (x : ℚ) : Counted ℚ := do
  let x2 ← cmul x x
  let y ← cdiv x2 2
  let t ← cmul 2 (p : ℚ)
  let y2 ← cdiv y t
  let u ← cadd 1 y2
  let b ← cinv u
  let e ← nmulc 2 p
  cpowQ b e

lemma capprox_val (p : ℕ) (x : ℚ) : (capprox p x).val = approx p x := by
  simp [capprox, approx, pow_two]

/-- Mesh size and power parameter, sharing the computed square. -/
def cmesh (A : ℕ) : Counted (ℕ × ℕ) := do
  let A2 ← nmulc A A
  let A3 ← nmulc A2 A
  let m ← nmulc 16 A3
  let p ← nmulc 16 A2
  pure (m, p)

lemma cmesh_val (A : ℕ) : (cmesh A).val = (cells A, 16 * A ^ 2) := by
  simp only [cmesh, bind_val, pure_val, nmulc_val, cells]
  congr 1 <;> ring

def meshOrder (m : ℕ) : Order (Fin m) :=
  ⟨List.finRange m, List.nodup_finRange m, List.mem_finRange⟩

def crawPoint (A m p : ℕ) (j : Fin m) : Counted (ℚ × ℚ) := do
  let x ← cmid A m j.val
  let w ← capprox p x
  pure (x, w)

/-- Store each midpoint with its weight. The range is created once. The projection
for summation and the normalisation each read the raw array at every index. -/
def cpoints (A m p : ℕ) : Counted (Fin m → ℚ × ℚ) := do
  tick m
  let js := (meshOrder m).items
  let raw ← Clear.build (fun _ => (0, 0)) (crawPoint A m p) js
  tick (m * (m + 2))
  let z ← csumQ (js.map fun j => (raw j).2)
  Clear.build (fun _ => (0, 0)) (fun j => do
    tick m
    let pair := raw j
    let w ← cdiv pair.2 z
    pure (pair.1, w)) js

def cweights (A : ℕ) : Counted (Fin (cells A) → ℚ × ℚ) :=
  feed (fun s : ℕ × ℕ => Fin s.1 → ℚ × ℚ) (cmesh A) (cmesh_val A)
    (fun s => cpoints A s.1 s.2)

lemma crawPoint_val (A : ℕ) (j : Fin (cells A)) :
    (crawPoint A (cells A) (16 * A ^ 2) j).val = (midpoint A j, rawWeight A j) := by
  simp only [crawPoint, bind_val, pure_val, cmid_val, capprox_val, rawWeight]

lemma cweights_val {A : ℕ} (hA : 0 < A) :
    (cweights A).val = fun j => ((grid hA).point j, (grid hA).weight j) := by
  have hz : ((meshOrder (cells A)).items.map fun j => rawWeight A j).sum = ∑ j, rawWeight A j :=
    (Fin.sum_univ_def _).symm
  simp only [cweights, feed_val, cpoints, bind_val, pure_val, Clear.build_val,
    crawPoint_val, csumQ_val, cdiv_val, hz]
  rfl

/-- Tabulation of one monomial on its grid coordinates: the row enumeration, and for every row
the product of the powers of the coordinates (each coordinate located by a membership test in
the scope and read), times the coefficient. -/
def cmonoEntry {n : ℕ} [DecidableEq I] (pts : Fin n → ℚ) (mo : Monomial I)
    (x : ∀ _i : Grid.used mo.powers, Fin n) : Counted ℚ := do
  let pr ← cprodQ (fun p : I × ℕ => do
    tick ((Grid.used mo.powers).card + 1 + n)
    cpowQ (if hi : p.1 ∈ Grid.used mo.powers then pts (x ⟨p.1, hi⟩) else 0) p.2) mo.powers
  cmul mo.coeff pr

lemma cmonoEntry_val {n d : ℕ} [DecidableEq I] (g : Grid n) (mo : Monomial I) (hd : mo.degree ≤ d)
    (x : ∀ _i : Grid.used mo.powers, Fin n) :
    (cmonoEntry g.point mo x).val = (g.monomial mo hd).entry x := by
  simp only [cmonoEntry, bind_val, cprodQ_val, tick, cmul_val, cpowQ_val]
  rfl

def cmonoTable {n d : ℕ} [DecidableEq I] (g : Grid n) (io : Order I) (mo : Monomial I)
    (hd : mo.degree ≤ d) : Counted (RationalTable (fun _ : I => Fin n) d) := do
  tick (mo.powers.length * (mo.powers.length + 1))
  let rows ← crowList io.items.length (fun _ => Roster.indices g.size_pos) io (Grid.used mo.powers)
  let entry ← Clear.build (fun _ => 0) (cmonoEntry g.point mo) rows
  pure ⟨Grid.used mo.powers, (Grid.used_le _).trans hd, entry⟩

lemma cmonoTable_val {n d : ℕ} [DecidableEq I] (g : Grid n) (io : Order I) (mo : Monomial I)
    (hd : mo.degree ≤ d) : (cmonoTable g io mo hd).val = g.monomial mo hd := by
  simp only [cmonoTable, bind_val, pure_val, crowList_val, Clear.build_val, cmonoEntry_val g mo hd]
  rfl

/-! ### Costs of the grid construction -/

/-- Operand size of the tolerance computation. -/
abbrev tolG (v k d : ℕ) (ε : ℚ) : ℕ := scalarBits ε + v * k * d + v * k + v + k + d + 8

lemma ctol_cost (v k d : ℕ) (ε : ℚ) : (ctol v k d ε).cost ≤ 5 * opB (2 * tolG v k d ε) := by
  set G := tolG v k d ε with hGdef
  have hG : scalarBits ε + v * k * d + v * k + v + k + d + 8 = G := rfl
  have hv : v ≤ 2 ^ (2 * G) := (le_two_pow_self v).trans (pow_le_pow_of (by omega))
  have hk : k ≤ 2 ^ (2 * G) := (le_two_pow_self k).trans (pow_le_pow_of (by omega))
  have hd : d ≤ 2 ^ (2 * G) := (le_two_pow_self d).trans (pow_le_pow_of (by omega))
  have hvk : v * k ≤ 2 ^ (2 * G) := (le_two_pow_self _).trans (pow_le_pow_of (by omega))
  have hvkd : v * k * d ≤ 2 ^ (2 * G) := (le_two_pow_self _).trans (pow_le_pow_of (by omega))
  have h1 : (1 : ℕ) ≤ 2 ^ (2 * G) := Nat.one_le_two_pow
  have c1 := opCost_nat hv hk
  have c2 := opCost_nat hvk hd
  have c3 := opCost_nat h1 hvkd
  have fM : Fits ((max 1 (v * k * d) : ℕ) : ℚ) G := Fits.natLe (by omega)
  have f64 : Fits (64 : ℚ) 6 := by simpa using Fits.nat (k := 64) (n := 6) (by decide)
  have c4 : opCost 64 ((max 1 (v * k * d) : ℕ) : ℚ) ≤ opB (2 * G) :=
    opCost_le' f64 fM (by omega) (by omega)
  have c5 : opCost ε (64 * ((max 1 (v * k * d) : ℕ) : ℚ)) ≤ opB (2 * G) :=
    opCost_le' (Fits.ofBits le_rfl) (f64.mul fM) (by omega) (by omega)
  simp only [ctol, bind_cost, nmulc_cost, nmaxc_cost, cmul_cost, cdiv_cost, nmulc_val, nmaxc_val,
    cmul_val]
  omega

lemma half_cost_tol (v k d : ℕ) (ε : ℚ) : opCost ε 2 ≤ opB (2 * tolG v k d ε) := by
  unfold tolG
  exact opCost_le' (Fits.ofBits le_rfl) Fits.two (by omega) (by omega)

lemma fits_tol (v k d : ℕ) (ε : ℚ) : Fits (Grid.tolerance v k d ε) (2 * tolG v k d ε) := by
  have hG : scalarBits ε + v * k * d + v * k + v + k + d + 8 = tolG v k d ε := rfl
  have fM : Fits ((max 1 (v * k * d) : ℕ) : ℚ) (tolG v k d ε) := Fits.natLe (by omega)
  have f64 : Fits (64 : ℚ) 6 := by simpa using Fits.nat (k := 64) (n := 6) (by decide)
  exact ((Fits.ofBits le_rfl).div (f64.mul fM)).mono (by omega)

lemma cradius_cost {η : ℚ} {G : ℕ} (hη : Fits η G) :
    (cradius η).cost ≤ opB (G + 2) + (8 * (G + 2) + 13) ^ 2 := by
  have f4 : Fits (4 : ℚ) 2 := by simpa using Fits.nat (k := 4) (n := 2) (by decide)
  have c1 : opCost 4 η ≤ opB (G + 2) := opCost_le' f4 hη (by omega) (by omega)
  have c2 := cceil_cost_le ((f4.div hη).mono (show 2 + G ≤ G + 2 by omega))
  simp only [cradius, bind_cost, cdiv_cost, cdiv_val] at c2 ⊢
  omega

lemma radius_le_bound {v k d : ℕ} (he : 0 < ε) :
    radius (Grid.tolerance v k d ε) ≤ 256 * max 1 (v * k * d) * ⌈ε⁻¹⌉₊ := by
  unfold radius Grid.tolerance
  rw [Nat.ceil_le]
  have hM : (0 : ℚ) < ((max 1 (v * k * d) : ℕ) : ℚ) := by positivity
  have hE : ε⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℚ) := Nat.le_ceil _
  have e : 4 / (ε / (64 * ((max 1 (v * k * d) : ℕ) : ℚ))) =
      256 * ((max 1 (v * k * d) : ℕ) : ℚ) * ε⁻¹ := by
    field_simp; ring
  rw [e]; push_cast
  gcongr

/-- Sizes in the weight computation, as functions of the radius `A`. -/
abbrev mS (A : ℕ) : ℕ := 16 * A^3
abbrev pS (A : ℕ) : ℕ := 16 * A^2
abbrev midS (A : ℕ) : ℕ := 2 * mS A + 2 * A + 3
abbrev uS (A : ℕ) : ℕ := 2 * midS A + pS A + 3
abbrev rawS (A : ℕ) : ℕ := uS A * (2 * pS A)
abbrev sumS (A : ℕ) : ℕ := (rawS A + 1) * mS A
abbrev wS (A : ℕ) : ℕ := rawS A + sumS A

lemma fits_mid (A : ℕ) (j : ℕ) (hj : j ≤ mS A) :
    Fits (-(A : ℚ) + (2 * (j : ℚ) + 1) * A / (mS A : ℕ)) (midS A) := by
  have e : midS A = 2 * mS A + 2 * A + 3 := rfl
  have fA : Fits (A : ℚ) A := Fits.natSelf A
  have fj : Fits (j : ℚ) (mS A) := Fits.natLe hj
  have fm : Fits ((mS A : ℕ) : ℚ) (mS A) := Fits.natSelf _
  exact (fA.neg.add (((Fits.two.mul fj).add Fits.one).mul fA |>.div fm)).mono (by omega)

lemma cmid_cost (A : ℕ) (j : ℕ) (hj : j ≤ mS A) : (cmid A (mS A) j).cost ≤ 6 * opB (midS A) := by
  have e : midS A = 2 * mS A + 2 * A + 3 := rfl
  have fA : Fits (A : ℚ) A := Fits.natSelf A
  have fj : Fits (j : ℚ) (mS A) := Fits.natLe hj
  have fm : Fits ((mS A : ℕ) : ℚ) (mS A) := Fits.natSelf _
  have f1 := Fits.two.mul fj
  have f2 := f1.add Fits.one
  have f3 := f2.mul fA
  have f4 := f3.div fm
  have c1 : opCost 2 (j : ℚ) ≤ opB (midS A) := opCost_le' Fits.two fj (by omega) (by omega)
  have c2 : opCost (2 * (j : ℚ)) 1 ≤ opB (midS A) := opCost_le' f1 Fits.one (by omega) (by omega)
  have c3 : opCost (2 * (j : ℚ) + 1) A ≤ opB (midS A) := opCost_le' f2 fA (by omega) (by omega)
  have c4 : opCost ((2 * (j : ℚ) + 1) * A) ((mS A : ℕ) : ℚ) ≤ opB (midS A) :=
    opCost_le' f3 fm (by omega) (by omega)
  have c5 : opCost (A : ℚ) 0 ≤ opB (midS A) := opCost_le' fA (Fits.zero (n := 0)) (by omega) (by omega)
  have c6 : opCost (-(A : ℚ)) ((2 * (j : ℚ) + 1) * A / ((mS A : ℕ) : ℚ)) ≤ opB (midS A) :=
    opCost_le' fA.neg f4 (by omega) (by omega)
  simp only [cmid, bind_cost, cmul_cost, cadd_cost, cdiv_cost, cneg_cost, cmul_val, cadd_val,
    cdiv_val, cneg_val]
  omega

lemma fits_approx_base (A : ℕ) {x : ℚ} (hx : Fits x (midS A)) :
    Fits (1 + x * x / 2 / (2 * ((pS A : ℕ) : ℚ)))⁻¹ (uS A) := by
  have e : uS A = 2 * midS A + pS A + 3 := rfl
  have fp : Fits ((pS A : ℕ) : ℚ) (pS A) := Fits.natSelf _
  exact (Fits.one.add (((hx.mul hx).div Fits.two).div (Fits.two.mul fp))).inv.mono (by omega)

lemma capprox_cost (A : ℕ) (hA : 1 ≤ A) {x : ℚ} (hx : Fits x (midS A)) :
    (capprox (pS A) x).cost ≤ 7 * opB (rawS A) + 2 * pS A * opB (rawS A) := by
  have fp : Fits ((pS A : ℕ) : ℚ) (pS A) := Fits.natSelf _
  have hp1 : 1 ≤ pS A := by unfold pS; nlinarith
  have e1 : uS A = 2 * midS A + pS A + 3 := rfl
  have e2 : rawS A = uS A * (2 * pS A) := rfl
  have hU : uS A ≤ rawS A := by rw [e2]; exact Nat.le_mul_of_pos_right _ (by omega)
  have f1 := hx.mul hx
  have f2 := f1.div Fits.two
  have f3 := Fits.two.mul fp
  have f4 := f2.div f3
  have f5 := Fits.one.add f4
  have c1 : opCost x x ≤ opB (rawS A) := opCost_le' hx hx (by omega) (by omega)
  have c2 : opCost (x * x) 2 ≤ opB (rawS A) := opCost_le' f1 Fits.two (by omega) (by omega)
  have c3 : opCost 2 ((pS A : ℕ) : ℚ) ≤ opB (rawS A) := opCost_le' Fits.two fp (by omega) (by omega)
  have c4 : opCost (x * x / 2) (2 * ((pS A : ℕ) : ℚ)) ≤ opB (rawS A) :=
    opCost_le' f2 f3 (by omega) (by omega)
  have c5 : opCost 1 (x * x / 2 / (2 * ((pS A : ℕ) : ℚ))) ≤ opB (rawS A) :=
    opCost_le' Fits.one f4 (by omega) (by omega)
  have c6 : opCost 1 (1 + x * x / 2 / (2 * ((pS A : ℕ) : ℚ))) ≤ opB (rawS A) :=
    opCost_le' Fits.one f5 (by omega) (by omega)
  have c7 : opCost (2 : ℕ) (pS A) ≤ opB (rawS A) :=
    opCost_nat ((by decide : (2:ℕ) ≤ 2^1).trans (pow_le_pow_of (by omega)))
      ((le_two_pow_self _).trans (pow_le_pow_of (by omega)))
  have c8 := cpowQ_cost (fits_approx_base A hx) (N := 2 * pS A) (2 * pS A) le_rfl
  rw [← e2] at c8
  simp only [capprox, bind_cost, cmul_cost, cdiv_cost, cadd_cost, cinv_cost, nmulc_cost,
    cmul_val, cdiv_val, cadd_val, cinv_val, nmulc_val] at c8 ⊢
  push_cast at c3 c4 c5 c6 c8 ⊢
  omega

lemma fits_rawWeight (A : ℕ) (j : Fin (cells A)) : Fits (rawWeight A j) (rawS A) := by
  have hm : midpoint A j = -(A : ℚ) + (2 * ((j.val : ℕ) : ℚ) + 1) * A / (mS A : ℕ) := by
    simp [midpoint, cells]
  have hx : Fits (midpoint A j) (midS A) := by
    rw [hm]; exact fits_mid A j.val (j.isLt.le : j.val ≤ mS A)
  have e : rawWeight A j = (1 + midpoint A j * midpoint A j / 2 / (2 * ((pS A : ℕ) : ℚ)))⁻¹ ^
      (2 * pS A) := by
    simp [rawWeight, approx, pow_two, pS]
  rw [e]; exact (fits_approx_base A hx).pow _

lemma fits_weight {A : ℕ} (hA : 0 < A) (j : Fin (cells A)) : Fits ((grid hA).weight j) (wS A) := by
  have hs : Fits (∑ j, rawWeight A j) (sumS A) := by
    have := Fits.sum Finset.univ (fun j => rawWeight A j) (fits_rawWeight A)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  exact (fits_rawWeight A j).div hs

abbrev rawPointB (A : ℕ) : ℕ :=
  6 * opB (midS A) + (7 * opB (rawS A) + 2 * pS A * opB (rawS A))

abbrev weightsB (A : ℕ) : ℕ :=
  4 * opB (mS A) + (mS A + (mS A * (rawPointB A + 2) + (mS A * (mS A + 2) +
    (mS A * opB (sumS A) + mS A * (mS A + opB (wS A) + 2)))))

lemma cmesh_cost (A : ℕ) (hA : 1 ≤ A) : (cmesh A).cost ≤ 4 * opB (mS A) := by
  have hA3 : A ≤ A * A * A := by nlinarith
  have hA2 : A * A ≤ A * A * A := by nlinarith
  have b1 : A ≤ 2 ^ mS A := (le_two_pow_self _).trans (pow_le_pow_of (by unfold mS; nlinarith))
  have b2 : A * A ≤ 2 ^ mS A := (le_two_pow_self _).trans (pow_le_pow_of (by unfold mS; nlinarith))
  have b3 : A * A * A ≤ 2 ^ mS A := (le_two_pow_self _).trans (pow_le_pow_of (by unfold mS; nlinarith))
  have b16 : (16 : ℕ) ≤ 2 ^ mS A :=
    (by decide : (16:ℕ) ≤ 2^4).trans (pow_le_pow_of (by unfold mS; nlinarith))
  have c1 := opCost_nat b1 b1
  have c2 := opCost_nat b2 b1
  have c3 := opCost_nat b16 b3
  have c4 := opCost_nat b16 b2
  simp only [cmesh, bind_cost, pure_cost, nmulc_cost, nmulc_val]
  omega

lemma crawPoint_cost (A : ℕ) (hA : 1 ≤ A) (j : Fin (cells A)) :
    (crawPoint A (cells A) (16 * A ^ 2) j).cost ≤ rawPointB A := by
  have hj : j.val ≤ mS A := j.isLt.le
  have h1 := cmid_cost A j.val hj
  have hx : Fits (cmid A (mS A) j.val).val (midS A) := by
    simp only [cmid, bind_val, cmul_val, cadd_val, cdiv_val, cneg_val]
    exact fits_mid A j.val hj
  simp only [crawPoint, bind_cost, pure_cost, add_zero]
  exact Nat.add_le_add h1 (capprox_cost A hA hx)

lemma cweights_cost (A : ℕ) (hA : 1 ≤ A) : (cweights A).cost ≤ weightsB A := by
  let js := (meshOrder (cells A)).items
  have hlen : js.length = mS A := List.length_finRange
  let raws := js.map fun j => rawWeight A j
  have hR : ∀ x ∈ raws, Fits x (rawS A) := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact fits_rawWeight A j
  have hraw : raws.length = mS A := (List.length_map ..).trans hlen
  have c1 := Clear.build_cost (fun _ => ((0, 0) : ℚ × ℚ)) _ js (crawPoint_cost A hA)
  rw [hlen] at c1
  have c2 := csumQ_cost raws hR
  have fz := csumQ_fits raws hR
  rw [hraw] at c2 fz
  simp only [cweights, feed_cost, cpoints, bind_cost, tick_cost, Clear.build_val, crawPoint_val]
  refine Nat.add_le_add (cmesh_cost A hA) (Nat.add_le_add le_rfl (Nat.add_le_add c1
    (Nat.add_le_add le_rfl (Nat.add_le_add c2 ?_))))
  refine (Clear.build_cost _ _ js (c := mS A + opB (wS A)) fun j => ?_).trans (by rw [hlen])
  simp only [bind_cost, tick_cost, cdiv_cost, pure_cost, add_zero]
  exact Nat.add_le_add le_rfl (opCost_le' (fits_rawWeight A j) fz (Nat.le_add_right _ _)
    (Nat.le_add_left _ _))

/-! ### Costs of the tabulation -/

abbrev entryB (n S d len sc : ℕ) : ℕ :=
  len * ((d + 1 + n) + d * opB (S * d) + opB ((S * d + 1) * len)) + opB (sc + (S * d + 1) * len)

lemma degree_le_of_mem {mo : Monomial I} {p : I × ℕ} (hp : p ∈ mo.powers) : p.2 ≤ mo.degree := by
  unfold Monomial.degree
  exact List.le_sum_of_mem (List.mem_map_of_mem hp)

lemma cmonoEntry_fits_cost {n : ℕ} [DecidableEq I] (pts : Fin n → ℚ) (mo : Monomial I)
    (x : ∀ _i : Grid.used mo.powers, Fin n) {S d len sc : ℕ} (hpt : ∀ j, Fits (pts j) S)
    (hd : mo.degree ≤ d) (hsc : scalarBits mo.coeff ≤ sc) (hlen : mo.powers.length ≤ len) :
    Fits (cmonoEntry pts mo x).val (sc + (S * d + 1) * len) ∧
    (cmonoEntry pts mo x).cost ≤ entryB n S d len sc := by
  let F : I × ℕ → Counted ℚ := fun p => do
    tick ((Grid.used mo.powers).card + 1 + n)
    cpowQ (if hi : p.1 ∈ Grid.used mo.powers then pts (x ⟨p.1, hi⟩) else 0) p.2
  have hz : ∀ p : I × ℕ, Fits (if hi : p.1 ∈ Grid.used mo.powers then pts (x ⟨p.1, hi⟩) else 0) S :=
    fun p => by split; exact hpt _; exact Fits.zero
  have hcard : (Grid.used mo.powers).card ≤ d := (Grid.used_le _).trans hd
  have hF : ∀ p ∈ mo.powers, Fits (F p).val (S * d) := fun p hp => by
    simp only [F, bind_val, tick, cpowQ_val]
    exact ((hz p).pow p.2).mono (Nat.mul_le_mul_left _ ((degree_le_of_mem hp).trans hd))
  have hFc : ∀ p ∈ mo.powers, (F p).cost ≤ (d + 1 + n) + d * opB (S * d) := fun p hp => by
    have he := (degree_le_of_mem hp).trans hd
    have := cpowQ_cost (hz p) (N := d) p.2 he
    have h2 : p.2 * opB (S * d) ≤ d * opB (S * d) := Nat.mul_le_mul_right _ he
    simp only [F, bind_cost, tick_cost]
    omega
  have fP := cprodQ_fits F mo.powers hF
  have cP := cprodQ_cost F mo.powers hFc hF
  have fP' : Fits (cprodQ F mo.powers).val ((S * d + 1) * len) :=
    fP.mono (Nat.mul_le_mul_left _ hlen)
  have cP' : (cprodQ F mo.powers).cost ≤
      len * ((d + 1 + n) + d * opB (S * d) + opB ((S * d + 1) * len)) :=
    cP.trans (Nat.mul_le_mul hlen (Nat.add_le_add_left (opB_mono (Nat.mul_le_mul_left _ hlen)) _))
  have c2 : opCost mo.coeff (cprodQ F mo.powers).val ≤ opB (sc + (S * d + 1) * len) :=
    opCost_le' (Fits.ofBits hsc) fP' (by omega) (by omega)
  constructor
  · exact (Fits.ofBits hsc).mul fP'
  · change (cprodQ F mo.powers).cost + opCost mo.coeff (cprodQ F mo.powers).val ≤ _
    unfold entryB; omega

lemma rowOrder_indices_length {n : ℕ} [DecidableEq I] (hn : 0 < n) (io : Order I) (s : Finset I)
    {d : ℕ} (hs : s.card ≤ d) :
    (rowOrder (fun _ => Roster.indices hn) io s).items.length ≤ n ^ d := by
  rw [(rowOrder _ io s).length, Fintype.card_pi]
  simp only [Fintype.card_fin, prod_const, card_univ, Fintype.card_coe]
  exact Nat.pow_le_pow_right hn hs

abbrev tableB' (v W n S d sc len : ℕ) : ℕ :=
  len * (len + 1) + (v * (d + 2) + (v + 1) * (W * (v + 6)) + W * (d + 2) +
    W * (entryB n S d len sc + 2))

abbrev tableB (v n S d sc len : ℕ) : ℕ := tableB' v (n ^ d) n S d sc len

lemma cmonoTable_cost {n : ℕ} [DecidableEq I] (g : Grid n) (io : Order I) (mo : Monomial I)
    {S d len sc : ℕ} (hpt : ∀ j, Fits (g.point j) S) (hd : mo.degree ≤ d)
    (hsc : scalarBits mo.coeff ≤ sc) (hlen : mo.powers.length ≤ len) :
    (cmonoTable g io mo hd).cost ≤ tableB io.items.length n S d sc len := by
  have hcard : (Grid.used mo.powers).card ≤ d := (Grid.used_le _).trans hd
  have hR := rowOrder_indices_length g.size_pos io (Grid.used mo.powers) hcard
  have c1 := crowList_cost io.items.length (fun _ => Roster.indices g.size_pos) io
    (Grid.used mo.powers)
  have c2 := Clear.build_cost (fun _ => 0) (cmonoEntry g.point mo)
    (crowList io.items.length (fun _ => Roster.indices g.size_pos) io (Grid.used mo.powers)).val
    (fun x => (cmonoEntry_fits_cost g.point mo x hpt hd hsc hlen).2)
  rw [crowList_val] at c2
  set R := (rowOrder (fun _ => Roster.indices g.size_pos) io (Grid.used mo.powers)).items.length
  have e1 : io.items.length * ((Grid.used mo.powers).card + 2) ≤ io.items.length * (d + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : (io.items.length + 1) * (R * (io.items.length + 6)) ≤
      (io.items.length + 1) * (n ^ d * (io.items.length + 6)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR)
  have e3 : R * ((Grid.used mo.powers).card + 2) ≤ n ^ d * (d + 2) := Nat.mul_le_mul hR (by omega)
  have e4 : R * (entryB n S d len sc + 2) ≤ n ^ d * (entryB n S d len sc + 2) :=
    Nat.mul_le_mul_right _ hR
  simp only [cmonoTable, bind_cost, tick_cost, pure_cost, add_zero, crowList_val]
  exact Nat.add_le_add (Nat.mul_le_mul hlen (Nat.succ_le_succ hlen))
    (Nat.add_le_add (c1.trans (Nat.add_le_add (Nat.add_le_add e1 e2) e3)) (c2.trans e4))

variable {I K : Type} {J : K → Type} {d : ℕ} {ε : ℚ}
  [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]

section Stored
variable [∀ k, DecidableEq (J k)]

/-- A placeholder for the empty update chain only; every accessible key is overwritten. -/
def emptyTable {I : Type} {n d : ℕ} : RationalTable (fun _ : I => Fin n) d :=
  ⟨∅, by simp, fun _ => 0⟩

/-- Write the tables by key. Reading a term costs the length of its order; fetching
the order and monomial family for a comparison costs two outer lookups. -/
def ctabs {n : ℕ} (g : Grid n) (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) :
    Counted (∀ k, J k → RationalTable (fun _ : I => Fin n) d) :=
  Clear.build (β := fun k => J k → RationalTable (fun _ : I => Fin n) d)
    (fun _ _ => emptyTable) (fun k => do
      tick (2 * ko.items.length)
      Clear.build (fun _ => emptyTable) (fun j => do
        tick (js k).items.length
        cmonoTable g io (f k j) (hd k j)) (js k).items) ko.items

omit [Fintype I] [Fintype K] [∀ k, Fintype (J k)] in
lemma ctabs_val {n : ℕ} (g : Grid n) (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) :
    (ctabs g io ko js f hd).val = g.localTables f hd := by
  simp only [ctabs, Clear.build_val, bind_val, cmonoTable_val]
  rfl

omit [Fintype I] [Fintype K] [∀ k, Fintype (J k)] in
lemma ctabs_cost {n : ℕ} (g : Grid n) (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) {S L : ℕ}
    (hpt : ∀ j, Fits (g.point j) S) (hsc : ∀ k j, scalarBits (f k j).coeff ≤ L)
    (hlen : ∀ k j, (f k j).powers.length ≤ L) (hj : ∀ k, (js k).items.length ≤ L) :
    (ctabs g io ko js f hd).cost ≤ ko.items.length *
      (2 * ko.items.length + L * (L + tableB io.items.length n S d L L + 2) + 2) := by
  refine Clear.build_cost _ _ _ fun k => ?_
  simp only [bind_cost, tick_cost]
  refine Nat.add_le_add le_rfl ((Clear.build_cost _ _ _ fun j => ?_).trans
    (Nat.mul_le_mul_right _ (hj k)))
  exact Nat.add_le_add (hj k) (cmonoTable_cost g io (f k j) hpt (hd k j) (hsc k j) (hlen k j))

/- The full update chain and the generation cost at one key are
both paid by a `build`, even for the last stored key. -/
omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)] in
private lemma built_depth {α : Type} [DecidableEq α] {β : α → Type} (z : ∀ i, β i)
    (v : ∀ i, Counted (β i)) (l : List α) :
    l.length ≤ (Clear.build z v l).cost ∧
      ∀ i ∈ l, l.length + (v i).cost ≤ (Clear.build z v l).cost := by
  induction l with
  | nil => simp [Clear.build]
  | cons j l ih =>
    simp only [Clear.build, bind_cost, tick_cost, pure_cost, List.length_cons, List.mem_cons]
    refine ⟨by omega, fun i hi => ?_⟩
    rcases hi with rfl | hi
    · omega
    · have := ih.2 i hi; omega

omit [Fintype I] [Fintype K] [∀ k, Fintype (J k)] in
/-- A grid read can go through three successive-update dictionaries:
comparison, summand and entry. Their combined depth is bounded by the
actual one-time construction charge, not by the address length. -/
theorem ctabs_depth {n : ℕ} (g : Grid n) (io : Order I) (ko : Order K)
    (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d)
    (k : K) (j : J k) :
    ko.items.length + (js k).items.length +
        (crowList io.items.length (fun _ => Roster.indices g.size_pos) io
          (Grid.used (f k j).powers)).val.length ≤ (ctabs g io ko js f hd).cost := by
  unfold ctabs
  refine le_trans ?_ ((built_depth _ _ _).2 k (ko.all k))
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  simp only [bind_cost, tick_cost]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ ((built_depth _ _ _).2 j ((js k).all j))
  apply Nat.add_le_add_left
  simp only [cmonoTable, bind_cost, tick_cost, pure_cost, Nat.add_zero]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact (built_depth _ _ _).1

end Stored

/-- The input length of the Gaussian problem: the number of coordinates and of comparisons; for
every comparison one cell and its threshold, and for every monomial one cell, its coefficient and
one cell per factor; the accuracy; plus two. -/
def gaussInputSize (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (a : K → ℚ) (ε : ℚ) : ℕ :=
  io.items.length + ko.items.length +
    (ko.items.map fun k => 1 + scalarBits (a k) +
      ((js k).items.map fun j => 1 + scalarBits (f k j).coeff + (f k j).powers.length).sum).sum +
  scalarBits ε + 2

section gsize
omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]
variable (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
  (a : K → ℚ) (ε : ℚ)

lemma gis_two : 2 ≤ gaussInputSize io ko js f a ε := Nat.le_add_left _ _
lemma gis_eps : scalarBits ε ≤ gaussInputSize io ko js f a ε := by unfold gaussInputSize; omega
lemma gis_io : io.items.length ≤ gaussInputSize io ko js f a ε := by unfold gaussInputSize; omega
lemma gis_ko : ko.items.length ≤ gaussInputSize io ko js f a ε := by unfold gaussInputSize; omega

lemma gis_comp (k : K) : 1 + scalarBits (a k) +
    ((js k).items.map fun j => 1 + scalarBits (f k j).coeff + (f k j).powers.length).sum ≤
    gaussInputSize io ko js f a ε := by
  have := List.mem_le_sum_map ko.items (fun k => 1 + scalarBits (a k) +
    ((js k).items.map fun j => 1 + scalarBits (f k j).coeff + (f k j).powers.length).sum) (ko.all k)
  unfold gaussInputSize; omega

lemma gis_a (k : K) : scalarBits (a k) ≤ gaussInputSize io ko js f a ε := by
  have := gis_comp io ko js f a ε k; omega

lemma gis_js (k : K) : (js k).items.length ≤ gaussInputSize io ko js f a ε := by
  have h1 := List.length_le_sum_map (js k).items
    (fun j => scalarBits (f k j).coeff + (f k j).powers.length)
  have := gis_comp io ko js f a ε k
  have e : ((js k).items.map fun j => 1 + scalarBits (f k j).coeff + (f k j).powers.length) =
      ((js k).items.map fun j => 1 + (scalarBits (f k j).coeff + (f k j).powers.length)) := by
    simp only [add_assoc]
  rw [e] at this; omega

lemma gis_mono (k : K) (j : J k) : 1 + scalarBits (f k j).coeff + (f k j).powers.length ≤
    gaussInputSize io ko js f a ε := by
  have h1 := List.mem_le_sum_map (js k).items
    (fun j => 1 + scalarBits (f k j).coeff + (f k j).powers.length) ((js k).all j)
  have := gis_comp io ko js f a ε k; omega

end gsize

/-- Bound on the input length of the tables handed to Theorem 1. -/
abbrev entryF (L A d : ℕ) : ℕ := L + (midS A * d + 1) * L

abbrev gridSizeB (L A d : ℕ) : ℕ :=
  L + L * (mS A * (2 * wS A + 3)) + L +
    L * (1 + L + L * (1 + (d + mS A ^ d * (2 * entryF L A d + 2)))) + (2 * L + 4) + 2

lemma fits_point {A : ℕ} (hA : 0 < A) (j : Fin (cells A)) : Fits ((grid hA).point j) (midS A) := by
  have hm : (grid hA).point j = -(A : ℚ) + (2 * ((j.val : ℕ) : ℚ) + 1) * A / (mS A : ℕ) := by
    simp [grid, midpoint, cells]
  rw [hm]; exact fits_mid A j.val (j.isLt.le : j.val ≤ mS A)

omit [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)] in
lemma bits_grid_table {A : ℕ} (hA : 0 < A) (f : ∀ k, J k → Monomial I)
    (hd : ∀ k j, (f k j).degree ≤ d) {L : ℕ} (hsc : ∀ k j, scalarBits (f k j).coeff ≤ L)
    (hlen : ∀ k j, (f k j).powers.length ≤ L) (k : K) (j : J k) :
    ((grid hA).localTables f hd k j).bits ≤ mS A ^ d * (2 * entryF L A d + 2) := by
  unfold RationalTable.bits
  have hc : Fintype.card (∀ i : ((grid hA).localTables f hd k j).scope, Fin (cells A)) ≤ mS A ^ d := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, prod_const, card_univ, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by unfold cells; positivity) (((grid hA).localTables f hd k j).size)
  calc ∑ r, scalarBits (((grid hA).localTables f hd k j).entry r)
      ≤ ∑ _r : (∀ i : ((grid hA).localTables f hd k j).scope, Fin (cells A)),
          (2 * entryF L A d + 2) := sum_le_sum fun r _ => by
        have h := (cmonoEntry_fits_cost (grid hA).point (f k j) r (fits_point hA) (hd k j)
          (hsc k j) (hlen k j)).1
        have e : ((grid hA).localTables f hd k j).entry r = (cmonoEntry (grid hA).point (f k j) r).val :=
          (cmonoEntry_val (grid hA) (f k j) (hd k j) r).symm
        have := h.bits
        rw [e]; unfold entryF; omega
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

lemma indices_length {m : ℕ} (hm : 0 < m) : (Roster.indices hm).items.length = m := by
  simp [Roster.indices, Roster.fromList_items]

omit [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)] in
lemma tis_grid_le {A : ℕ} (hA : 0 < A) (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ) (ε : ℚ) :
    tableInputSize (grid hA).weights (fun _ => Roster.indices (grid hA).size_pos) io ko js
      ((grid hA).localTables f hd) a (ε / 2) ≤
      gridSizeB (gaussInputSize io ko js f a ε) A d := by
  obtain ⟨L, hL⟩ : ∃ L, L = gaussInputSize io ko js f a ε := ⟨_, rfl⟩
  rw [← hL]
  have hsc : ∀ k j, scalarBits (f k j).coeff ≤ L := fun k j => by
    rw [hL]
    have := gis_mono io ko js f a ε k j; omega
  have hlen : ∀ k j, (f k j).powers.length ≤ L := fun k j => by
    rw [hL]; have := gis_mono io ko js f a ε k j; omega
  have hv : io.items.length ≤ L := hL ▸ gis_io io ko js f a ε
  have hk : ko.items.length ≤ L := hL ▸ gis_ko io ko js f a ε
  have hε : scalarBits ε ≤ L := hL ▸ gis_eps io ko js f a ε
  -- the weights
  have h1 : (io.items.map fun i => ((Roster.indices (grid hA).size_pos).items.map
      fun x => 1 + scalarBits ((grid hA).weights i x)).sum).sum ≤
      L * (mS A * (2 * wS A + 3)) := by
    refine (List.sum_map_le_mul _ _ fun i _ => ?_).trans (Nat.mul_le_mul_right _ hv)
    refine (List.sum_map_le_mul _ _ (c := 2 * wS A + 3) fun x _ => ?_).trans ?_
    · have := (fits_weight hA x).bits
      change 1 + scalarBits ((grid hA).weight x) ≤ _
      omega
    · rw [indices_length]; exact le_rfl
  -- the comparisons
  have h2 : (ko.items.map fun i => 1 + scalarBits (a i) +
      ((js i).items.map fun j => 1 + (((grid hA).localTables f hd i j).scope.card +
        ((grid hA).localTables f hd i j).bits)).sum).sum ≤
      L * (1 + L + L * (1 + (d + mS A ^ d * (2 * entryF L A d + 2)))) := by
    refine (List.sum_map_le_mul _ _ fun i _ => ?_).trans (Nat.mul_le_mul_right _ hk)
    have ha : scalarBits (a i) ≤ L := hL ▸ gis_a io ko js f a ε i
    have hj : (js i).items.length ≤ L := hL ▸ gis_js io ko js f a ε i
    have h3 : ((js i).items.map fun j => 1 + (((grid hA).localTables f hd i j).scope.card +
        ((grid hA).localTables f hd i j).bits)).sum ≤
        L * (1 + (d + mS A ^ d * (2 * entryF L A d + 2))) := by
      refine (List.sum_map_le_mul _ _ fun j _ => ?_).trans (Nat.mul_le_mul_right _ hj)
      have := bits_grid_table hA f hd hsc hlen i j
      have := ((grid hA).localTables f hd i j).size
      omega
    omega
  have h4 : scalarBits (ε / 2) ≤ 2 * L + 4 := by
    have := ((Fits.ofBits (le_refl (scalarBits ε))).div Fits.two).bits
    omega
  unfold tableInputSize gridSizeB
  beta_reduce
  omega

/-- Grid encoding with the row bound `mS A ^ d` as a separate argument. -/
abbrev gridSizeB' (L A d W : ℕ) : ℕ :=
  L + L * (mS A * (2 * wS A + 3)) + L +
    L * (1 + L + L * (1 + (d + W * (2 * entryF L A d + 2)))) + (2 * L + 4) + 2

/- The grid uses only a few operand widths. Bound each once, then treat its
value as an independent variable in the tariffs that consume it. -/
private lemma mesh_sizes {X A : ℕ} (hX : 2 ≤ X) (hA : A ≤ X) :
    mS A ≤ X^7 ∧ pS A ≤ X^6 ∧ midS A ≤ X^10 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 A 1 0 := ⟨by simpa using hA⟩
  exact ⟨Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide),
    Pw.bound1 X _ hX (by decide)⟩

private lemma weight_sizes {X m p t : ℕ} (hX : 2 ≤ X)
    (hm : m ≤ X^7) (hp : p ≤ X^6) (ht : t ≤ X^10) :
    let r := (2*t+p+3)*(2*p)
    let s := (r+1)*m
    r ≤ X^20 ∧ s ≤ X^28 ∧ r+s ≤ X^29 := by
  intro r s
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 m 7 0 := ⟨by simpa using hm⟩
  have : Pw X 1 p 6 0 := ⟨by simpa using hp⟩
  have : Pw X 1 t 10 0 := ⟨by simpa using ht⟩
  have hr : r ≤ X^20 := Pw.bound1 X _ hX (by decide)
  have hs : s ≤ X^28 := Pw.bound1 X _ hX (by decide)
  exact ⟨hr,hs,Pw.bound1 X _ hX (by decide)⟩

private lemma point_price {X t p r : ℕ} (hX : 2 ≤ X)
    (ht : t ≤ X^10) (hp : p ≤ X^6) (hr : r ≤ X^20) :
    6 * opB t + (7 * opB r + 2 * p * opB r) ≤ X^64 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 t 10 0 := ⟨by simpa using ht⟩
  have : Pw X 1 p 6 0 := ⟨by simpa using hp⟩
  have : Pw X 1 r 20 0 := ⟨by simpa using hr⟩
  exact Pw.bound1 X _ hX (by decide)

private lemma weights_price {X m b s w : ℕ} (hX : 2 ≤ X)
    (hm : m ≤ X^7) (hb : b ≤ X^64) (hs : s ≤ X^28) (hw : w ≤ X^29) :
    4 * opB m + (m + (m * (b + 2) + (m * (m + 2) +
      (m * opB s + m * (m + opB w + 2))))) ≤ X^128 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 m 7 0 := ⟨by simpa using hm⟩
  have : Pw X 1 b 64 0 := ⟨by simpa using hb⟩
  have : Pw X 1 s 28 0 := ⟨by simpa using hs⟩
  have : Pw X 1 w 29 0 := ⟨by simpa using hw⟩
  exact Pw.bound1 X _ hX (by decide)

private lemma entry_price {X m t d L : ℕ} (hX : 2 ≤ X)
    (hm : m ≤ X^7) (ht : t ≤ X^10) (hd : d ≤ X) (hL : L ≤ X) :
    entryB m t d L L ≤ X^50 ∧ L + (t*d+1)*L ≤ X^14 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 m 7 0 := ⟨by simpa using hm⟩
  have : Pw X 1 t 10 0 := ⟨by simpa using ht⟩
  have : Pw X 1 d 1 0 := ⟨by simpa using hd⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  exact ⟨Pw.bound1 X _ hX (by decide),Pw.bound1 X _ hX (by decide)⟩

private lemma tables_price {X kk L v W d b : ℕ} (hX : 2 ≤ X) (hkk : kk ≤ X)
    (hL : L ≤ X) (hv : v ≤ X) (hW : W ≤ X) (hd : d ≤ X) (hb : b ≤ X^50) :
    let t := L * (L + 1) + (v * (d + 2) + (v + 1) * (W * (v + 6)) + W * (d + 2) +
      W * (b + 2))
    kk * (2 * kk + L * (L + t + 2) + 2) ≤ X ^ 128 := by
  intro t
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 kk 1 0 := ⟨by simpa using hkk⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw X 1 W 1 0 := ⟨by simpa using hW⟩
  have : Pw X 1 d 1 0 := ⟨by simpa using hd⟩
  have : Pw X 1 b 50 0 := ⟨by simpa using hb⟩
  exact Pw.bound1 X _ hX (by decide)

private lemma grid_encoding {X L d W m w b : ℕ} (hX : 2 ≤ X)
    (hL : L ≤ X) (hd : d ≤ X) (hW : W ≤ X) (hm : m ≤ X^7) (hw : w ≤ X^29)
    (hb : b ≤ X^14) :
    L + L * (m * (2 * w + 3)) + L +
      L * (1 + L + L * (1 + (d + W * (2 * b + 2)))) + (2 * L + 4) + 2 ≤ X^64 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 W 1 0 := ⟨by simpa using hW⟩
  have : Pw X 1 d 1 0 := ⟨by simpa using hd⟩
  have : Pw X 1 m 7 0 := ⟨by simpa using hm⟩
  have : Pw X 1 w 29 0 := ⟨by simpa using hw⟩
  have : Pw X 1 b 14 0 := ⟨by simpa using hb⟩
  exact Pw.bound1 X _ hX (by decide)

lemma tolerance_price {X v k d s : ℕ} (hX : 2 ≤ X)
    (hv : v ≤ X) (hk : k ≤ X) (hd : d ≤ X) (hs : s ≤ X) :
    let t := s + v*k*d + v*k + v + k + d + 8
    5*opB (2*t) + (opB (2*t+2) + (8*(2*t+2)+13)^2) ≤ X^40 := by
  intro t
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 d 1 0 := ⟨by simpa using hd⟩
  have : Pw X 1 s 1 0 := ⟨by simpa using hs⟩
  have ht : t ≤ X^9 := Pw.bound1 X _ hX (by decide)
  have : Pw X 1 t 9 0 := ⟨by simpa using ht⟩
  exact Pw.bound1 X _ hX (by decide)

/-- All fixed-degree polynomial bounds of the Gaussian front end, in one place. -/
lemma gauss_poly (X L A d W v k sε kk : ℕ) (hX : 2 ≤ X) (hL : L ≤ X) (hA : A ≤ X) (hd : d ≤ X)
    (hW : W ≤ X) (hv : v ≤ X) (hk : k ≤ X) (hsε : sε ≤ X) (hkk : kk ≤ X) :
    5 * opB (2 * (sε + v * k * d + v * k + v + k + d + 8)) +
      (opB (2 * (sε + v * k * d + v * k + v + k + d + 8) + 2) +
        (8 * (2 * (sε + v * k * d + v * k + v + k + d + 8) + 2) + 13) ^ 2) ≤ X ^ 64 ∧
    weightsB A ≤ X ^ 128 ∧
    kk * (2 * kk + L * (L + tableB' v W (mS A) (midS A) d L L + 2) + 2) ≤ X ^ 128 ∧
    gridSizeB' L A d W ≤ X ^ 64 := by
  obtain ⟨hm,hp,ht⟩ := mesh_sizes hX hA
  obtain ⟨hr,hs,hw⟩ := weight_sizes hX hm hp ht
  obtain ⟨eb,ef⟩ := entry_price hX hm ht hd hL
  exact ⟨(tolerance_price hX hv hk hd hsε).trans (Nat.pow_le_pow_right (by omega) (by decide)),
    weights_price hX hm (point_price hX ht hp hr) hs hw, tables_price hX hkk hL hv hW hd eb,
    grid_encoding hX hL hd hW hm hw ef⟩

/-- The grid of the algorithm. -/
abbrev theGrid (v k d : ℕ) (he : 0 < ε) := grid (radius_pos (tolerance_pos v k d he))

/-- Feed the computed radius through to the mesh. Its value controls allocation;
the equality is used only to fix the dimension of the output. -/
def cgridData (v k d : ℕ) (ε : ℚ) :
    Counted (Fin (cells (radius (Grid.tolerance v k d ε))) → ℚ × ℚ) :=
  feed (fun A => Fin (cells A) → ℚ × ℚ) (ctol v k d ε >>= cradius)
    (by rw [bind_val, ctol_val, cradius_val]) cweights

lemma cgridData_val (v k d : ℕ) (he : 0 < ε) :
    (cgridData v k d ε).val = fun j => ((theGrid v k d he).point j, (theGrid v k d he).weight j) := by
  rw [cgridData, feed_val]
  exact cweights_val (radius_pos (tolerance_pos v k d he))

def cgrid (v k d : ℕ) (he : 0 < ε) :
    Counted (Grid (cells (radius (Grid.tolerance v k d ε)))) :=
  let t := cgridData v k d ε
  ⟨⟨fun j => (t.val j).1, fun j => (t.val j).2,
    by unfold t; rw [cgridData_val v k d he]; exact (theGrid v k d he).nonneg,
    by unfold t; rw [cgridData_val v k d he]; exact (theGrid v k d he).mass⟩, t.cost⟩

lemma cgrid_val (v k d : ℕ) (he : 0 < ε) : (cgrid v k d he).val = theGrid v k d he := by
  have ext : ∀ {n : ℕ} (x y : Grid n), x.point = y.point → x.weight = y.weight → x = y := by
    rintro n ⟨u,w,_,_⟩ ⟨u',w',_,_⟩ h1 h2
    change u = u' at h1
    change w = w' at h2
    subst u' w'; rfl
  apply ext <;> simp only [cgrid, cgridData_val v k d he]

lemma cgrid_cost (v k d : ℕ) (he : 0 < ε) :
    (cgrid v k d he).cost = (ctol v k d ε).cost + ((cradius (ctol v k d ε).val).cost +
      (cweights (cradius (ctol v k d ε).val).val).cost) := by
  simp only [cgrid, cgridData, feed_cost, bind_cost, Nat.add_assoc]
  rw [ctol_val, cradius_val]

/-- Enumerate the measured row indices; for each row fetch its answer
dictionary once. Allow a sequential search through all event-table rows,
including all coordinate lookups, even for the one empty pattern. -/
abbrev eventRead (m k : ℕ) := m + 1 + 2^k * (k * (2*k + 3) + 2)

/-- Read the computed Boolean table, counting every occurrence. -/
def cfrequency {n : ℕ} (k : ℕ) (D : Fin n → K → Bool) (event : (K → Bool) → Bool) : Counted ℚ := do
  tick (lengthScan n)
  let cnt ← csumN (fun j => do
    tick (eventRead n k)
    pure (if event (D j) then 1 else 0)) (List.finRange n)
  cdiv (cnt : ℚ) n

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] in
lemma cfrequency_val {n : ℕ} {A : I → Type} (k : ℕ) (D : Fin n → K → Bool)
    (event : (K → Bool) → Bool) (W : Fin n → Word A) (f : Word A → K → Bool)
    (h : ∀ j, D j = f (W j)) : (cfrequency k D event).val = eventFrequency W (event ∘ f) := by
  simp only [cfrequency, bind_val, cdiv_val, csumN_val, pure_val, h]
  rw [← List.ofFn_eq_map, List.sum_ofFn, Nat.cast_sum, Finset.sum_div, eventFrequency]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases he : event (f (W j)) <;> simp [he]

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)] in
private lemma depth_at {R c e : ℕ} (hr : 2 ≤ R) (hc : c ≤ R^128) (he : 129 ≤ e) :
    c+1 ≤ R^e := by
  have h1 : 1 ≤ R := by omega
  have hp : 1 ≤ R^128 := Nat.one_le_pow _ _ h1
  have h : c+1 ≤ R^128 * R := (show c+1 ≤ R^128 * 2 by omega).trans
    (Nat.mul_le_mul_left _ hr)
  rw [← pow_succ] at h
  exact h.trans (Nat.pow_le_pow_right h1 he)

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)] in
lemma grid_depth {R c : ℕ} (hr : 2 ≤ R) (hc : c ≤ R^128) : c+1 ≤ R^1100 :=
  depth_at (e := 1100) hr hc (by decide)

section Meter
omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]
variable {n : ℕ} {A B C : Type} (depth fee : ℕ)
  (run : SizedRun n ((Fin n → A) × (Fin n → B)))
  (k : ∀ m, ((Fin m → A) × (Fin m → B)) → Counted C)

/-- Pay once for the dictionaries and the division by two, then charge
one dictionary traversal per elementary solver operation. The consumer
runs at the measured size and does not read these dictionaries. -/
def gridReadout : Counted C := do
  tick (depth + fee)
  tick (depth * run.cost)
  run.readout k

lemma gridReadout_val : (gridReadout depth fee run k).val = (k n run.val).val := by
  simp only [gridReadout, SizedRun.readout_eq, bind_val]

lemma gridReadout_cost : (gridReadout depth fee run k).cost =
    depth + fee + ((depth + 1) * run.cost + (k n run.val).cost) := by
  simp only [gridReadout, SizedRun.readout_eq, bind_cost, tick_cost, Nat.add_mul, Nat.one_mul,
    Nat.add_assoc]
end Meter

section Execution
variable [∀ k, DecidableEq (J k)]

/-- The instrumented twin of `Normal.estimate`. -/
def cestimate (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) : Counted ℚ := do
  let g ← cgrid (Fintype.card I) (Fintype.card K) d he
  let T := ctabs g io ko js f hd
  gridReadout T.cost (opCost ε 2)
    (ctables g.weights (fun _ => Roster.indices g.size_pos) io ko js
      (ε := ε/2) (by positivity) T.val a) fun _ D => do
    cfrequency (Fintype.card K) D.2 event

theorem cestimate_val (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) :
    (cestimate io ko js he f hd a event).val = estimate io ko js he f hd a event := by
  have hv := ctables_val (theGrid (Fintype.card I) (Fintype.card K) d he).weights (fun _ => Roster.indices (theGrid (Fintype.card I) (Fintype.card K) d he).size_pos) io ko js
    (ε := ε/2) (by positivity) ((theGrid (Fintype.card I) (Fintype.card K) d he).localTables f hd) a
  have e : estimate io ko js he f hd a event = eventFrequency
      (tables (theGrid (Fintype.card I) (Fintype.card K) d he).weights (fun _ => Roster.indices (theGrid (Fintype.card I) (Fintype.card K) d he).size_pos) io ko js (ε := ε/2) (by positivity)
        ((theGrid (Fintype.card I) (Fintype.card K) d he).localTables f hd) a).1 (event ∘ comparisons RationalTable.value ((theGrid (Fintype.card I) (Fintype.card K) d he).localTables f hd) a) :=
    rfl
  rw [e]
  simp only [cestimate, bind_val, gridReadout_val]
  rw [cgrid_val, ctabs_val]
  exact cfrequency_val (Fintype.card K) _ event _ _ (fun j => funext (hv.2 j))

end Execution

/-! ### The bit cost of Theorem 2 -/

omit [Fintype I] [DecidableEq K] in
lemma size_le_pow_widths {A : I → Type} (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)
    (ε : ℚ) [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)] :
    PanelCost.size (widths f a) ≤
      (2 * tableInputSize w letters io ko js f a ε + 2) ^ Fintype.card K := by
  unfold PanelCost.size
  calc ∏ i, (widths f a i + 2) ≤ ∏ _i : K, (2 * tableInputSize w letters io ko js f a ε + 2) :=
        prod_le_prod fun i _ => by
          have := (width_le_tableV f a i).trans ((tableV_le f a i).trans
            (tis_bits w letters io ko js f a ε))
          omega
    _ = _ := by rw [prod_const, card_univ]

lemma succ_le_pow_self {x : ℕ} (hx : 2 ≤ x) (d : ℕ) : d + 1 ≤ x ^ d := by
  calc d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    _ ≤ x ^ d := Nat.pow_le_pow_left hx d

lemma sum_three_le {Y k : ℕ} (hY : 3 ≤ Y) {a b c : ℕ} (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y ^ (2 * k)) :
    a + b + c ≤ Y ^ (2 * k + 2) := by
  have h1 : 1 ≤ Y ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  have h2 : Y ^ (2 * k + 2) = Y ^ (2 * k) * (Y * Y) := by rw [pow_add]; ring
  rw [h2]
  have h3 : 3 * Y ≤ Y * Y := Nat.mul_le_mul_right _ hY
  nlinarith

lemma freq_poly (R O k : ℕ) (hR : 2 ≤ R) (hO : O ≤ R ^ 266) (hk : k ≤ R) (ht : 2^k ≤ R) :
    lengthScan O + (O * (eventRead O k + opB O) + opB O) ≤ R ^ 1100 := by
  have : Fact (2 ≤ R) := ⟨hR⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw R 1 O 266 0 := ⟨by simpa only [pow_zero,mul_one] using hO⟩
  have : Pw R 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw R 1 (2^k) 1 0 := ⟨by simpa using ht⟩
  exact Pw.bound1 R _ hR (by decide)

omit [Fintype K] [DecidableEq K] in
lemma freq_cost {n : ℕ} (k : ℕ) (D2 : Fin n → K → Bool) (event : (K → Bool) → Bool) :
    (cfrequency k D2 event).cost ≤
    lengthScan n + (n * (eventRead n k + opB n) + opB n) := by
  simp only [cfrequency, bind_cost, tick_cost, cdiv_cost]
  have hv : ((List.finRange n).map fun j => ((do
      tick (eventRead n k)
      pure (if event (D2 j) then 1 else 0) : Counted ℕ)).val).sum ≤ n := by
    refine (List.sum_map_le_mul _ _ (c := 1) fun j _ => ?_).trans ?_
    · simp only [bind_val, tick, pure_val]; split <;> omega
    · rw [List.length_finRange, mul_one]
  set F : Fin n → Counted ℕ := fun j => (do
      tick (eventRead n k)
      pure (if event (D2 j) then 1 else 0) : Counted ℕ) with hF
  have c6 := csumN_cost F (List.finRange n) (c := eventRead n k) (G := n)
    (fun j _ => by simp only [hF, bind_cost, tick_cost, pure_cost]; omega)
    (hv.trans (le_two_pow_self n))
  rw [List.length_finRange] at c6
  have hv' : (csumN F (List.finRange n)).val ≤ 2 ^ n := by
    rw [csumN_val]; exact hv.trans (le_two_pow_self n)
  have c7 := opCost_nat hv' (le_two_pow_self n)
  omega

/-- The exponent of Theorem 2. -/
abbrev gaussE (k d : ℕ) : ℕ := (d + 1) * (3 * d + 37) * 64 * (2 * k + 2) * (18620 * 2 ^ d + 1102)

/-- A single envelope for the work preceding the finite-table solver. -/
abbrev gridBudget (Ω d : ℕ) := (Ω^((d+1)*(3*d+37)))^64

lemma grid_dimensions {Ω v k d : ℕ} (he : 0 < ε) (big : 3 ≤ Ω)
    (hv : v ≤ Ω) (hk : k ≤ Ω) (inv : ⌈1/ε⌉₊ ≤ Ω) :
    let X := Ω^((d+1)*(3*d+37))
    let A := radius (Grid.tolerance v k d ε)
    Ω ≤ X ∧ A ≤ X ∧ d ≤ X ∧ mS A ≤ X ∧ mS A ^ d ≤ X := by
  intro X A
  have two : 2 ≤ Ω := by omega
  have hd : d ≤ Ω^d := (Nat.le_succ _).trans (succ_le_pow_self two d)
  have scale : max 1 (v*k*d) ≤ Ω*Ω*Ω^d :=
    max_le (Nat.one_le_iff_ne_zero.mpr (by positivity)) (Nat.mul_le_mul (Nat.mul_le_mul hv hk) hd)
  have r : A ≤ Ω^(d+11) := by
    have b : 256 ≤ Ω^8 := (show 256 ≤ 2^8 by decide).trans (Nat.pow_le_pow_left two _)
    rw [one_div] at inv
    exact (radius_le_bound (v:=v) (k:=k) (d:=d) he).trans
      ((Nat.mul_le_mul (Nat.mul_le_mul b scale) inv).trans_eq (by ring))
  have m : mS A ≤ Ω^(3*d+37) := by
    have b : 16 ≤ Ω^4 := (show 16 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left two _)
    exact (Nat.mul_le_mul b (Nat.pow_le_pow_left r 3)).trans_eq
      (by rw [← pow_mul,← pow_add]; congr 1; ring)
  have up (i : ℕ) (h : i ≤ (d+1)*(3*d+37)) : Ω^i ≤ X :=
    Nat.pow_le_pow_right (by omega) h
  have large : 3*d+37 ≤ (d+1)*(3*d+37) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have rows : (3*d+37)*d ≤ (d+1)*(3*d+37) := by
    rw [Nat.mul_comm (3*d+37)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ⟨(pow_one Ω).symm.le.trans (up 1 (by omega)),r.trans (up _ (by omega)),
    hd.trans (up d (by omega)),m.trans (up _ large),
    (Nat.pow_le_pow_left m d).trans ((pow_mul _ _ _).symm.le.trans (up _ rows))⟩

private lemma double_inv (he : 0 < ε) : ⌈1/(ε/2)⌉₊ ≤ 2*⌈1/ε⌉₊ := by
  rw [Nat.ceil_le]
  have h := Nat.le_ceil (1/ε)
  push_cast
  calc 1/(ε/2) = 2*(1/ε) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

omit [∀ k, Fintype (J k)] in
private lemma front [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K)
    (js : ∀ k, Order (J k)) (he : 0 < ε) (f : ∀ k, J k → Monomial I)
    (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ) {Ω : ℕ}
    (hΩ : gaussInputSize io ko js f a ε + ⌈1/ε⌉₊ ≤ Ω) :
    let Y := gridBudget Ω d
    let g := theGrid (Fintype.card I) (Fintype.card K) d he
    3 ≤ Y ∧ Ω ≤ Y ∧ Fintype.card K ≤ Y ∧
    (cgrid (Fintype.card I) (Fintype.card K) d he).cost ≤ Y^3 ∧
    (ctabs g io ko js f hd).cost ≤ Y^2 ∧ opCost ε 2 ≤ Y ∧
    tableInputSize g.weights (fun _ => Roster.indices g.size_pos) io ko js
      (g.localTables f hd) a (ε/2) ≤ Y ∧ ⌈1/(ε/2)⌉₊ ≤ Y := by
  intro Y g
  let v := Fintype.card I
  let k := Fintype.card K
  let L := gaussInputSize io ko js f a ε
  let X := Ω^((d+1)*(3*d+37))
  let A := radius (Grid.tolerance v k d ε)
  have big : 3 ≤ Ω := (Nat.add_le_add (gis_two io ko js f a ε)
    (show 1 ≤ ⌈1/ε⌉₊ from Nat.ceil_pos.mpr (by positivity))).trans hΩ
  have l : L ≤ Ω := (Nat.le_add_right _ _).trans hΩ
  have inv : ⌈1/ε⌉₊ ≤ Ω := (Nat.le_add_left _ _).trans hΩ
  have hv : v ≤ Ω := io.length.ge.trans ((gis_io io ko js f a ε).trans l)
  have hkk := (gis_ko io ko js f a ε).trans l
  have hk : k ≤ Ω := ko.length.ge.trans hkk
  obtain ⟨up,ha,hD,_,rows⟩ := grid_dimensions (d:=d) he big hv hk inv
  have ax := radius_pos (tolerance_pos v k d he)
  have toY : X ≤ Y := Nat.le_self_pow (by decide : 64 ≠ 0) _
  have two := (show 2 ≤ 3 by decide).trans (big.trans up)
  obtain ⟨tol,weights,tables,enc⟩ := gauss_poly X L A d (mS A^d) v k (scalarBits ε)
    ko.items.length two (l.trans up) ha hD rows (hv.trans up) (hk.trans up)
    ((gis_eps io ko js f a ε).trans (l.trans up)) (hkk.trans up)
  have sqY : X^128 = Y^2 := pow_mul X 64 2
  refine ⟨big.trans (up.trans toY),up.trans toY,hk.trans (up.trans toY),?_,?_,?_,
    (tis_grid_le ax io ko js f hd a ε).trans enc,?_⟩
  · rw [cgrid_cost,ctol_val,cradius_val,← Nat.add_assoc]
    have first := (Nat.add_le_add (ctol_cost v k d ε) (cradius_cost (fits_tol v k d ε))).trans tol
    have second := (cweights_cost A ax).trans (weights.trans_eq sqY)
    have yy : Y ≤ Y^2 := Nat.le_self_pow (by decide) _
    refine (Nat.add_le_add (first.trans yy) second).trans ?_
    rw [← mul_two,pow_succ Y 2]
    exact Nat.mul_le_mul_left _ (two.trans toY)
  · have hsc (i : K) (j : J i) := gis_mono io ko js f a ε i j
    have ht := ctabs_cost g io ko js f hd (S := midS A) (L := L) (fits_point ax)
      (fun i j => (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (hsc i j)))
      (fun i j => (Nat.le_add_left _ _).trans (hsc i j)) (gis_js io ko js f a ε)
    rw [io.length] at ht
    exact ht.trans (tables.trans_eq sqY)
  · exact (half_cost_tol v k d ε).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 5)).trans
      ((Nat.le_add_right _ _).trans tol))
  · refine (double_inv he).trans ((Nat.mul_le_mul two (inv.trans up)).trans ?_)
    rw [← sq]
    exact Nat.pow_le_pow_right ((show 1 ≤ 2 by decide).trans two) (by decide : 2 ≤ 64)

private lemma combine_grid {R g t h s o e : ℕ} (big : 3 ≤ R)
    (hg : g ≤ R^3) (ht : t ≤ R^2) (hh : h ≤ R) (hs : s ≤ R^e) (ho : o ≤ R^1100) :
    g + (t + h + ((t+1)*s + o)) ≤ R^(e+1102) := by
  have pos : 1 ≤ R := by omega
  have two : 2 ≤ R := by omega
  have lift (i : ℕ) (hi : i ≤ 1100) : R^i ≤ R^(e+1100) :=
    Nat.pow_le_pow_right pos (hi.trans (Nat.le_add_left _ _))
  have depth := grid_depth two (ht.trans (Nat.pow_le_pow_right pos (by decide : 2 ≤ 128)))
  have mid : (t+1)*s ≤ R^(e+1100) := by
    rw [Nat.add_comm e,pow_add]
    exact Nat.mul_le_mul depth hs
  have small := Nat.add_le_add (hg.trans (lift _ (by decide)))
    (Nat.add_le_add (Nat.add_le_add (ht.trans (lift _ (by decide)))
      (hh.trans ((pow_one R).symm.le.trans (lift 1 (by decide)))))
      (Nat.add_le_add mid (ho.trans (lift _ le_rfl))))
  have five : 5 ≤ R^2 := (by decide : 5 ≤ 3^2).trans (Nat.pow_le_pow_left big _)
  refine small.trans ?_
  rw [show e + 1102 = e + 1100 + 2 by omega,pow_add R (e+1100)]
  exact (show ∀ x : ℕ, x + (x + x + (x + x)) ≤ x*5 by intro x; omega) _ |>.trans
    (Nat.mul_le_mul_left _ five)

private lemma base_bound {Y a b c β : ℕ} (big : 3 ≤ Y) (ha : a ≤ Y) (hb : b ≤ Y)
    (hc : c ≤ Y^β) : a + b + c ≤ Y^(β+2) := by
  have u : 1 ≤ Y^β := Nat.one_le_pow _ _ (by omega)
  rw [pow_add,sq]
  have c' := hc.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < Y))
  have ab : Y ≤ Y^β * Y := Nat.le_mul_of_pos_left _ u
  refine (Nat.add_le_add (Nat.add_le_add (ha.trans ab) (hb.trans ab)) c').trans ?_
  rw [← mul_assoc]
  exact (show ∀ x : ℕ, x+x+x ≤ x*3 by intro x; omega) _ |>.trans (Nat.mul_le_mul_left _ big)

private lemma lift_count {a b c e : ℕ} (h : c ≤ a^e) (ha : a ≤ b) : c ≤ b^e :=
  h.trans (Nat.pow_le_pow_left ha e)

/-- Use either the width estimate from the encoded tables or an independent
bound on the actual panel product. The two routes share the same readout. -/
theorem grid_price [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K)
    (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) (Ω β : ℕ)
    (hΩ : gaussInputSize io ko js f a ε + ⌈1/ε⌉₊ ≤ Ω)
    (width : let g := theGrid (Fintype.card I) (Fintype.card K) d he
             let Y := gridBudget Ω d
             3 ≤ Y → Ω ≤ Y →
             tableInputSize g.weights (fun _ => Roster.indices g.size_pos) io ko js
               (g.localTables f hd) a (ε/2) ≤ Y →
             PanelCost.size (widths (g.localTables f hd) a) ≤ Y^β) :
    (cestimate io ko js he f hd a event).cost ≤
      Ω^((d+1)*(3*d+37)*64*(β+2)*(18620*2^d+1102)) := by
  let g := theGrid (Fintype.card I) (Fintype.card K) d he
  let Y := gridBudget Ω d
  let R := Y^(β+2)
  obtain ⟨big,up,hk,grid,tabs,fee,enc,inv⟩ := front io ko js he f hd a hΩ
  have inc : Y ≤ R := Nat.le_self_pow (by omega : β+2 ≠ 0) _
  have prod := width big up enc
  have base := base_bound big enc inv prod
  have solve := (tables_bit_cost g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (ε:=ε/2) (by positivity) (g.localTables f hd) a).2.trans (Nat.pow_le_pow_left base _)
  have outputs := outCount_le g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (ε:=ε/2) (by positivity) (g.localTables f hd) a
  have ht : 2^Fintype.card K ≤ R := by
    have patterns := (panel_parameters (widths (g.localTables f hd) a)).1
    rw [Fintype.card_fun,Fintype.card_bool] at patterns
    exact patterns.trans ((Nat.le_add_left _ _).trans base)
  have price := freq_poly R _ _ ((by decide : 2 ≤ 3).trans (big.trans inc))
    (lift_count outputs base) (hk.trans inc) ht
  have collapse : R^(18620*2^d+1102) = Ω^((d+1)*(3*d+37)*64*(β+2)*(18620*2^d+1102)) := by
    simp only [R,Y,← pow_mul,Nat.mul_assoc]
  simp only [cestimate,bind_cost,gridReadout_cost]
  rw [cgrid_val,ctabs_val,← collapse]
  exact combine_grid (big.trans inc) (grid.trans (Nat.pow_le_pow_left inc _))
    (tabs.trans (Nat.pow_le_pow_left inc _)) (fee.trans inc) solve
    ((freq_cost _ _ event).trans price)

/-- **Theorem 2, bit time.** The instrumented twin `cestimate` returns exactly `Normal.estimate`
(whose error is bounded by `Normal.estimate_spec`) and is charged at most
`(L + ⌈1/ε⌉) ^ gaussE k d` bit operations, `L = gaussInputSize ..`, `k` the number of
comparisons and `d` the degree bound. -/
theorem gauss_bit_cost [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K)
    (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) :
    (cestimate io ko js he f hd a event).val = estimate io ko js he f hd a event ∧
    (cestimate io ko js he f hd a event).cost ≤
      (gaussInputSize io ko js f a ε + ⌈1/ε⌉₊) ^ gaussE (Fintype.card K) d := by
  refine ⟨cestimate_val io ko js he f hd a event,
    grid_price io ko js he f hd a event _ (2*Fintype.card K) le_rfl ?_⟩
  intro g Y big _ enc
  refine (size_le_pow_widths g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (g.localTables f hd) a (ε/2)).trans ?_
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have three : 3*Y ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul_right _ big
  refine le_trans ?_ three
  omega

#print axioms cweights_val
#print axioms cweights_cost
#print axioms cgrid_val
#print axioms cgrid_cost
#print axioms ctabs_depth
#print axioms ctabs_val
#print axioms ctabs_cost
#print axioms cestimate_val
#print axioms gauss_bit_cost

end Normal
end ThresholdCounting
