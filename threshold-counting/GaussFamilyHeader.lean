module
public import GaussianFamily
public import GaussClockGrow
public import FamilyStored

@[expose] public section
namespace ThresholdCounting.Normal.Family
open Counted Finset ProductPanel
noncomputable section

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  (io : Order I) (fo : Order F) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ) {ε : ℚ}

/-- A charged scan of every exponent list, including repeated coordinates.
    The degree here is the ordinary real degree, never a parity reduction. -/
def scanDegree := cmaxM (fun i => do
    tick (3*fo.items.length)
    cmaxM (fun k => do
      tick (2*(ko i).items.length)
      cmaxM (fun j => do
        tick (js i k).items.length
        csumN (fun z : I × ℕ => do tick 1; pure z.2) (f i k j).powers) (js i k).items) (ko i).items) fo.items

/-- Measure all three grid dimensions. There is no input degree, maximum
    family size, grid, or precomputed table of output patterns. -/
def header : Counted (ℕ × ℕ × ℕ) := do
  let v ← FamilySetup.countCells io.items
  let u ← cmaxM (fun i => do tick fo.items.length; FamilySetup.countCells (ko i).items) fo.items
  let k ← nmaxc 1 u
  let d ← nmaxc 1 (← scanDegree fo ko js f)
  pure (v,k,d)

omit [∀ i k, DecidableEq (J i k)] [∀ i, DecidableEq (K i)] [DecidableEq I] [DecidableEq F] in
lemma header_val : (header io fo ko js f).val = (Fintype.card I,count K,degree f) := by
  classical
  simp only [header,scanDegree,bind_val,pure_val,nmaxc_val,FamilySetup.countCells_val,Order.length,
    cmaxM_val,csumN_val,foldr_max_eq_sup,Order.complete,count,degree,Monomial.degree]

/-- The only dependent transport fixes the type of the grid. Its radius
    and the actual grid data are computed from the measured triple. -/
def shared (he : 0 < ε) := feed (fun p : ℕ × ℕ × ℕ =>
    Grid (cells (radius (Grid.tolerance p.1 p.2.1 p.2.2 ε))))
  (header io fo ko js f) (header_val io fo ko js f) (fun p => cgrid p.1 p.2.1 p.2.2 he)

omit [∀ i k, DecidableEq (J i k)] [∀ i, DecidableEq (K i)] [DecidableEq I] [DecidableEq F] in
lemma shared_val (he : 0 < ε) : (shared io fo ko js f he).val = commonGrid f he := by
  rw [shared,feed_val]
  exact cgrid_val _ _ _ he

/-- The maximum is over the original monomial inputs, not the expanded
    grid tables. The extra H pays for the outer family roster. -/
def rawSize (ε : ℚ) := 3 + Fintype.card F +
  (univ.sup fun i => gaussInputSize io (ko i) (js i) (f i) (a i) ε) + ⌈1/ε⌉₊

structure Room (ε : ℚ) (X : ℕ) : Prop where
  big : 3 ≤ X
  h : Fintype.card F ≤ X
  v : Fintype.card I ≤ X
  k : count K ≤ X
  d : degree f ≤ X
  eps : scalarBits ε ≤ X
  inv : ⌈1/ε⌉₊ ≤ X
  family : ∀ i, gaussInputSize io (ko i) (js i) (f i) (a i) ε ≤ X

abbrev meshExponent (d : ℕ) := (d+1)*(3*d+37)

private lemma dimensions {v k d t : ℕ} (big : 3 ≤ t) (hv : v ≤ t) (hk : k ≤ t)
    (he : 0 < ε) (inv : ⌈1/ε⌉₊ ≤ t) :
    let X := t^meshExponent d
    let A := radius (Grid.tolerance v k d ε)
    t ≤ X ∧ d ≤ X ∧ A ≤ X ∧ mS A ^ d ≤ X := by
  intro X A
  have two : 2 ≤ t := by omega
  have step := succ_le_pow_self two d
  have a : A ≤ t^(d+11) := by
    have scale : max 1 (v*k*d) ≤ t*t*t^d := max_le (Nat.one_le_iff_ne_zero.mpr (by positivity))
      (Nat.mul_le_mul (Nat.mul_le_mul hv hk) (by omega))
    have b : 256 ≤ t^8 := (show 256 ≤ 2^8 by decide).trans (Nat.pow_le_pow_left two _)
    rw [one_div] at inv
    exact (radius_le_bound (v:=v) (k:=k) (d:=d) he).trans
      ((Nat.mul_le_mul (Nat.mul_le_mul b scale) inv).trans_eq (by ring))
  have m : mS A ≤ t^(3*d+37) := by
    have b : 16 ≤ t^4 := (show 16 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left two _)
    exact (Nat.mul_le_mul b (Nat.pow_le_pow_left a 3)).trans_eq (by rw [← pow_mul,← pow_add]; congr 1; ring)
  have grow (i : ℕ) (p : i ≤ meshExponent d) : t^i ≤ X := Nat.pow_le_pow_right (by omega) p
  exact ⟨(pow_one t).symm.le.trans (grow _ (by unfold meshExponent; nlinarith)),
    (show d ≤ t^d by omega).trans (grow _ (by unfold meshExponent; nlinarith)),
    a.trans (grow _ (by unfold meshExponent; nlinarith)),
    (Nat.pow_le_pow_left m d).trans ((pow_mul _ _ _).symm.le.trans
      (grow _ (by unfold meshExponent; nlinarith)))⟩

omit [∀ i k, DecidableEq (J i k)] [∀ i, DecidableEq (K i)] [DecidableEq I] [DecidableEq F] in
lemma capacity [Nonempty F] (he : 0 < ε) :
    let X := rawSize io ko js f a ε ^ meshExponent (degree f)
    let A := radius (precision f ε)
    Room io ko js f a ε X ∧ A ≤ X ∧ mS A ^ degree f ≤ X := by
  classical
  let t := rawSize io ko js f a ε
  have paid (i : F) : gaussInputSize io (ko i) (js i) (f i) (a i) ε ≤ t := by
    have le := le_sup (f:=fun i => gaussInputSize io (ko i) (js i) (f i) (a i) ε) (mem_univ i)
    unfold t rawSize; omega
  obtain ⟨i⟩ := ‹Nonempty F›
  have big : 3 ≤ t := by unfold t rawSize; omega
  have hv := (gis_io io (ko i) (js i) (f i) (a i) ε).trans (paid i)
  rw [io.length] at hv
  have hk : count K ≤ t := max_le (by omega) (Finset.sup_le fun j _ => by
    rw [← (ko j).length]; exact (gis_ko io (ko j) (js j) (f j) (a j) ε).trans (paid j))
  have inv : ⌈1/ε⌉₊ ≤ t := Nat.le_add_left _ _
  obtain ⟨tx,dx,ax,mx⟩ := dimensions (d:=degree f) big hv hk he inv
  have ht : Fintype.card F ≤ t := by unfold t rawSize; omega
  exact ⟨⟨big.trans tx,ht.trans tx,hv.trans tx,hk.trans tx,dx,
    (gis_eps io (ko i) (js i) (f i) (a i) ε).trans ((paid i).trans tx), inv.trans tx,
    fun j => (paid j).trans tx⟩,ax,mx⟩

end
end ThresholdCounting.Normal.Family
