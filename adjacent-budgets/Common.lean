module
public import ReverseProof
public import MaskWriter
public import Forward
public import ProductLift

@[expose] public section
namespace Adjacent.Common
open Filter Layout Protocol Machine DistNP
open Reverse (Heuristic)
variable {b c d e o t : ℕ}

/-- Security parameter n in unary; finite data on the input stack. No access
is given to the seed length of the function being attacked. -/
def machineInverse (p e : ℕ) : ProductLift.Inv e := fun n y r =>
  (output p n y (tapeOf r) (clock e n)).getD []

/-- Unary total size n+k and a finite n-bit word determine both n and the
inverse tolerance k. Rejection is the default on malformed replies. -/
def machineDecision (p e : ℕ) : Heuristic e := fun n k x r =>
  output p (n+k) (List.ofFn x) (tapeOf r) (clock e (n+k)) == some [true]

/- Finite derivations, shared in both directions. Leaves are arbitrary
clocked four-stack programs. Internal nodes are exactly the explicit bounded
algorithms, with an already-admissible subroutine and an all-input schedule
bound. No rule mentions success, the target language, or a frequency. -/
mutual
  inductive Selection : ∀ e, Selector (clock e) → Prop where
    | machine (p e : ℕ) : Selection e (Decision.selector p e)
    | fromDecision {e t b : ℕ} {A : Heuristic e} (sub : Heuristics e A)
        (fit : ∀ N, MaskWriter.bound (Reverse.coins e) (Reverse.workCap e) b N ≤ clock t N) :
        Selection t (MaskWriter.selector (Reverse.finder e A) b 0 t)
    | fromInverse {e t b c o : ℕ} {I : ProductLift.Inv e} (sub : Inversion o e I)
        (input : ∀ s, Hash.outputBits s ≤ clock o s)
        (fit : ∀ N, MaskWriter.bound (ProductLift.coins e c) (ProductLift.workCap e c) b N ≤ clock t N) :
        Selection t (MaskWriter.selector (ProductLift.finder e c I) b 1 t)
  inductive Heuristics : ∀ e, Heuristic e → Prop where
    | machine (p e : ℕ) : Heuristics e (machineDecision p e)
    | fromSelector {e t : ℕ} {A : Selector (clock e)} (sub : Selection e A)
        (D : Forward.Decider) (fit : D.Fits e t) : Heuristics t (Forward.decide A D t)
  inductive Inversion : ℕ → ∀ e, ProductLift.Inv e → Prop where
    | machine (o p e : ℕ) : Inversion o e (machineInverse p e)
    | fromSelector {e t o : ℕ} {A : Selector (clock e)} (sub : Selection e A)
        (I : Forward.Inverter) (fit : I.Fits e t o) : Inversion o t (Forward.invert A I t)
end

/-- The underlying distribution is over a uniform physical input and an
independent uniform word of the selector's own clock length. -/
def SolvesAt (kind : Frequency) (b d : ℕ) :=
  ∃ (e : ℕ) (A : Selector (clock e)), Selection e A ∧
    Noticeable kind (CertWin Compute.search Compute.inversion b d A)

abbrev E₀ (b : ℕ) := SolvesAt .eventual b 0
abbrev E₁ (b : ℕ) := SolvesAt .eventual b 1
abbrev I₁ (b : ℕ) := SolvesAt .infinitelyOften b 1

def HeurBPP (L : Predicate) (D : Sampler) :=
  ∃ (e : ℕ) (A : Heuristic e), Heuristics e A ∧ ∀ n k,
    k * count (fun z : Word (D.bits n) × Word (clock e (n+k)) =>
      ¬(A n k (D.draw n z.1) z.2 = true ↔ L n (D.draw n z.1))) ≤
      Fintype.card (Word (D.bits n) × Word (clock e (n+k)))

def Inclusion := ∀ L, NP L → ∀ D, HeurBPP L D

def Win (f : FiniteMaps.Map) (I : ProductLift.Inv e) (n : ℕ)
    (z : Word (clock e n) × Word (f.input n)) :=
  let y := f.eval n z.2
  FiniteMaps.inverse f n y (I n (List.ofFn y) z.1)

def Breakable (kind : Frequency) (f : FiniteMaps.Map) :=
  ∃ (o e : ℕ) (I : ProductLift.Inv e) (r : ℕ), Inversion o e I ∧ (∀ n, f.length n ≤ clock o n) ∧
    kind.lengths (fun n => NotSmall n r (Win f I n))

def Small (f : FiniteMaps.Map) (I : ProductLift.Inv e) (r n : ℕ) :=
  n^r * count (Win f I n) < Fintype.card (Word (clock e n) × Word (f.input n))

def OneWay (f : FiniteMaps.Map) :=
  ∀ (o e : ℕ) (I : ProductLift.Inv e), Inversion o e I → (∀ n, f.length n ≤ clock o n) →
    ∀ r : ℕ, 0 < r → ∀ᶠ n : ℕ in atTop, Small f I r n

def InfinitelyOftenOneWay (f : FiniteMaps.Map) :=
  ∀ (o e : ℕ) (I : ProductLift.Inv e), Inversion o e I → (∀ n, f.length n ≤ clock o n) →
    ∀ r : ℕ, 0 < r → ∃ᶠ n : ℕ in atTop, Small f I r n

private theorem increase (f : FiniteMaps.Map) (I : ProductLift.Inv e) (r : ℕ) (kind : Frequency)
    (h : kind.lengths (fun n => NotSmall n r (Win f I n))) :
    kind.lengths (fun n => ¬Small f I (r+1) n) := by
  apply Frequency.transfer h
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro h
  exact not_lt_of_ge (le_trans h (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right hn (Nat.le_succ r))))

theorem ordinary_duality (f : FiniteMaps.Map) :
    Breakable .infinitelyOften f ↔ ¬OneWay f := by
  constructor
  · rintro ⟨o,e,I,r,hi,hl,win⟩ hard
    have neg := increase f I r .infinitelyOften win
    exact (show ∃ᶠ n in atTop, ¬Small f I (r+1) n from neg)
      ((hard o e I hi hl (r+1) (Nat.succ_pos _)).mono fun _ h => not_not.mpr h)
  intro easy
  unfold OneWay at easy
  push Not at easy
  obtain ⟨o,e,I,hi,hl,r,_,good⟩ := easy
  refine ⟨o,e,I,r,hi,hl,?_⟩
  exact good.mono fun _ h => le_of_not_gt h

theorem io_duality (f : FiniteMaps.Map) :
    Breakable .eventual f ↔ ¬InfinitelyOftenOneWay f := by
  constructor
  · rintro ⟨o,e,I,r,hi,hl,win⟩ hard
    exact hard o e I hi hl (r+1) (Nat.succ_pos _) (increase f I r .eventual win)
  intro easy
  unfold InfinitelyOftenOneWay at easy
  push Not at easy
  obtain ⟨o,e,I,hi,hl,r,_,good⟩ := easy
  refine ⟨o,e,I,r,hi,hl,?_⟩
  exact good.mono fun _ h => le_of_not_gt h

#print axioms ordinary_duality
#print axioms io_duality
end Adjacent.Common
