module
public import BitDeadline

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical

def rate (A k : ℕ) : ℝ := 1/(2^A*(k:ℝ)^5)
def size (A m k : ℕ) := m*(rate A k)^(2*k^2)/2
def rounds (A k : ℕ) := ⌈100*(k:ℝ)^2/(rate A k)^(2*k^2)⌉₊
def Large (A m k : ℕ) := (k:ℝ)^2 ≤ m*(rate A k)^(4*k^2)
def moments (A k : ℕ) := ⌈512*logb 2 (2*exp 1/(rate A k)^(2*k^2))⌉₊
def bits (A m k : ℕ) := m/(256*A*moments A k)
def cap (C k : ℕ) := ⌈C*logb 2 k⌉₊
def low (A m k : ℕ) := bits A m k/(A*k^2)
def depth (A m k : ℕ) := A*bits A m k
def cost (A m k : ℕ) := exp ((log m)^5)*(2:ℝ)^(size A m k/4096)
def wgt (m r : ℕ) (U : Finset ℕ) :=
  weight ((level U r).filter fun S => S.card ≤ ⌈1000*log m⌉₊) (taper r)
def active (U : Finset ℕ) (n : ℕ) := U.filter (· ∣ n)

def NarrowRectangle {m : ℕ} (A k : ℕ) (S : Finset (Input m)) :=
  ∃ (I J : Finset (Fin m)) (z : Input m) (U : Finset (Bits I)) (V : Finset (Bits J)),
    Disjoint I J ∧ size A m k ≤ (I.card:ℝ) ∧ I.card ≤ J.card ∧ J.card ≤ 3*I.card ∧
    (J.card:ℝ) ≤ 3*m*(rate A k)^2/2 ∧
    (2:ℝ)^I.card*(2:ℝ)^(-(I.card:ℝ)/1024) ≤ U.card ∧
    (2:ℝ)^J.card*(2:ℝ)^(-(I.card:ℝ)/1024) ≤ V.card ∧
    S = (U ×ˢ V).image (fun p => box I J z p.1 p.2)

def dyadic (d : ℕ) (Q : Finset ℕ) := ∀ p ∈ Q, Nat.Prime p ∧ 2^(d-1) < p ∧ p < 2^d
def classSet (d : ℕ) (a : Bool) := (Ioo (2^(d-1)) (2^d)).filter fun p => Nat.Prime p ∧ (p:ZMod 4) = residue a
def Y (m d : ℕ) (Q : Finset ℕ) := univ.filter fun x : Input m =>
  ∃ p ∈ Q, ∃ q : ℕ, Nat.Prime q ∧ 2^d < q ∧ number x = p*q
def D (m d b : ℕ) (Q : Finset ℕ) := univ.filter fun x : Input m =>
  ∃ p ∈ Q, ∃ V : Finset ℕ, V.card ≤ b ∧ (∀ q ∈ V, Nat.Prime q ∧ 2^d < q) ∧ number x = p*periodOf V

def ClassTransfer : Prop :=
  ∃ (A C : ℕ) (c : ℝ), 100 ≤ A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ m : ℕ in Filter.atTop,
    ∀ {k w T : ℕ} (P : BP m w), 8 ≤ k → Large A m k → T+2*m ≤ k*m →
    (w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096) →
    let d := bits A m k
    let y := Y m d (classSet d false)
    let z := D m d (cap C k) (classSet d true)
    y.Nonempty ∧ z.Nonempty ∧ (y.card ≤ 2*(y ∩ P.accepted T).card →
      c*d/(m+3:ℝ)*z.card ≤ ((z ∩ P.accepted T).card:ℝ))
end LeastPrimeBitBounds.Narrow
