module

public import HardMachine
public import HardDepth
public import HardNumber

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Multi.TM Multi.DepthLadder
open Multi.UnorderedGraphTest (fits_mono)

/-- One printer, not a sequence of transducers or row-access algorithms.
    The promise concerns only the eventual ladder domain. -/
def Uniform {u : ℕ → ℕ} (out : Tables u) : Prop := ∃ f, Prints f ∧
  ∀ᶠ j in atTop, ∀ x, f (adjacency j x) = scalarBits (u j) (out j x)

def HardInE : Prop := ∃ L, ETime L ∧ ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ m : ℕ in atTop, ¬Fits {tableAt L m} ⌊(2:ℝ)^(δ*m)⌋₊

variable {u B p w : ℕ → ℕ} {C d R : ℕ} {ε a : ℝ} (out : Tables u)

/-- The same deterministic algorithm is used on all word lengths. For small
    words the answer may be arbitrary, but its time bound still holds. -/
theorem explicit_language (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    {f : List Bool → List Bool} (printer : Prints f)
    (prints : ∀ᶠ j in atTop, ∀ x, f (adjacency j x) = scalarBits (u j) (out j x))
    (ha : 0 < a) (large : ∀ᶠ j in atTop, ⌊((dyadic j).n:ℝ)^a⌋₊ ≤ B j) :
    ETime (language (2*C) f) ∧ ∀ᶠ m : ℕ in atTop,
      ¬Fits {tableAt (language (2*C) f) m} ⌊(2:ℝ)^((a/(2*C:ℕ))*m)⌋₊ := by
  refine ⟨language_E _ printer,?_⟩
  have hl : 1 ≤ 2*C := by omega
  have reaches := scaled hl
  filter_upwards [reaches.eventually small,reaches.eventually (parity_correct out good),
    reaches.eventually prints,reaches.eventually large,reaches.eventually (eventually_ge_atTop 3)]
    with m width yes generated budget shift
  let j := m/(2*C)
  have fit : u j ≤ m := by
    have hj : 3 ≤ j := shift
    calc
      u j ≤ C*(j+3) := width.2
      _ ≤ C*(j+j) := Nat.mul_le_mul_left _ (by omega)
      _ = j*(2*C) := by ring
      _ ≤ m := Nat.div_mul_le_self _ _
  have reads (x : List Bool) (len : x.length = m) : language (2*C) f x =
      address x (scalarBits (u j) (out j (oddWord j))) := by
    change address x (f (adjacency (x.length/(2*C)) (oddWord (x.length/(2*C))))) = _
    rw [len,generated]
  intro cheap
  have low := restrict_cost width.1 fit _ _ reads cheap
  have lim := (Nat.floor_mono (transfer hl ha m)).trans budget
  have even : Multi.ParityEdges.parity (oddWord j) = false :=
    (yes (oddWord j)).mp (fits_mono low lim)
  rw [odd_parity] at even
  cases even

theorem common_hardness (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    (uniform : Uniform out) (ha : 0 < a) (large : ∀ᶠ j in atTop, ⌊((dyadic j).n:ℝ)^a⌋₊ ≤ B j) :
    HardInE := by
  obtain ⟨f,printer,prints⟩ := uniform
  obtain ⟨time,cost⟩ := explicit_language out hC small good printer prints ha large
  exact ⟨_,time,a/(2*C:ℕ),by positivity,cost⟩

/-- Theorem 12, uniform common-budget consequence for adaptive edge ORs. -/
theorem adaptive_E (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    (uniform : Uniform out) (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (rows : AdaptiveRows out p) : HardInE :=
  common_hardness out hC small good uniform (half_pos he)
    (adaptive_budget out hC small good he queries rows)

/-- The same uniform consequence for fixed-depth AND/OR rows under the
    existing single-output parity correlation premise. -/
theorem depth_E (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    (uniform : Uniform out) (external : DepthDecay d R)
    (width : ∀ᶠ j in atTop, w j ≤ (dyadic j).n^C) (rows : DepthRows out w d) : HardInE :=
  common_hardness out hC small good uniform (by norm_num : (0:ℝ) < 1/2)
    (depth_budget out hC small good external width rows)

end Multi.Hard
