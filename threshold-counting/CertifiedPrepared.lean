module

public import CertifiedWidthCache
public import CertifiedPrint

@[expose] public section
namespace ThresholdCounting.Certified.Cache
open ProductPanel Counted Records

variable {I K : Type} {A : I → Type} {J : K → Type} [DecidableEq I] [Fintype I]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype K] [DecidableEq K]
    [∀ k, Fintype (J k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → RationalTable A d) (a : K → ℚ) (D U : K → ℕ) (he : 0 < ε)

/-- The width argument is the prepared dictionary, not a logarithm
recomputed on every panel access. The table run retains its read charges. -/
def program (b : K → ℕ) :=
  let L := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
  have h : tableInputSize w letters io ko js f a ε ≤ L := by unfold L; omega
  let G := tableSource letters io f a ((tis_io w letters io ko js f a ε).trans h)
    (fun i => (tis_letters w letters io ko js f a ε i).trans h)
    ((tis_bits w letters io ko js f a ε).trans (Nat.le_add_right _ (certificateSize D U)))
  have hD (i) : scalarBits (D i : ℚ) ≤ L := by
    have := certificate_le D U i
    unfold L
    omega
  (integer G D hD).cexecute w letters io ko (termOrder ko js) (options js) b he

def body (b : K → ℕ) : Counted (List Row) :=
  (program w letters io ko js f a D U he b).readout (emit letters io ko)

def computed := withWidths ko U (body w letters io ko js f a D U he)

/-- Complete aligned binary output after measured width preparation.
The extra pass adds at most one to the exponent and works at U=0. -/
theorem prepared_tables (hd : Clears (frac f a) D)
    (hu : ∀ y k, (scores (cleared (frac f a) D) y k).natAbs ≤ U k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let L := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
    let X := L + ⌈1/ε⌉₊ + PanelCost.size (fun i => extraBits (U i))
    let out := computed w letters io ko js f a D U he
    out.val = (publish w letters io ko js f a D U he).val ∧
      out.cost ≤ X^(2*(18620*2^d)+2) := by
  intro L X out
  have raw : tableInputSize w letters io ko js f a ε ≤ L := by unfold L; omega
  have big := (tis_two w letters io ko js f a ε).trans raw
  have hk := (tis_ko w letters io ko js f a ε).trans raw
  have widths (i : K) : extraBits (U i)+1 ≤ L := by
    have := certificate_le D U i
    unfold L
    omega
  have main := (publish_cost w letters io ko js f a D U he hd hu hw total).2.2.2.2
  have le : L ≤ X := by unfold X; omega
  obtain ⟨e,cost⟩ := withWidths_spec ko U (body w letters io ko js f a D U he) big hk widths
  refine ⟨e,cost.trans ?_⟩
  rw [Nat.add_comm]
  exact add_pass (big.trans le) main (Nat.pow_le_pow_left le 16)
    (by have := Nat.one_le_two_pow (n:=d); omega)

theorem prepared_growth {e : ℕ} (hd : Clears (frac f a) D)
    (hu : ∀ y k, (scores (cleared (frac f a) D) y k).natAbs ≤ U k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1)
    (growth : WidthGrowth U (2 * tableInputSize w letters io ko js f a ε + certificateSize D U) e) :
    let L := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U
    (computed w letters io ko js f a D U he).cost ≤
      (L + ⌈1/ε⌉₊)^((e+2)*(2*(18620*2^d)+2)) := by
  intro L
  have big : 2 ≤ L := (tis_two w letters io ko js f a ε).trans (by unfold L; omega)
  have hp := (growing_tables w letters io ko js f a D U he hd hu hw total growth).1
  exact (prepared_tables w letters io ko js f a D U he hd hu hw total).2.trans (growth_cost big hp)

end ThresholdCounting.Certified.Cache
