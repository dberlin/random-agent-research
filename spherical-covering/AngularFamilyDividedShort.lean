module

public import AngularFamilyDividedTransfer

/-! The finite comparison ends at Taylor index 175. Retain index 176
in the spatial tensor for the external x multiplier, and all 208 possible
total degrees for the two successive synthetic divisions. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open Radial Finset Power
open Division (quotient)

def cut (f : ℕ → ℝ) (i : ℕ) := if i < 176 then f i else 0

def shortCorrection (k j : ℕ) (l a i : ℕ) :=
  let v := entry (factor c k j false)
  let m := cut (M (k+1) j)
  atom v (k-j) (shift 1 m) l a i - atom v (k-j+1) m l a i

def shortRawD (l a i : ℕ) :=
  atom (entry (factor [price] 0 0 false)) 0 (cut guide) l a i -
    atom (fun m => if m = 0 then 1 else 0) 0 (cut (M 0 0)) l a i +
    ∑ k ∈ range 31, ∑ j ∈ range (k+1),
      (atom (entry (factor h k j true)) (k-j) (cut (M (k+1) (j+1))) l a i -
       atom (entry (factor h k j false)) (k-j+1) (cut (M (k+1) j)) l a i - shortCorrection k j l a i)

def shortRawE (l a i : ℕ) :=
  ∑ k ∈ range 31, ∑ j ∈ range (k+1),
    (atom (entry (factor c k j false)) (k-j) (cut (M (k+1) (j+1))) l a i -
     atom (entry (factor b k j false)) (k-j) (cut (M k j)) l a i + theta*shortCorrection k j l a i)

def shortD (l : ℕ) := quotient 2.33 (quotient 2.33 (shortRawD l))
def shortE (l : ℕ) := quotient 2.33 (shortRawE l)

def ShortCharge (dr dx : ℕ) (p : Tensor) (q : Mid.Powers) : Prop :=
  (∑ l ∈ range 54, ∑ a ∈ range 208, ∑ j ∈ range 177,
    |p l a j-padded dr dx q l a j|) ≤ 0.022

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
