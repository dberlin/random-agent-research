module
public import GaussPointBit

@[expose] public section
namespace ThresholdCounting.Normal.Family.Read
open Counted ProductPanel Certified.Records

variable {I F : Type} {K : F → Type} {J : ∀ i, K i → Type}
  (io : Order I) (fo : Order F) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ) (xs : List (I → ℚ)) (i : F)

/-- The key is computed directly in the requested family's comparison
order. In particular we do not assume the publisher cached answer bits. -/
def row (table : Query) (j : Fin xs.length) : Counted Bool := do
  tick xs.length
  let key ← cmapM (fun k => do
    tick (4*(ko i).items.length)
    bit io (xs.get j) (js i k) (f i k) (a i k)) (ko i).items
  scan (ko i).items.length key table

/-- Pay for locating the requested family in each of the four dictionaries
before traversing the common list of rational points. -/
def ask (table : Query) : Counted ℚ := do
  tick (4*fo.items.length)
  EmpiricalAnswer.run (row io ko js f a xs i table)

theorem ask_val [∀ i k, Fintype (J i k)] (po : Order (K i → Bool))
    (event : (K i → Bool) → Bool) :
    (ask io fo ko js f a xs i (truth (ko i) po event)).val = eventFrequency xs.get
      (event ∘ comparisons (A:=fun _ : I => ℚ) eval (f i) (a i)) := by
  rw [ask,bind_val]
  apply EmpiricalAnswer.run_val (A:=fun _ : I => ℚ) xs.get
  intro j
  simp only [row,bind_val,cmapM_val,bit_val]
  exact scan_truth (ko i) po event (comparisons (A:=fun _ : I => ℚ) eval (f i) (a i) (xs.get j))

abbrev price (h m k t X : ℕ) := 4*h + EmpiricalAnswer.runB m
  (m+(k*(4*k+bitB X+1)+t*(4*k+8)))

theorem ask_cost (table : Query) {X : ℕ} {ε : ℚ}
    (hx : ∀ j : Fin xs.length, ∀ l, Fits (xs.get j l) X)
    (hg : gaussInputSize io (ko i) (js i) (f i) (a i) ε ≤ X)
    (hd : ∀ k j, (f i k j).degree ≤ X) :
    (ask io fo ko js f a xs i table).cost ≤
      price fo.items.length xs.length (ko i).items.length table.length X := by
  rw [ask,bind_cost,tick_cost]
  refine Nat.add_le_add le_rfl (EmpiricalAnswer.run_cost _ ?_)
  intro j
  rw [row,bind_cost,tick_cost,bind_cost]
  refine Nat.add_le_add le_rfl (Nat.add_le_add (cmapM_cost _ _ ?_) (scan_cost _ _ _))
  intro k _
  rw [bind_cost,tick_cost]
  exact Nat.add_le_add le_rfl (bit_price io _ (hx j)
    ((gis_io _ _ _ _ _ _).trans hg) _ _ _ ((gis_js _ _ _ _ _ _ k).trans hg)
    ((gis_a _ _ _ _ _ _ k).trans hg) (hd k) fun u => (gis_mono _ _ _ _ _ _ k u).trans hg)

end ThresholdCounting.Normal.Family.Read
