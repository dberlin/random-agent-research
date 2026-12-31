module
public import GaussFamilyBank

@[expose] public section
namespace ThresholdCounting.Normal.Family
open Counted Finset ProductPanel
noncomputable section

variable {I : Type} [DecidableEq I] (io : Order I) {n : ℕ} (g : Grid n)

/-- Read the selected symbol from the word dictionary and the rational
    point from the grid dictionary, then pay for all copied bits. -/
def copyPoint (w : I → Fin n) : Counted (I → ℚ) :=
  Clear.build (β:=fun _ : I => ℚ) (fun _ => 0) (fun i => do
    tick (io.items.length+n)
    let x := g.point (w i)
    tick (scalarBits x)
    pure x) io.items

lemma copyPoint_val (w : I → Fin n) : (copyPoint io g w).val = rationalLift g w := by
  simp only [copyPoint,Clear.build_val,bind_val,pure_val]
  rfl

/-- `FamilyStored` emits the most recent word first. Restore chronological
    order, measuring the list by traversal rather than assuming its length. -/
def publish (xs : List (I → Fin n)) : Counted (List (I → ℚ)) := do
  let ys ← cmapM (copyPoint io g) xs
  tick (lengthScan ys.length + ys.length)
  pure ys.reverse

lemma publish_val {m : ℕ} (xs : Fin m → I → Fin n) :
    (publish io g (List.ofFn xs).reverse).val = List.ofFn (rationalLift g ∘ xs) := by
  simp only [publish,bind_val,pure_val,cmapM_val,copyPoint_val,List.map_reverse,List.map_ofFn,
    List.reverse_reverse]

private lemma copy_bound {A v m X : ℕ} (big : 2 ≤ X) (ha : A ≤ X) (hv : v ≤ X) (hm : m ≤ X^10) :
    m*(v*(v + mS A + (2*(midS A+1) + 0) + 2)+1) + (lengthScan m + m + 0) ≤ X^64 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 A 1 0 := ⟨by simpa using ha⟩
  have : Pw X 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw X 1 m 10 0 := ⟨by simpa using hm⟩
  exact Pw.bound1 X _ big (by decide)

lemma publish_cost {A X : ℕ} (hA : 0 < A) (xs : List (I → Fin (cells A)))
    (big : 2 ≤ X) (ha : A ≤ X) (hv : io.items.length ≤ X) (hm : xs.length ≤ X^10) :
    (publish io (grid hA) xs).cost ≤ X^64 := by
  have bound (w : I → Fin (cells A)) :
      (copyPoint io (grid hA) w).cost ≤
        io.items.length*(io.items.length + mS A + (2*(midS A+1) + 0) + 2) := by
    unfold copyPoint
    refine Clear.build_cost _ _ _ (fun i => ?_)
    simp only [bind_cost,tick_cost,pure_cost]
    exact Nat.add_le_add le_rfl (Nat.add_le_add (fits_point hA (w i)).bits le_rfl)
  simp only [publish,bind_cost,cmapM_val,List.length_map,tick_cost,pure_cost]
  exact (Nat.add_le_add (cmapM_cost _ _ (fun w _ => bound w)) le_rfl).trans
    (copy_bound big ha hv hm)

end
end ThresholdCounting.Normal.Family
