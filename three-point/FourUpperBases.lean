module
public import FourUpperCore

@[expose] public section
namespace ThreePoint.Four.Construction
open Finset
open scoped Classical
noncomputable section

variable {I : Type} (w : Tag → Wire I) (hw : ∀ t, Avail [] (w t))

def budget (T : Finset Tag) : ℕ := 2 * T.card + fee T - 4

-- Two independent balanced columns need no check. In every proper subset of
-- the seven columns, three units per further column fit within the budget.
include hw in
theorem pair {T : Finset Tag} (hi : T ⊆ allTags) (ne : T ≠ allTags) (p q : Tag)
    (lo : {p, q} ⊆ T) (count : ({p, q} : Finset Tag).card = 2)
    (full : ∀ x y : Bool, ∃ j, x = val p j ∧ y = val q j)
    (pred : Predicts {p, q} allTags) : Checks (test w T) (budget T) := by
  have base : Checks (test w {p, q}) 0 := by
    left
    intro u
    simpa [test] using full (w p u) (w q u)
  apply (extend w hw base pred lo hi).mono
  have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hi, ne⟩)
  rw [show allTags.card = 7 by decide] at h
  unfold budget fee
  omega

-- With just one balanced split, keep one singleton on each side. The two
-- implications from those singletons are all that the base needs.
def splitTest (p x y : Bool) : Bool := (!x || p) && (!y || !p)

include hw in
theorem splitBase {T U : Finset Tag} (hi : T ⊆ U) (p a b : Tag)
    (lo : {p, a, b} ⊆ T) (count : ({p, a, b} : Finset Tag).card = 3)
    (small : U.card = 5) (even : (U.filter fun t => ¬ oddTag t = true).card = 1)
    (exactly : ∀ x y z : Bool, (∃ j, x = val p j ∧ y = val a j ∧ z = val b j) ↔
      splitTest x y z = true) (pred : Predicts {p, a, b} U) :
    Checks (test w T) (budget T) := by
  have eq : test w {p, a, b} = fun u => splitTest (w p u) (w a u) (w b u) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simpa [test] using exactly (w p u) (w a u) (w b u)
  have base : Checks (test w {p, a, b}) 4 := by
    rw [eq]
    exact .inr ⟨_, combine (· && ·)
      (combine (fun x y => !x || y) (free (hw a)) (free (hw p)))
      (combine (fun x y => !x || !y) (free (hw b)) (free (hw p))), le_rfl⟩
  apply (extend w hw base pred lo hi).mono
  have h := card_le_card hi
  have l := card_le_card lo
  have e := card_le_card (filter_subset_filter (fun t => ¬ oddTag t = true) hi)
  have partition := card_filter_add_card_filter_not (s := T) (fun t => oddTag t = true)
  unfold budget fee
  omega

def atMostOne (x y z : Bool) : Bool := !((x && y) || ((x || y) && z))

include hw in
theorem three (a b c : Tag) (cost : budget {a, b, c} = 5)
    (exactly : ∀ x y z : Bool, (∃ j, x = val a j ∧ y = val b j ∧ z = val c j) ↔
      atMostOne x y z = true) : Checks (test w {a, b, c}) (budget {a, b, c}) := by
  have eq : test w {a, b, c} = fun u => atMostOne (w a u) (w b u) (w c u) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simpa [test] using exactly (w a u) (w b u) (w c u)
  rw [eq, cost]
  exact .inr ⟨_, combine (fun x y => !(x || y))
    (combine (· && ·) (free (hw a)) (free (hw b)))
    (combine (· && ·) (combine (· || ·) (free (hw a)) (free (hw b))) (free (hw c))), le_rfl⟩

private def exactlyOne (a b c d : Bool) : Bool :=
  ((a ^^ b) ^^ (c ^^ d)) && (!(a && b) && !(c && d))

include hw in
theorem four : Checks (test w {A, B, C, D}) (budget {A, B, C, D}) := by
  have spec : ∀ a b c d : Bool, (∃ j, a = val A j ∧ b = val B j ∧ c = val C j ∧ d = val D j) ↔
      exactlyOne a b c d = true := by decide
  have eq : test w {A, B, C, D} = fun u => exactlyOne (w A u) (w B u) (w C u) (w D u) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simpa [test] using spec (w A u) (w B u) (w C u) (w D u)
  rw [eq, show budget {A, B, C, D} = 8 by decide]
  exact .inr ⟨_, combine (· && ·)
    (combine (· ^^ ·) (combine (· ^^ ·) (free (hw A)) (free (hw B)))
      (combine (· ^^ ·) (free (hw C)) (free (hw D))))
    (combine (· && ·) (combine (fun x y => !(x && y)) (free (hw A)) (free (hw B)))
      (combine (fun x y => !(x && y)) (free (hw C)) (free (hw D)))), le_rfl⟩

-- Checking all seven types separately would cost one gate too many. This
-- formula uses each literal twice and has thirteen binary gates.
private def sevenTest (a b c d p q r : Bool) : Bool :=
  ((r == (b ^^ c)) && (r == (!d && !a))) &&
  ((c == ((q || a) && !p)) && (b == ((!q || d) && p)))

set_option maxHeartbeats 1200000 in
private theorem sevenSpec : ∀ a b c d p q r : Bool,
    (∃ j, a = val A j ∧ b = val B j ∧ c = val C j ∧ d = val D j ∧
      p = val P j ∧ q = val Q j ∧ r = val R j) ↔ sevenTest a b c d p q r = true := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

include hw in
theorem seven : Checks (test w allTags) (budget allTags) := by
  have eq : test w allTags = fun u =>
      sevenTest (w A u) (w B u) (w C u) (w D u) (w P u) (w Q u) (w R u) := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simpa [test, allTags] using sevenSpec (w A u) (w B u) (w C u) (w D u) (w P u) (w Q u) (w R u)
  rw [eq, show budget allTags = 14 by decide]
  have leaf (t : Tag) := free (hw t)
  exact .inr ⟨_, combine (· && ·)
    (combine (· && ·)
      (combine (· == ·) (leaf R) (combine (· ^^ ·) (leaf B) (leaf C)))
      (combine (· == ·) (leaf R) (combine (fun x y => !x && !y) (leaf D) (leaf A))))
    (combine (· && ·)
      (combine (· == ·) (leaf C)
        (combine (fun x y => x && !y) (combine (· || ·) (leaf Q) (leaf A)) (leaf P)))
      (combine (· == ·) (leaf B)
        (combine (· && ·) (combine (fun x y => !x || y) (leaf Q) (leaf D)) (leaf P)))), le_rfl⟩

#check seven
#print axioms seven
end
end ThreePoint.Four.Construction
