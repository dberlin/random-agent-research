module

public import ClockModel

@[expose] public section
namespace ThresholdCounting.Counted

/-- Run a dependent continuation on the value actually returned by the
first computation. Equality to the specification is used only for types. -/
def feed {α : Type} (β : α → Type) (input : Counted α) {expected : α}
    (h : input.val = expected) (next : ∀ a, Counted (β a)) : Counted (β expected) :=
  let y := next input.val
  ⟨h ▸ y.val, input.cost + y.cost⟩

lemma feed_val {α : Type} (β : α → Type) (input : Counted α) {expected : α}
    (h : input.val = expected) (next : ∀ a, Counted (β a)) :
    (feed β input h next).val = (next expected).val := by
  subst expected; rfl

lemma feed_cost {α : Type} (β : α → Type) (input : Counted α) {expected : α}
    (h : input.val = expected) (next : ∀ a, Counted (β a)) :
    (feed β input h next).cost = input.cost + (next expected).cost := by
  subst expected; rfl

end ThresholdCounting.Counted
