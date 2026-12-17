import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

namespace RestrictionEnvelope
open scoped Classical
variable {ι J : Type}

/-- A term is useful if some completion of the fixed coordinates names it. -/
def useful (name : (ι → Bool) → J) (r : ι → Bool × Bool) (j : J) : Prop :=
  ∃ y, name y = j ∧ ∀ i, (r i).1 = true → y i = (r i).2

variable [DecidableEq ι]

/-- Fix the whole support to the term's pattern. Already fixed bits on the
support agree with that pattern whenever the term is useful. -/
private def forceTerm (S : J → Finset ι) (b : J → ι → Bool)
    (r : ι → Bool × Bool) (j : J) (i : ι) : Bool × Bool :=
  if i ∈ S j then (true, b j i) else r i

/-- A completion witnessing usefulness extends the forced restriction.
Thus every term fully fixed by it lies at or after the original first hit. -/
private theorem forced_le [LinearOrder J] (name : (ι → Bool) → J)
    (S : J → Finset ι) (b : J → ι → Bool)
    (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    (first : ∀ x j, (∀ k ∈ S j, x k = b j k) → name x ≤ j)
    {r r' : ι → Bool × Bool} {j j' : J} (h : useful name r j)
    (he : forceTerm S b r j = forceTerm S b r' j') : j ≤ j' := by
  obtain ⟨y, hy, ext⟩ := h
  have pattern := hit y
  rw [hy] at pattern
  have agree : ∀ i, (forceTerm S b r j i).1 = true → y i = (forceTerm S b r j i).2 := by
    intro i
    by_cases hi : i ∈ S j
    · simpa [forceTerm, hi] using pattern i hi
    · simpa [forceTerm, hi] using ext i
  rw [he] at agree
  rw [← hy]
  apply first
  intro i hi
  simpa [forceTerm, hi] using agree i

/-- The three marks are unchanged, forced from live false, forced from live true. -/
private def mark (v : Bool × Bool) : Option Bool :=
  if v.1 then none else some v.2

private def restore (c : Bool) : Option Bool → Bool × Bool
  | none => (true, c)
  | some v => (false, v)

private theorem restore_mark (v : Bool × Bool) (c : Bool) (h : v.1 = true → v.2 = c) :
    restore c (mark v) = v := by
  rcases v with ⟨flag, bit⟩
  cases flag <;> simp_all [mark, restore]

omit [DecidableEq ι] in
private theorem recover_position (name : (ι → Bool) → J) (S : J → Finset ι)
    (b : J → ι → Bool) (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    {r : ι → Bool × Bool} {j : J} (h : useful name r j) (i : ι) (hi : i ∈ S j) :
    restore (b j i) (mark (r i)) = r i := by
  obtain ⟨y, hy, ext⟩ := h
  apply restore_mark
  intro hfix
  have pattern := hit y
  rw [hy] at pattern
  exact (ext i hfix).symm.trans (pattern i hi)

variable [Fintype ι] [Fintype J] [LinearOrder J]

/-- A first-hit rule with term width at most `w` has at most `3^w` useful
terms on average under the uniform two-bit-per-coordinate restriction law. -/
theorem useful_bound (name : (ι → Bool) → J) (S : J → Finset ι) (b : J → ι → Bool)
    {w : ℕ} (width : ∀ j, (S j).card ≤ w)
    (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    (first : ∀ x j, (∀ k ∈ S j, x k = b j k) → name x ≤ j) :
    Fintype.card {z : (ι → Bool × Bool) × J // useful name z.1 z.2} ≤
      Fintype.card (ι → Bool × Bool) * 3^w := by
  let slot (j : J) : ↥(S j) ↪ Fin w :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using width j))
  let marks (r : ι → Bool × Bool) (j : J) : Fin w → Option Bool :=
    Function.extend (slot j) (fun i => mark (r i)) (fun _ => none)
  have read_mark (r : ι → Bool × Bool) (j : J) (i : ↥(S j)) :
      marks r j (slot j i) = mark (r i) :=
    (slot j).injective.extend_apply _ _ i
  let encode (z : {z : (ι → Bool × Bool) × J // useful name z.1 z.2}) :=
    (forceTerm S b z.val.1 z.val.2, marks z.val.1 z.val.2)
  have inj : Function.Injective encode := by
    rintro ⟨⟨r, j⟩, hj⟩ ⟨⟨r', j'⟩, hj'⟩ he
    change useful name r j at hj
    change useful name r' j' at hj'
    change (forceTerm S b r j, marks r j) = (forceTerm S b r' j', marks r' j') at he
    obtain ⟨hf, hm⟩ := Prod.mk.inj he
    have same : j = j' := le_antisymm (forced_le name S b hit first hj hf)
      (forced_le name S b hit first hj' hf.symm)
    subst j'
    apply Subtype.ext
    suffices r = r' by simp [this]
    funext i
    by_cases hi : i ∈ S j
    · have e := congrFun hm (slot j ⟨i, hi⟩)
      rw [read_mark, read_mark] at e
      exact (recover_position name S b hit hj i hi).symm.trans
        ((congrArg (restore (b j i)) e).trans (recover_position name S b hit hj' i hi))
    · simpa [forceTerm, hi] using congrFun hf i
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fin] using Fintype.card_le_of_injective encode inj

#print axioms useful_bound
end RestrictionEnvelope
