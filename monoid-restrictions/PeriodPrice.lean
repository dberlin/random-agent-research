module

public import Aligned
public import Chart

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset Components

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Toggling adds to the baseline weight on a zero patch and subtracts on a one patch. -/
private theorem toggle_shift (p : ℕ) (U : Finset I) (x : I → Bool)
    (flat : ∃ b, ∀ i ∈ U, x i = b) :
    ∃ σ : Equiv.Perm (ZMod p), ∀ B ⊆ U, σ ↑B.card = ↑(bits (toggle x B)).card := by
  obtain ⟨b, hb⟩ := flat
  cases b with
  | false =>
    refine ⟨Equiv.addLeft ↑(bits x).card, ?_⟩
    intro B sub
    have disj : Disjoint (bits x) B := by
      refine disjoint_left.mpr fun i hi h => ?_
      simp [bits, hb i (sub h)] at hi
    have eq : bits (toggle x B) = bits x ∪ B := by
      ext i
      by_cases h : i ∈ B
      · simp [bits, toggle, h, hb i (sub h)]
      · simp [bits, toggle, h]
    rw [eq, card_union_of_disjoint disj, Nat.cast_add]
    rfl
  | true =>
    refine ⟨Equiv.subLeft ↑(bits x).card, ?_⟩
    intro B sub
    have incl : B ⊆ bits x := fun i h => mem_filter.mpr ⟨mem_univ _, hb i (sub h)⟩
    have eq : bits (toggle x B) = bits x \ B := by
      ext i
      by_cases h : i ∈ B
      · simp [bits, toggle, h, hb i (sub h)]
      · simp [bits, toggle, h]
    rw [eq, Equiv.subLeft_apply, sub_eq_iff_eq_add, ← Nat.cast_add,
      card_sdiff_add_card_eq_card incl]

/-- Every measured pair is a chart coordinate, even when different labels give
identical weights on the free sites. No support restriction on the labels is needed. -/
theorem periodic_price {e p : ℕ} (U : Finset I) (Q : Finset (ℕ × Finset I)) (x : I → Bool)
    (flat : ∃ b, ∀ i ∈ U, x i = b) (he : 0 < e) (hp : 0 < p) (cop : Nat.Coprime e p)
    (orders : ∀ q ∈ Q, q.1 ∣ e) (f : ZMod p → Bool) (live : ∃ a b, f a ≠ f b)
    (dec : ∀ B ⊆ U, ∀ C ⊆ U, (∀ q ∈ Q, reading q B = reading q C) →
      f ↑(bits (toggle x B)).card = f ↑(bits (toggle x C)).card) :
    U.card < e*(e*Q.card+1)+(p-1) := by
  obtain ⟨σ, shift⟩ := toggle_shift p U x flat
  let j : U ↪ I := Function.Embedding.subtype _
  have inside (B : Finset U) : B.map j ⊆ U := fun _ h => B.property_of_mem_map_subtype h
  let reply (B : Finset U) (q : Q) := reading q.val (B.map j)
  let out (B : Finset U) := f ↑(bits (toggle x (B.map j))).card
  have factor : Function.FactorsThrough out reply := by
    intro B C same
    exact dec _ (inside B) _ (inside C) (fun q hq => congrFun same ⟨q, hq⟩)
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp factor
  rw [← Fintype.card_coe U, ← Fintype.card_coe Q]
  refine SymmetricPeriods.chart_size hp he cop f live σ (fun q : Q => q.val.1)
    (fun q => orders _ q.property) (fun q (i : U) => if i.val ∈ q.val.2 then 1 else 0) g ?_
  intro B
  calc
    _ = out B := by rw [← card_map j, shift _ (inside B)]
    _ = g (reply B) := congrFun hg B
    _ = _ := by
      apply congrArg g
      funext q
      change reading q.val (B.map j) = _
      have count := sum_map B j (fun i => if i ∈ q.val.2 then (1 : ℕ) else 0)
      rw [sum_boole, Nat.cast_id, filter_mem_eq_inter] at count
      exact congrArg (· % q.val.1) count

#check periodic_price
#print axioms periodic_price
end MonoidRestrictions.Physical
