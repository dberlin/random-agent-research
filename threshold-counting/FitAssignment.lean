module
public import FitPool
public import FitWalk

/-!
# Assigning retained observations to walk vertices

Number the vertices and retained indices in any order. Complete cycles alone
supply enough agreeing observations outside each hyperplane. Only the choice
of sampled indices uses the pool; the residual test still uses every row.
-/

@[expose] public section
namespace ThresholdCounting.ImplicitRecovery
open Finset Matrix

variable {V G ρ ι τ : Type*} {h m : ℕ}

/-- Assign vertex number `j` to pool position `j % m`. The two numberings
are inputs, independent of the response and proposed fit. -/
def cyclicAssignment (number : V ≃ Fin h) (order : ρ ≃ Fin m) (hm : 0 < m) (v : V) : ρ :=
  order.symm ⟨(number v).val % m, Nat.mod_lt _ hm⟩

/-- In each full cycle every selected position contributes a distinct vertex.
The last, possibly incomplete, cycle is not needed. -/
theorem cyclicAssignment_count [Fintype V] [Fintype ρ] (number : V ≃ Fin h)
    (order : ρ ≃ Fin m) (hm : 0 < m) (p : ρ → Prop) [DecidablePred p] :
    h / m * (univ.filter p).card ≤
      (univ.filter fun v => p (cyclicAssignment number order hm v)).card := by
  let place (i : ρ) (j : Fin (h / m)) : V :=
    number.symm ⟨(order i).val + m * j.val, by
      calc
        _ < m + m * j.val := Nat.add_lt_add_right (order i).isLt _
        _ = m * (j.val + 1) := by rw [Nat.mul_succ, add_comm]
        _ ≤ m * (h / m) := Nat.mul_le_mul_left _ j.isLt
        _ ≤ h := Nat.mul_div_le _ _⟩
  have pos (i : ρ) (j : Fin (h / m)) :
      (number (place i j)).val = (order i).val + m * j.val := by
    simp only [place, Equiv.apply_symm_apply]
  have row (i : ρ) (j : Fin (h / m)) : cyclicAssignment number order hm (place i j) = i := by
    apply order.injective
    apply Fin.ext
    simp only [cyclicAssignment, Equiv.apply_symm_apply, pos, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (order i).isLt]
  have cycle (i : ρ) (j : Fin (h / m)) : (number (place i j)).val / m = j.val := by
    rw [pos, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (order i).isLt, zero_add]
  let embed (a : Fin (h / m) × {i // p i}) : {v // p (cyclicAssignment number order hm v)} :=
    ⟨place a.2.val a.1, by rw [row]; exact a.2.property⟩
  have hi : Function.Injective embed := by
    rintro ⟨j, i⟩ ⟨k, l⟩ he
    have e : place i.val j = place l.val k := congrArg Subtype.val he
    exact Prod.ext (Fin.ext (by rw [← cycle i.val j, e, cycle]))
      (Subtype.ext (by rw [← row i.val j, e, row]))
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] using
    Fintype.card_le_of_injective embed hi

variable [DecidableEq ι] [Fintype ι] [Fintype τ]
  {M : Matrix ι τ ℚ} {f : ι → ℚ} {u : ℕ} {x : τ → ℚ}

section Assignment
open scoped Classical

/-- In positive dimension even one nonzero normal forces more than `u`
retained indices. In particular cycling never needs a default observation. -/
theorem retainedPool_pos [Nonempty τ] (hp : Pass M f u x) (hg : GoodOutside M f u x)
    (is : List ι) (hall : ∀ i, i ∈ is) : 0 < (retainedPool M u is).card := by
  have h := retainedPool_outside hp hg is hall 1 one_ne_zero
  exact (Nat.zero_le u).trans_lt (h.trans_le (card_filter_le _ _))

variable [Fintype V] [Nonempty τ]

/-- The retained good count and the pool size bound absorb the factor of
at most two lost by discarding the partial cycle. -/
theorem retainedPool_outsideFraction (hp : Pass M f u x) (hg : GoodOutside M f u x)
    (is : List ι) (hall : ∀ i, i ∈ is) (number : V ≃ Fin (Fintype.card V))
    (order : ↥(retainedPool M u is) ≃ Fin (retainedPool M u is).card)
    (hh : (retainedPool M u is).card ≤ Fintype.card V) :
    let idx := Subtype.val ∘ cyclicAssignment number order (retainedPool_pos hp hg is hall)
    OutsideFraction (fun v k => (M (idx v) k : ℝ))
      {v | (M *ᵥ x) (idx v) = f (idx v)} (4 * Fintype.card τ) := by
  intro idx z hz
  let P := retainedPool M u is
  let q := Fintype.card V / P.card
  let good (i : P) := (M *ᵥ x) i.val = f i.val ∧ (∑ k, (M i.val k : ℝ) * z k) ≠ 0
  have hm := retainedPool_pos hp hg is hall
  have hq : 0 < q := Nat.div_pos hh hm
  obtain ⟨hsize, _, hout⟩ := retainedPool_spec hp hg is hall
  have hw : u + 1 ≤ (univ.filter good).card := hout z hz
  calc
    _ ≤ P.card * (q + 1) := (Nat.lt_mul_div_succ _ hm).le
    _ ≤ (Fintype.card τ * (2 * (u + 1))) * (2 * q) :=
      Nat.mul_le_mul (hsize.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)
    _ = 4 * Fintype.card τ * (q * (u + 1)) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      refine ((Nat.mul_le_mul_left q hw).trans
        (cyclicAssignment_count number order hm good)).trans (card_le_card ?_)
      intro v hv
      simpa only [mem_filter, Set.mem_ofPred_eq, good, idx, Function.comp_apply] using hv

/-- Search the *original* rational observations using only the retained pool
for sampling. Normalization and contraction are the remaining analytic inputs. -/
theorem retained_walk_search [DecidableEq τ] [Fintype G] {step : V → G → V}
    (hp : Pass M f u x) (hg : GoodOutside M f u x) (is : List ι) (hall : ∀ i, i ∈ is)
    (number : V ≃ Fin (Fintype.card V))
    (order : ↥(retainedPool M u is) ≃ Fin (retainedPool M u is).card)
    (hh : (retainedPool M u is).card ≤ Fintype.card V)
    (hc : WalkContraction step (Fintype.card τ)) {p : ℕ} (hG : Fintype.card G = p ^ 2) :
    let idx := Subtype.val ∘ cyclicAssignment number order (retainedPool_pos hp hg is hall)
    WalkNormalization (fun v k => (M (idx v) k : ℝ)) →
      x ∈ walkSearch step idx M f u ∧ (∀ a ∈ walkSearch step idx M f u, Pass M f u a) ∧
      Fintype.card (V × (Fin (Fintype.card τ) → G)) = Fintype.card V * p ^ (2 * Fintype.card τ) := by
  intro idx hn
  have : Nonempty V := Fintype.card_pos_iff.mp ((retainedPool_pos hp hg is hall).trans_le hh)
  exact walk_search (idx := idx) hp hn hc
    (retainedPool_outsideFraction hp hg is hall number order hh) hG

end Assignment

section Small
variable [DecidableEq τ]

/-- No graph is needed in dimension zero or with at most one retained index.
Test the empty vector directly, or try the only possible tuple, if present. -/
def smallPoolSearch (M : Matrix ι τ ℚ) (f : ι → ℚ) (u : ℕ) (is : List ι) : Finset (τ → ℚ) :=
  if Fintype.card τ = 0 then
    if hammingNorm (M *ᵥ 0 - f) ≤ u then {0} else ∅
  else (retainedPool M u is).biUnion fun i => (walkCandidate M f u (fun _ => i)).toFinset

theorem smallPoolSearch_pass {is : List ι} (hx : x ∈ smallPoolSearch M f u is) : Pass M f u x := by
  unfold smallPoolSearch at hx
  split at hx
  · split at hx
    · next hp => exact (mem_singleton.mp hx).symm ▸ hp
    · exact absurd hx (notMem_empty _)
  · obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact walkCandidate_pass (Option.mem_toFinset.mp h)

/-- In dimension zero the unique vector is tested without extracting a pool. -/
theorem smallPoolSearch_zero (ht : Fintype.card τ = 0) (is : List ι) :
    x ∈ smallPoolSearch M f u is ↔ Pass M f u x := by
  have : IsEmpty τ := Fintype.card_eq_zero_iff.mp ht
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  rw [smallPoolSearch, ite_eq_left ht, Pass]
  split <;> simp_all

/-- At positive dimension the empty pool contradicts the outside guarantee.
For a singleton its row agrees and misses every hyperplane, so the constant
sample tuple has full rank. The zero-dimensional case needs only `Pass`. -/
theorem small_pool_search (hp : Pass M f u x) (hg : GoodOutside M f u x)
    (is : List ι) (hall : ∀ i, i ∈ is)
    (hs : Fintype.card τ = 0 ∨ (retainedPool M u is).card ≤ 1) :
    x ∈ smallPoolSearch M f u is ∧ ∀ a ∈ smallPoolSearch M f u is, Pass M f u a := by
  refine ⟨?_, fun _ => smallPoolSearch_pass⟩
  by_cases ht : Fintype.card τ = 0
  · exact (smallPoolSearch_zero ht is).mpr hp
  · rw [smallPoolSearch, ite_eq_right ht]
    have : Nonempty τ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ht)
    obtain ⟨i, hi⟩ := card_pos.mp (retainedPool_pos hp hg is hall)
    have outside (z : τ → ℝ) (hz : z ≠ 0) :
        (M *ᵥ x) i = f i ∧ (∑ k, (M i k : ℝ) * z k) ≠ 0 := by
      obtain ⟨j, hj⟩ := card_pos.mp ((Nat.zero_le u).trans_lt
        (retainedPool_outside hp hg is hall z hz))
      obtain ⟨hj, he⟩ := mem_filter.mp hj
      exact (card_le_one_iff.mp (hs.resolve_left ht) hj hi) ▸ he
    let A : Matrix (Fin (Fintype.card τ)) τ ℝ := Matrix.of fun _ k => (M i k : ℝ)
    have hinj : Function.Injective A.mulVec := by
      intro a b hab
      by_contra h
      have he : A *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
      exact (outside _ (sub_ne_zero.mpr h)).2 (congrFun he ⟨0, Fintype.card_pos⟩)
    have hind : LinearIndependent ℝ A.row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← rank_eq_finrank_span_row,
        rank_eq_finrank_span_cols, Fintype.card_fin]
      exact linearIndependent_iff_card_eq_finrank_span.mp (mulVec_injective_iff.mp hinj)
    exact mem_biUnion.mpr ⟨i, hi, Option.mem_toFinset.mpr
      (walkCandidate_of_equations hp hind (fun _ => (outside 1 one_ne_zero).1))⟩

end Small
end ThresholdCounting.ImplicitRecovery
