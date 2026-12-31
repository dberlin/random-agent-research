module

public import GcostBudget
public import GcostMainSolve

@[expose] public section

/-! Store the weight, sign and guarded vector together in roster order. Each
coordinate scan streams those entries, rather than indexing three update tables. -/
namespace ThresholdCounting.Gcost
open Counted ProductPanel
noncomputable section

structure MixEntry (Ω : Type) where
  weight : ℚ
  negative : Bool
  vector : Ω → ℚ

variable {Ω P : Type} {A : P → Type} {U : ℕ}

def makeEntry (read : ℕ) (w : Counted ℚ) (b : Counted Bool) (v : Counted (Ω → ℚ)) :
    Counted (MixEntry Ω) := do
  tick (1 + read)
  let a ← w
  let s ← b
  let z ← v
  pure ⟨a, s, z⟩

lemma makeEntry_bound {read : ℕ} {w : Counted ℚ} {b : Counted Bool} {v : Counted (Ω → ℚ)}
    (hu : 2 ≤ U) (hr : read ≤ U) (hw : w.cost ≤ U) (hb : b.cost ≤ U) (hv : v.cost ≤ U) :
    (makeEntry read w b v).cost ≤ U^4 := by
  simp only [makeEntry, bind_cost, tick_cost, pure_cost]
  have h : 8 * U ≤ U^4 := by
    rw [show 4 = 3 + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right U (Nat.pow_le_pow_left hu 3)
  omega

variable [Fintype Ω]

/-- One visited entry and one lookup in the stored vector. -/
def entryTerm (y : Ω) (e : MixEntry Ω) : Counted ℚ := do
  tick (1 + Fintype.card Ω)
  let w ← if e.negative then cneg e.weight else pure e.weight
  cmul w (e.vector y)

private lemma entry_bound (e : MixEntry Ω) (y : Ω) (hk : Fintype.card Ω ≤ U)
    (hw : Fits e.weight U) (hv : Fits (e.vector y) U) :
    (entryTerm y e).cost ≤ 1 + U + (opB U + opB U) ∧ Fits (entryTerm y e).val (U+U) := by
  by_cases h : e.negative = true <;> simp only [entryTerm, h, ↓reduceIte]
  · exact ⟨Nat.add_le_add (Nat.add_le_add_left hk 1)
      (Nat.add_le_add (opCost_fits hw Fits.zero) (opCost_fits hw.neg hv)), hw.neg.mul hv⟩
  · exact ⟨Nat.add_le_add (Nat.add_le_add_left hk 1)
      (Nat.add_le_add (Nat.zero_le _) (opCost_fits hw hv)), hw.mul hv⟩

variable [DecidableEq Ω]

def rosterMix (o : ProductPanel.Order (Σ p, A p)) (make : ∀ p, A p → Counted (MixEntry Ω)) :
    Counted (Ω → ℚ) := do
  let entries ← cmapM (fun k => make k.1 k.2) o.items
  ctotal 0 fun y => csum (entryTerm y) entries

theorem rosterMix_val [Fintype P] [∀ p, Fintype (A p)] (o : ProductPanel.Order (Σ p, A p))
    (make : ∀ p, A p → Counted (MixEntry Ω)) :
    (rosterMix o make).val = SignedLaw.mixture (fun p a => (make p a).val.weight)
      (fun p a => (make p a).val.negative) (fun p a => (make p a).val.vector) := by
  funext y
  simp only [rosterMix, bind_val, cmapM_val, ctotal_val, csum_val, List.map_map]
  rw [Order.sum_eq', Fintype.sum_sigma, SignedLaw.mixture]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
  cases h : (make p a).val.negative <;> simp [entryTerm, h]

abbrev mixBits (U : ℕ) := (U + U + 1) * U
set_option synthInstance.maxSize 10000 in
theorem rosterMix_bound (o : ProductPanel.Order (Σ p, A p))
    (make : ∀ p, A p → Counted (MixEntry Ω))
    (hu : 2 ≤ U) (hlen : o.items.length ≤ U) (hk : Fintype.card Ω ≤ U)
    (hc : ∀ p a, (make p a).cost ≤ U^4)
    (hw : ∀ p a, Fits (make p a).val.weight U)
    (hv : ∀ p a y, Fits ((make p a).val.vector y) U) :
    (rosterMix o make).cost ≤ U^40 ∧ ∀ y, Fits ((rosterMix o make).val y) (mixBits U) := by
  let f := fun k : Σ p, A p => make k.1 k.2
  let entries := (cmapM f o.items).val
  have hl : entries.length ≤ U := by simpa only [entries, cmapM_val, List.length_map] using hlen
  have he (y : Ω) (e : MixEntry Ω) (h : e ∈ entries) :
      (entryTerm y e).cost ≤ 1 + U + (opB U + opB U) ∧ Fits (entryTerm y e).val (U+U) := by
    rw [show entries = o.items.map (fun k => (f k).val) from cmapM_val _ _] at h
    obtain ⟨⟨p, a⟩, _, rfl⟩ := List.mem_map.mp h
    exact entry_bound _ _ hk (hw p a) (hv p a y)
  constructor
  · have hmake := (cmapM_cost f o.items (c := U^4) (fun k _ => hc k.1 k.2)).trans
      (Nat.mul_le_mul_right _ hlen)
    have hsum := ctotal_cost (0 : ℚ) (fun y => csum (entryTerm y) entries)
      (fun y => csum_cost' _ _ hl (fun e h => (he y e h).1) (fun e h => (he y e h).2))
    have : Fact (2 ≤ U) := ⟨hu⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have := pw_of_le (le_refl U)
    have := pw_of_le hk
    exact (Nat.add_le_add hmake hsum).trans (Pw.bound1 U _ hu (by decide))
  · intro y
    simp only [rosterMix, bind_val, ctotal_val]
    exact csum_fits' _ entries hl (fun e h => (he y e h).2)

#print axioms rosterMix_val
#print axioms rosterMix_bound
end
end ThresholdCounting.Gcost
