module

public import CertifiedFamilyEvent
public import MonoFamiliesCall

@[expose] public section
namespace ThresholdCounting.MonoFamilies.PacketRead
open Counted ProductPanel Certified Certified.Records Families EmpiricalAnswer

variable {I F : Type} [DecidableEq I] [Fintype I]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}
  (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
  (f : ∀ i k, J i k → Monomial I) (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
  (a : ∀ i, K i → ℚ) (ε : ℚ) (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool)

/-- One selected family only. Recover the word, evaluate its binary-power
monomials on the requested cube, then look up the answer in the event. -/
def accept (q : Query) (p : Packet) : Counted Bool := do
  let x ← restore (fun _ => boolRoster) io p
  let b ← Panel.fetch fo.items.length (cans c io (ko i) (js i) (f i) (hd i) (a i) ε x)
  let key ← cmapM (fun k => do tick (ko i).items.length; pure (b k)) (ko i).items
  scan (ko i).items.length key q

abbrev encode := Records.word (fun _ => boolRoster) io

lemma accept_val (x : I → Bool) :
    (accept c io ko js fo f hd a ε i (truth (ko i) po event) (encode io x)).val =
      event (comparisons (Monomial.value c) (f i) (a i) x) := by
  simp only [accept,encode,bind_val,restore_word,Panel.fetch,cans_val,cmapM_val,pure_val]
  exact scan_truth _ _ _ _

lemma accept_price {Y : ℕ} (h : monoInputSize io (ko i) (js i) (f i) (a i) ε ≤ Y)
    (q : Query) (hq : q.length ≤ Y) (x : I → Bool) :
    (accept c io ko js fo f hd a ε i q (encode io x)).cost ≤ Records.readPrice Y fo.items.length := by
  have hk := (mis_ko io (ko i) (js i) (f i) (a i) ε).trans h
  have hv := (mis_io io (ko i) (js i) (f i) (a i) ε).trans h
  have big := (mis_two io (ko i) (js i) (f i) (a i) ε).trans h
  have ha : ∀ _ : I, boolRoster.items.length ≤ Y := fun _ => big
  have cost := (cans_cost c io (ko i) (js i) (f i) (hd i) (a i) ε x).trans (Nat.pow_le_pow_left h _)
  simp only [accept,encode,bind_cost,restore_word,Panel.fetch]
  refine Nat.add_le_add (restore_price (fun _ => boolRoster) io (io.length.le.trans hv) ha x)
    (Nat.add_le_add (Nat.add_le_add le_rfl cost) (Nat.add_le_add ?_ ?_))
  · refine (cmapM_cost _ _ (c:=Y) ?_).trans (Nat.mul_le_mul_right _ hk)
    intro k _
    simpa only [bind_cost,tick_cost,pure_cost,Nat.add_zero] using hk
  · exact (scan_cost _ _ _).trans (Nat.mul_le_mul hq (by omega))

def ask (q : Query) (xs : List Packet) := fraction xs (accept c io ko js fo f hd a ε i q)

lemma ask_val (xs : List (I → Bool)) :
    (ask c io ko js fo f hd a ε i (truth (ko i) po event) (xs.map (encode io))).val =
      eventFrequency xs.get (event ∘ comparisons (Monomial.value c) (f i) (a i)) := by
  rw [ask,fraction_val,List.length_map,List.map_map]
  conv_lhs => arg 1; rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
  rw [Finset.sum_div,eventFrequency]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply,accept_val]
  split <;> simp

end ThresholdCounting.MonoFamilies.PacketRead
