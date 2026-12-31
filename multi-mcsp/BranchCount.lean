module

public import BranchHistory
import all BranchSteps
import all BranchProjection
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec CoverScan Classical Finset

def pool (L : List Entry) (P : ℕ → Prop) :=
  (range L.length).filter fun i => ∃ hi : i < L.length, P L[i].level

def options (w : Writer) (n d t : ℕ) (L : List Entry) :=
  (range L.length ×ˢ range L.length).filter fun r => Choose w n d t L r.1 r.2

/-- Quantitative branching of the emitted bitmap on an arbitrary
    accepted prefix. No other history at the same depth is enumerated. -/
theorem available {w : Writer} {n d t : ℕ} {r : List Entry} (ok : Correct w)
    (ac : Accepted w n d r) (hd : 2 ≤ d) (bound : ∀ v ∈ r, v.level ≤ t) :
    let saturated := 2 * (r.length - n) / d
    let left := pool r (fun i => i = t-1)
    let right := pool r (fun i => i ≤ t-2)
    (left.card - saturated) * (right.card - saturated - 4*(2^t)^2*d^(2*t)) ≤
      (options w n d t r).card := by
  obtain ⟨L,inv,rfl⟩ := lift_prefix ok ac
  have height (i : ℕ) (hi : i < L.length) : L[i].layer ≤ t :=
    bound _ (List.mem_map.mpr ⟨L[i],List.getElem_mem hi,rfl⟩)
  have sense (p q : ℕ) := valid_iff (p:=p) (q:=q) ok inv (fun i => height i.val i.isLt)
  have left : pool (L.map entry) (fun i => i = t-1) =
      (range L.length).filter fun i => ∃ hi : i < L.length, L[i].layer = t-1 := by
    ext i
    simp only [pool,mem_filter,mem_range,List.length_map,List.getElem_map,entry]
  have right : pool (L.map entry) (fun i => i ≤ t-2) =
      (range L.length).filter fun i => ∃ hi : i < L.length,
        if t = 1 then L[i].layer = 0 else L[i].layer ≤ t-2 := by
    ext i
    simp only [pool,mem_filter,mem_range,List.length_map,List.getElem_map,entry]
    exact and_congr_right fun _ => exists_congr fun _ => by split <;> omega
  dsimp only
  rw [right,left,List.length_map]
  refine (card_validStep_ge (lay:=t) hd L inv height).trans
    (card_le_card (t:=options w n d t (L.map entry)) ?_)
  intro r hr
  obtain ⟨h,step⟩ := mem_filter.mp hr
  obtain ⟨l,q⟩ := mem_product.mp h
  rw [options,List.length_map]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp l).1,(mem_filter.mp q).1⟩,(sense _ _).mpr step⟩

end Multi.UnorderedGap.Branch
