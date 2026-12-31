module

public import CertifiedFamilyEvent

@[expose] public section
namespace ThresholdCounting.Certified.Records
open Counted ProductPanel Families EmpiricalAnswer

private lemma amount {Y H m p e : ℕ} (big : 2 ≤ Y) (pat : p ≤ Y) (prec : e ≤ Y)
    (len : m ≤ 8*(p+H)*e^2) : fractionB m (readPrice Y H) ≤ (H+1)^60 * Y^100 := by
  have hp : 1 ≤ H+1 := Nat.succ_pos _
  have : Fact (2 ≤ Y) := ⟨big⟩
  have : Fact (1 ≤ H+1) := ⟨hp⟩
  have : Pw Y (H+1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H+1) p 1 0 := ⟨by simpa using pat⟩
  have : Pw Y (H+1) e 1 0 := ⟨by simpa using prec⟩
  have : Pw Y (H+1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H+1) m 8 1 := ⟨len.trans (Pw.bound Y (H+1) _ big hp (by decide) (by decide))⟩
  have : Pw Y (H+1) (readPrice Y H) 40 1 := ⟨by
    unfold readPrice
    exact Pw.bound Y (H+1) _ big hp (by decide) (by decide)⟩
  rw [mul_comm ((H+1)^60)]
  unfold fractionB EmpiricalAnswer.scanB sumB
  exact Pw.bound Y (H+1) _ big hp (by decide) (by decide)

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    {K : F → Type} [∀ i, DecidableEq (K i)] {J : ∀ i, K i → Type} {d : ℕ}
    (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool)

def askFamily (q : Query) (rs : List Packet) := fraction rs (familyRead letters io ko js fo f a i q)

lemma askFamily_val [∀ i k, Fintype (J i k)] (xs : List (Word A)) :
    (askFamily letters io ko js fo f a i (truth (ko i) po event) (xs.map (word letters io))).val =
      eventFrequency xs.get (event ∘ Families.answers f a i) := by
  rw [askFamily,fraction_val,List.length_map,List.map_map]
  conv_lhs => arg 1; rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
  rw [Finset.sum_div,eventFrequency]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply,familyRead_val]
  split <;> simp

variable [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [∀ i, Fintype (K i)]
    [∀ i k, Fintype (J i k)]

lemma askFamily_price {Y : ℕ} {ε : ℚ} (he : 0 < ε) (w : ∀ i, A i → ℚ)
    (raw : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ Y)
    (hp : patterns K ≤ Y) (prec : ⌈1/ε⌉₊ ≤ Y) (xs : List (Word A))
    (hm : xs.length = listLength (patterns K) (Fintype.card F) ε) :
    (askFamily letters io ko js fo f a i (truth (ko i) po event) (xs.map (word letters io))).cost ≤
      (Fintype.card F+1)^60 * Y^100 := by
  classical
  have hq : (truth (ko i) po event).length ≤ Y := by
    rw [truth,List.length_map,po.length]
    exact (Panel.patternCount K i).trans hp
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans raw
  refine (fraction_cost _ _ (c:=readPrice Y fo.items.length) ?_).trans ?_
  · intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact familyRead_price letters io ko js fo f a i w raw _ hq x
  · rw [List.length_map,hm,fo.length]
    exact amount big hp prec (Close45.listLength_le' he _ _)

end ThresholdCounting.Certified.Records
