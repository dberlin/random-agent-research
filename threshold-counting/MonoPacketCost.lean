module

public import MonoPacketRead
public import CertifiedFamilyPrint

@[expose] public section
namespace ThresholdCounting.MonoFamilies.PacketRead
open Counted ProductPanel Certified Certified.Records Families EmpiricalAnswer

private lemma tariffs {Y H m p e : ℕ} (big : 2 ≤ Y) (pat : p ≤ Y) (prec : e ≤ Y)
    (len : m ≤ 8*(p+H)*e^2) :
    m*(Y*(Y+Y+1)+1) ≤ (H+1)^60 * Y^100 ∧
    fractionB m (Records.readPrice Y H) ≤ (H+1)^60 * Y^100 := by
  have hp : 1 ≤ H+1 := Nat.succ_pos _
  have : Fact (2 ≤ Y) := ⟨big⟩
  have : Fact (1 ≤ H+1) := ⟨hp⟩
  have : Pw Y (H+1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H+1) p 1 0 := ⟨by simpa using pat⟩
  have : Pw Y (H+1) e 1 0 := ⟨by simpa using prec⟩
  have : Pw Y (H+1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H+1) m 8 1 := ⟨len.trans (Pw.bound Y (H+1) _ big hp (by decide) (by decide))⟩
  have : Pw Y (H+1) (Records.readPrice Y H) 40 1 := ⟨by
    unfold Records.readPrice
    exact Pw.bound Y (H+1) _ big hp (by decide) (by decide)⟩
  rw [mul_comm ((H+1)^60)]
  constructor
  · exact Pw.bound Y (H+1) _ big hp (by decide) (by decide)
  · unfold fractionB EmpiricalAnswer.scanB sumB
    exact Pw.bound Y (H+1) _ big hp (by decide) (by decide)

variable {I F : Type} [DecidableEq I] [Fintype I] [Fintype F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
  (c : Cube) (io : Order I) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
  (f : ∀ i k, J i k → Monomial I) (hd : ∀ i k j, ((f i k j).support c).card ≤ d)
  (a : ∀ i, K i → ℚ) (he : 0 < ε)

def printList (xs : List (I → Bool)) := cmapM (emitWord (fun _ => boolRoster) io) xs

omit [Fintype I] [DecidableEq I] in
lemma print_val (xs : List (I → Bool)) : (printList io xs).val = xs.map (encode io) := by
  simp only [printList,cmapM_val,emitWord_val,encode]

include he in
theorem fees {Y : ℕ} (raw : ∀ i, monoInputSize io (ko i) (js i) (f i) (a i) ε ≤ Y)
    (hp : patterns K ≤ Y) (prec : ⌈1/ε⌉₊ ≤ Y) (xs : List (I → Bool))
    (hm : xs.length = listLength (patterns K) (Fintype.card F) ε)
    (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool) :
    let out := printList io xs
    out.cost ≤ (Fintype.card F+1)^60 * Y^100 ∧
    (ask c io ko js fo f hd a ε i (truth (ko i) po event) out.val).cost ≤
      (Fintype.card F+1)^60 * Y^100 := by
  intro out
  have big := (mis_two io (ko i) (js i) (f i) (a i) ε).trans (raw i)
  have hv := io.length.le.trans ((mis_io io (ko i) (js i) (f i) (a i) ε).trans (raw i))
  have ha : ∀ _ : I, boolRoster.items.length ≤ Y := fun _ => big
  have hq : (truth (ko i) po event).length ≤ Y := by
    rw [truth,List.length_map,po.length]
    exact (Panel.patternCount K i).trans hp
  obtain ⟨copy,query⟩ := tariffs big hp prec (hm.le.trans (Close45.listLength_le' he _ _))
  refine ⟨(cmapM_cost _ _ (fun x _ => emitWord_cost (fun _ => boolRoster) io hv ha x)).trans copy,?_⟩
  unfold out
  rw [print_val]
  refine (fraction_cost _ _ (c:=Records.readPrice Y fo.items.length) ?_).trans ?_
  · intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact accept_price c io ko js fo f hd a ε i (raw i) _ hq x
  · classical
    rw [List.length_map,fo.length]
    exact query

end ThresholdCounting.MonoFamilies.PacketRead
