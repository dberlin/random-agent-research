module

public import CertifiedPrint
public import CertifiedJointClock

@[expose] public section
namespace ThresholdCounting.Certified.Records
open ProductPanel Counted Finset Families

private lemma family_print {Y H m p e b : ℕ} (big : 2 ≤ Y) (pat : p ≤ Y) (prec : e ≤ Y)
    (len : m ≤ 8*(p+H)*e^2) (size : b ≤ Y^2) :
    m*b ≤ (H+1)*Y^20 ∧ m*(Y*(Y+Y+1)+1) ≤ (H+1)*Y^20 := by
  have hy : 1 ≤ H+1 := Nat.succ_pos _
  have : Fact (2 ≤ Y) := ⟨big⟩
  have : Fact (1 ≤ H+1) := ⟨hy⟩
  have : Pw Y (H+1) Y 1 0 := ⟨by simp⟩
  have : Pw Y (H+1) p 1 0 := ⟨by simpa using pat⟩
  have : Pw Y (H+1) e 1 0 := ⟨by simpa using prec⟩
  have : Pw Y (H+1) H 0 1 := ⟨by simp⟩
  have : Pw Y (H+1) b 2 0 := ⟨by simpa using size⟩
  rw [mul_comm (H+1),← pow_one (H+1)]
  constructor
  · exact (Nat.mul_le_mul_right _ len).trans (Pw.bound Y (H+1) _ big hy (by decide) (by decide))
  · exact (Nat.mul_le_mul_right _ len).trans (Pw.bound Y (H+1) _ big hy (by decide) (by decide))

private lemma family_total {Y H a r s : ℕ} (big : 2 ≤ Y) (power : 20 ≤ a)
    (loop : r ≤ (H+1)^60 * Y^a) (copy : s ≤ (H+1)*Y^20) :
    r+s ≤ (H+1)^60 * Y^(a+1) := by
  have le : s ≤ (H+1)^60 * Y^a := copy.trans (Nat.mul_le_mul
    (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_right (by omega) power))
  rw [pow_succ Y a,← mul_assoc]
  exact (Nat.add_le_add loop le).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ big))

variable {I F : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)] [Fintype F] [DecidableEq F] [Nonempty F]
    {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ} {ε : ℚ}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)
    (D U : ∀ i, K i → ℕ) (he : 0 < ε)

def publishFamilies := do
  let xs ← Panel.run w letters io ko js fo f a D U he
  cmapM (emitWord letters io) xs

/-- One lossless output tape, in storage order and including repetitions.
The width of a word is independent of the number of families. -/
theorem families_printed (hd : ∀ i, Clears (frac (f i) (a i)) (D i))
    (hu : ∀ i y k, (scores (cleared (frac (f i) (a i)) (D i)) y k).natAbs ≤ U i k)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let out := publishFamilies w letters io ko js fo f a D U he
    let xs := (Panel.run w letters io ko js fo f a D U he).val
    let m := listLength (patterns K) (Fintype.card F) ε
    let Y := Panel.familySize w letters io ko js f a D U ε
    out.val = xs.map (word letters io) ∧ 0 < m ∧ out.val.length = m ∧
    (∀ x ∈ xs, 0 < wordMass w x) ∧
    (∀ (i : F) (event : (K i → Bool) → Bool),
      |eventFrequency xs.get (event ∘ Families.answers f a i) -
        eventMass w (event ∘ Families.answers f a i)| ≤ ε) ∧
    (out.val.map bits).sum = m * width letters io ∧
    (out.val.map bits).sum ≤ (Fintype.card F+1)*Y^20 ∧
    out.cost ≤ (Fintype.card F+1)^60 * Y^(374410*2^d+1) := by
  intro out xs m Y
  obtain ⟨pos,len,supp,acc,run⟩ := Panel.certified_tables w letters io ko js fo f a D U he hd hu hw total
  have eq : out.val = xs.map (word letters io) := by
    simp only [out,xs,publishFamilies,bind_val,cmapM_val,emitWord_val]
  have size : (out.val.map bits).sum = m * width letters io := by
    rw [eq,fixed_sum xs _ _ _ (word_size letters io),len]
  obtain ⟨i⟩ := ‹Nonempty F›
  have raw : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤ Y := by
    have h : Panel.input w letters io (ko i) (js i) (f i) (a i) (D i) (U i) ε ≤
        Panel.largest w letters io ko js f a D U ε :=
      le_sup (f:=fun j => Panel.input w letters io (ko j) (js j) (f j) (a j) (D j) (U j) ε) (mem_univ i)
    unfold Panel.input at h
    unfold Y Panel.familySize
    omega
  have big := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans raw
  have hv := io.length.le.trans ((tis_io w letters io (ko i) (js i) (f i) (a i) ε).trans raw)
  have ha j := (tis_letters w letters io (ko i) (js i) (f i) (a i) ε j).trans raw
  have pat : patterns K ≤ Panel.widest U := by
    refine Finset.sup_le fun j _ => ?_
    have bound := (panel_parameters (Panel.bits (U j))).1
    rw [Fintype.card_fun,Fintype.card_bool] at bound
    exact bound.trans (le_sup (f:=fun z => PanelCost.size (Panel.bits (U z))) (mem_univ j))
  obtain ⟨payload,fee⟩ := family_print big (pat.trans (by unfold Y Panel.familySize; omega))
    (show ⌈1/ε⌉₊ ≤ Y by unfold Y Panel.familySize; omega)
    (Close45.listLength_le' he (patterns K) (Fintype.card F)) (width_le letters io hv ha)
  refine ⟨eq,pos,by rw [eq,List.length_map,len],supp,acc,size,size.le.trans payload,?_⟩
  have copy := cmapM_cost (emitWord letters io) xs (fun x _ => emitWord_cost letters io hv ha x)
  rw [len] at copy
  simp only [out,publishFamilies,bind_cost]
  exact family_total big (by have := Nat.one_le_two_pow (n:=d); omega) run (copy.trans fee)

end ThresholdCounting.Certified.Records
