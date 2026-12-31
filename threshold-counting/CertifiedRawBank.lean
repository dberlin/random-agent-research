module

public import CertifiedRawAnswer
public import CertifiedFamilyResponse

@[expose] public section
namespace ThresholdCounting.Certified.Raw
open Counted Finset ProductPanel Families

variable {I F : Type} {A : I → Type} {K : F → Type} {J : ∀ i, K i → Type} {d : ℕ}
    [DecidableEq I] [DecidableEq F] [∀ i, DecidableEq (K i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (fo : Order F)
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)

def bank : Counted (∀ i, K i → ℕ × ℕ) :=
  cfillD (Q:=fun i => K i → ℕ × ℕ) (fun i => Panel.fetch fo.items.length
    (prepare letters io (ko i) (js i) (f i) (a i))) (fun _ _ => (0,0)) fo.items

variable [∀ i, Fintype (A i)] [∀ i k, Fintype (J i k)]

abbrev bankD (i : F) := D (f i) (a i)
abbrev bankU (i : F) := U (f i) (a i)

theorem bank_val [∀ i, DecidableEq (A i)] : (bank letters io ko js fo f a).val =
    fun i k => (bankD f a i k,bankU f a i k) := by
  rw [bank,cfillD_val]
  funext i
  exact prepare_val letters io (ko i) (js i) (f i) (a i)

variable [Fintype F] [∀ i, Fintype (K i)] (ε : ℚ)

def largest := univ.sup fun i => tableInputSize w letters io (ko i) (js i) (f i) (a i) ε

def width := univ.sup fun i => PanelCost.size (widths (f i) (a i))

def size := largest w letters io ko js f a ε + width f a + ⌈1/ε⌉₊

omit [DecidableEq F] [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)] [∀ i k, Fintype (J i k)] in
lemma le_largest (i : F) : tableInputSize w letters io (ko i) (js i) (f i) (a i) ε ≤
    largest w letters io ko js f a ε :=
  le_sup (f:=fun j => tableInputSize w letters io (ko j) (js j) (f j) (a j) ε) (mem_univ i)

variable [Nonempty F]

omit [DecidableEq F] [∀ i, DecidableEq (K i)] in
lemma size_big : 2 ≤ size w letters io ko js f a ε := by
  obtain ⟨i⟩ := ‹Nonempty F›
  have h := (tis_two w letters io (ko i) (js i) (f i) (a i) ε).trans (le_largest w letters io ko js f a ε i)
  exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

omit [DecidableEq F] [∀ i, DecidableEq (K i)] in
lemma family_size : Panel.familySize w letters io ko js f a (bankD f a) (bankU f a) ε ≤
    (size w letters io ko js f a ε)^12 := by
  let X := size w letters io ko js f a ε
  let L := largest w letters io ko js f a ε
  have hl : L ≤ X := by unfold X size L; omega
  have cost : Panel.largest w letters io ko js f a (bankD f a) (bankU f a) ε ≤ L^10 := by
    refine Finset.sup_le fun i _ => ?_
    exact (augmented w letters io (ko i) (js i) (f i) (a i) ε).trans
      (Nat.pow_le_pow_left (le_largest w letters io ko js f a ε i) 10)
  have span : Panel.widest (bankU f a) ≤ X := by
    refine le_trans ?_ (show width f a ≤ X by unfold X size; omega)
    refine Finset.sup_le fun i _ => ?_
    have eq : Panel.bits (bankU f a i) = widths (f i) (a i) := by
      unfold bankU U D
      rw [exact_range]
      rfl
    rw [eq]
    exact le_sup (f:=fun j => PanelCost.size (widths (f j) (a j))) (mem_univ i)
  exact enlarge (size_big w letters io ko js f a ε) hl cost span (Nat.le_add_left _ _)

lemma bank_cost [Fintype I] [∀ i, DecidableEq (A i)] :
    (bank letters io ko js fo f a).cost ≤
      (Fintype.card F+1)^2 * (size w letters io ko js f a ε)^66 := by
  let X := size w letters io ko js f a ε
  have big : 2 ≤ X := size_big w letters io ko js f a ε
  have low : largest w letters io ko js f a ε ≤ X := by unfold X size; omega
  unfold bank
  rw [← fo.length]
  refine (cfillD_cost _ _ _ (c:=10*fo.items.length + X^61) ?_).trans ?_
  · intro i
    exact Nat.add_le_add le_rfl ((prepare_cost w letters io (ko i) (js i) (f i) (a i) ε).trans
      (Nat.pow_le_pow_left ((le_largest w letters io ko js f a ε i).trans low) 61))
  have hp : 1 ≤ fo.items.length+1 := Nat.succ_pos _
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ fo.items.length+1) := ⟨hp⟩
  have : Pw X (fo.items.length+1) X 1 0 := ⟨by simp⟩
  have : Pw X (fo.items.length+1) fo.items.length 0 1 := ⟨by simp⟩
  rw [mul_comm ((fo.items.length+1)^2)]
  exact Pw.bound X (fo.items.length+1) _ big hp (by decide) (by decide)

end ThresholdCounting.Certified.Raw
