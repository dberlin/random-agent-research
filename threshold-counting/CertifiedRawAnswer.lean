module

public import CertifiedRawTape
public import CertifiedResponse

@[expose] public section
namespace ThresholdCounting.Certified.Raw
open Counted Finset ProductPanel Automatic Records EmpiricalAnswer

lemma enlarge {X L N a b : ℕ} (big : 2 ≤ X) (hl : L ≤ X)
    (hn : N ≤ L^10) (ha : a ≤ X) (hb : b ≤ X) : N+a+b ≤ X^12 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 N 10 0 := ⟨by simpa using hn.trans (Nat.pow_le_pow_left hl 10)⟩
  have : Pw X 1 a 1 0 := ⟨by simpa using ha⟩
  have : Pw X 1 b 1 0 := ⟨by simpa using hb⟩
  exact Pw.bound1 X _ big (by decide)

lemma prepend {X Y p a b : ℕ} (big : 2 ≤ X) (hY : Y ≤ X^12)
    (pass : a ≤ X^61) (body : b ≤ Y^p) (large : 61 ≤ 12*p) : a+b ≤ X^(12*p+1) := by
  have first := pass.trans (Nat.pow_le_pow_right (by omega) large)
  have second : b ≤ X^(12*p) := by rw [pow_mul]; exact body.trans (Nat.pow_le_pow_left hY p)
  rw [pow_succ]
  exact (Nat.add_le_add first second).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ big))

variable {I K : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}
    [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (J i)]
    [Fintype I] [Fintype K] [DecidableEq K]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (he : 0 < ε)

def solve : Counted (List Row) := do
  let tape ← prepare letters io ko js f a
  Cache.computed w letters io ko js f a (fun i => (tape i).1) (fun i => (tape i).2) he

/-- Theorem 1 with neither multipliers nor ranges supplied. All charged
arithmetic is on the supplied rationals or on arrays computed from them.
The Boolean table, including its ordering, may be chosen after publication. -/
theorem answer (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let L := tableInputSize w letters io ko js f a ε
    let X := L + ⌈1/ε⌉₊ + PanelCost.size (widths f a)
    let out := solve w letters io ko js f a he
    let xs := (tablesRun letters io f a w ko js (D f a) (U f a) he).val.1
    let test := comparisons RationalTable.value f a
    0 < out.val.length ∧ (∀ j, 0 < wordMass w (xs j)) ∧
    out.val = List.ofFn (fun j => row letters io ko (xs j,test (xs j))) ∧
    out.cost ≤ X^(12*(2*(18620*2^d)+2)+1) ∧
    ∀ (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let r := ask ko.items.length (truth ko po event) out.val
      r.val = eventFrequency xs (event ∘ test) ∧ r.val ∈ Set.Icc (0 : ℚ) 1 ∧
      |r.val - eventMass w (event ∘ test)| ≤ ε ∧
      out.cost + r.cost ≤ X^(12*(2*(18620*2^d)+3)+1) := by
  intro L X out xs test
  have hl : L ≤ X := by unfold X; omega
  have big := (tis_two w letters io ko js f a ε).trans hl
  have eq : (fun i => extraBits (U f a i)) = widths f a := by
    unfold U D
    rw [exact_range]
    rfl
  have width : PanelCost.size (fun i => extraBits (U f a i)) ≤ X := by rw [eq]; exact Nat.le_add_left _ _
  have price := enlarge big hl (augmented w letters io ko js f a ε)
    (by unfold X; omega : ⌈1/ε⌉₊ ≤ X) width
  have pass := (prepare_cost w letters io ko js f a ε).trans (Nat.pow_le_pow_left hl 61)
  obtain ⟨pos,supp,enc,build,reply⟩ := Cache.answer_tables w letters io ko js f a (D f a) (U f a) he
    (clears f a) (ranges_valid f a (D f a)) hw total
  have pow := Nat.one_le_two_pow (n:=d)
  unfold out solve
  rw [bind_val,bind_cost,prepare_val]
  refine ⟨pos,supp,enc,prepend big price pass build (by omega),?_⟩
  intro po event r
  obtain ⟨v,b,err,cost⟩ := reply po event
  refine ⟨v,b,err,?_⟩
  rw [Nat.add_assoc]
  exact prepend big price pass cost (by omega)

end ThresholdCounting.Certified.Raw
