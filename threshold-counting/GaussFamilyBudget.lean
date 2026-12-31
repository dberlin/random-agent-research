module
public import GaussFamilyRun

@[expose] public section
namespace ThresholdCounting.Normal.Family
open Counted Finset ProductPanel
noncomputable section

abbrev envelope (X k : ℕ) := (X^140)^(k+2)

lemma envelope_large (X k : ℕ) : X^140 ≤ envelope X k := Nat.le_self_pow (by omega) _

private lemma half_inv {ε : ℚ} {X : ℕ} (hx : 3 ≤ X) (h : ⌈1/ε⌉₊ ≤ X) :
    ⌈1/(ε/2)⌉₊ ≤ X^140 := by
  have b : ⌈1/(ε/2)⌉₊ ≤ 2*⌈1/ε⌉₊ := by
    rw [Nat.ceil_le]
    have e := Nat.le_ceil (1/ε)
    push_cast
    rw [div_div_eq_mul_div]
    simp only [div_eq_mul_inv] at e ⊢
    linarith
  refine b.trans ((Nat.mul_le_mul (by omega : 2 ≤ X) h).trans ?_)
  rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)

private lemma total_base {X L B k : ℕ} {ε : ℚ} (hx : 3 ≤ X) (l : L ≤ X^64)
    (b : B ≤ (X^65)^k) (h : ⌈1/ε⌉₊ ≤ X) : L + B + ⌈1/(ε/2)⌉₊ ≤ envelope X k := by
  rw [Nat.add_right_comm]
  have big := hx.trans (Nat.le_self_pow (by decide : 140 ≠ 0) X)
  exact sum_three_le' big (l.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    (half_inv hx h) (b.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _))

private lemma length_arith {p h e Y : ℕ} (big : 2 ≤ Y) (hp : p ≤ Y) (hh : h ≤ Y) (he : e ≤ Y) :
    8*(p+h)*e^2 ≤ Y^10 := by
  have : Fact (2 ≤ Y) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw Y 1 p 1 0 := ⟨by simpa using hp⟩
  have : Pw Y 1 h 1 0 := ⟨by simpa using hh⟩
  have : Pw Y 1 e 1 0 := ⟨by simpa using he⟩
  exact Pw.bound1 Y _ big (by decide)

lemma cells_price {X A : ℕ} (big : 3 ≤ X) (ha : A ≤ X) : cells A ≤ X^140 := by
  have two : 2 ≤ X := by omega
  have : Fact (2 ≤ X) := ⟨two⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 A 1 0 := ⟨by simpa using ha⟩
  change mS A ≤ _
  exact Pw.bound1 X _ two (by decide)

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  {io : Order I} (fo : Order F) {ko : ∀ i, Order (K i)} {js : ∀ i k, Order (J i k)}
  {f : ∀ i k, J i k → Monomial I} {a : ∀ i, K i → ℚ} {ε : ℚ} {X : ℕ}

omit [DecidableEq F] [DecidableEq I] [∀ i, DecidableEq (K i)] [∀ i k, DecidableEq (J i k)] in
lemma Room.rounds (b : Room io ko js f a ε X) (he : 0 < ε) :
    size K ε ≤ (envelope X (count K))^10 := by
  let y := envelope X (count K)
  have hx := b.big
  have big := envelope_large X (count K)
  have le : X ≤ y := (Nat.le_self_pow (by decide) _).trans big
  have p : Families.patterns K ≤ y := by
    refine Finset.sup_le fun i _ => ?_
    have h : 2 ≤ X^140 := (show 2 ≤ X by omega).trans (Nat.le_self_pow (by decide) _)
    exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega)
      ((count_le i).trans (Nat.le_add_right _ 2)))
  exact (Close45.listLength_le' (by positivity : 0 < ε/2) _ _).trans
    (length_arith (show 2 ≤ y by omega) p (b.h.trans le) ((half_inv hx b.inv).trans big))

lemma Room.solver [Nonempty F] (b : Room io ko js f a ε X) (he : 0 < ε) (hr : ε ≤ 1)
    (ha : radius (precision f ε) ≤ X) (hm : mS (radius (precision f ε)) ^ degree f ≤ X) :
    let g := commonGrid f he
    let r := FamilyStored.run g.weights (fun _ => Roster.indices g.size_pos) io ko js fo
      (tablesOn f g) a (ε:=ε/2) (by positivity)
    r.cost ≤ (Fintype.card F + 1)^60 * (envelope X (count K))^(198201*2^degree f) ∧
    (publish io g r.val).cost ≤ (envelope X (count K))^64 := by
  intro g r
  obtain ⟨_,len,_,_,cost⟩ := FamilyStored.families_bit_cost g.weights
    (fun _ => Roster.indices g.size_pos) io ko js fo (tablesOn f g) a (fun _ => g.nonneg)
    (fun _ => g.mass) (ε:=ε/2) (by positivity) (by linarith)
  have le : X ≤ envelope X (count K) := (Nat.le_self_pow (by decide) _).trans (envelope_large _ _)
  obtain ⟨l,w⟩ := b.maxima he ha hm
  have base := total_base b.big l w b.inv
  refine ⟨cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)),?_⟩
  have pos : 0 < radius (precision f ε) := radius_pos (tolerance_pos _ _ _ he)
  exact publish_cost io pos r.val ((show 2 ≤ X by have := b.big; omega).trans le) (ha.trans le)
    ((io.length.trans_le b.v).trans le) (len.trans_le (b.rounds he))

end
end ThresholdCounting.Normal.Family
