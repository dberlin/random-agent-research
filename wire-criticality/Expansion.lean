module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wire.Hard
open Finset Classical

/-- Product counting for a box with restricted coordinates on S. -/
theorem box_bound {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (S : Finset α) (A : α → Finset β) (d : ℕ) (h : ∀ i ∈ S, (A i).card ≤ d) :
    (Fintype.piFinset A).card ≤ d^S.card * (Fintype.card β)^(Fintype.card α - S.card) := by
  rw [Fintype.card_piFinset, ← prod_mul_prod_compl S]
  have main : (∏ i ∈ S, (A i).card) ≤ ∏ _i ∈ S, d := prod_le_prod h
  have rest : (∏ i ∈ Sᶜ, (A i).card) ≤ ∏ _i ∈ Sᶜ, Fintype.card β :=
    prod_le_prod fun _ _ => card_le_univ _
  simpa [Finset.card_compl] using Nat.mul_le_mul main rest

theorem binom (m k : ℕ) : m.choose k * k^k ≤ (3*m)^k := by
  have h : k^k ≤ 3^k * k.factorial := by
    have e : (k:ℝ)^k / (k.factorial:ℝ) ≤ (3:ℝ)^k := by
      refine (Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k).trans ?_
      simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp e
  calc
    _ ≤ m.choose k * (3^k * k.factorial) := Nat.mul_le_mul_left _ h
    _ = 3^k * (k.factorial * m.choose k) := by ring
    _ ≤ 3^k * m^k := by rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := (mul_pow _ _ _).symm

/-- The loss from both binomial coefficients is paid for by two spare samples per row. -/
theorem small_sets (n k : ℕ) (hk : 0 < k) (hs : 16384*k ≤ n) :
    2^k * ((2*n).choose k * (n.choose (4*k) * (4*k)^(k*6))) ≤ n^(k*6) := by
  have d : 2 * (3*(2*n)) * (3*n)^4 * (4*k)^2 ≤ n^6 * k := by
    calc
      _ = n^5 * k * (15552 * k) := by ring
      _ ≤ n^5 * k * n := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < k^k)
  calc
    _ = 2^k * (((2*n).choose k * k^k) * ((n.choose (4*k) * (4*k)^(4*k)) * (4*k)^(2*k))) := by
      rw [show k*6 = 4*k + 2*k by omega, pow_add]; ring
    _ ≤ 2^k * ((3*(2*n))^k * ((3*n)^(4*k) * (4*k)^(2*k))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (binom _ _) (Nat.mul_le_mul_right _ (binom _ _)))
    _ = (2 * (3*(2*n)) * (3*n)^4 * (4*k)^2)^k := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_assoc, ← mul_assoc]
    _ ≤ (n^6*k)^k := Nat.pow_le_pow_left d k
    _ = _ := by rw [mul_pow,← pow_mul, Nat.mul_comm 6 k]

abbrev Row (n : ℕ) := Fin (2*n)
abbrev Slot (n : ℕ) := Row n × Fin 6
abbrev Map6 (n : ℕ) := Slot n → Fin n
variable {n : ℕ}

def slots (S : Finset (Row n)) : Finset (Slot n) := S ×ˢ univ
@[simp] theorem slots_card (S : Finset (Row n)) : (slots S).card = S.card * 6 := by simp [slots]

def crowded (S : Finset (Row n)) (T : Finset (Fin n)) : Finset (Map6 n) :=
  Fintype.piFinset fun p => if p ∈ slots S then T else univ

def bad (n k : ℕ) : Finset (Map6 n) :=
  (univ.powersetCard k : Finset (Finset (Row n))).biUnion fun S =>
    (univ.powersetCard (4*k) : Finset (Finset (Fin n))).biUnion (crowded S)

theorem union_count {α β : Type} [DecidableEq β] (I : Finset α) (f : α → Finset β)
    (d : ℕ) (h : ∀ i ∈ I, (f i).card ≤ d) : (I.biUnion f).card ≤ I.card * d := by
  exact card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

theorem bad_count (k : ℕ) (hk : 0 < k) (hs : 16384*k ≤ n) :
    2^k * (bad n k).card ≤ Fintype.card (Map6 n) := by
  let d := (4*k)^(k*6) * n^((2*n)*6 - k*6)
  have h : (bad n k).card ≤ (2*n).choose k * (n.choose (4*k) * d) := by
    unfold bad
    refine (union_count _ _ (n.choose (4*k)*d) ?_).trans (by simp [Row])
    intro S hS
    have e := (mem_powersetCard.mp hS).2
    refine (union_count _ _ d ?_).trans (by simp)
    intro T hT
    have et := (mem_powersetCard.mp hT).2
    unfold crowded
    refine (box_bound (slots S) _ (4*k) ?_).trans (by simp [e,d,Slot,Row])
    intro p hp; simp [hp,et]
  apply (Nat.mul_le_mul_left (2^k) h).trans
  unfold d
  rw [← mul_assoc (n.choose _), ← mul_assoc ((2*n).choose _), ← mul_assoc (2^k)]
  apply (Nat.mul_le_mul_right _ (small_sets n k hk hs)).trans
  rw [← pow_add, Nat.add_sub_of_le (by omega : k*6 ≤ 2*n*6)]
  simp [Map6,Slot,Row]

def Expands (f : Map6 n) (r : ℕ) := ∀ S : Finset (Row n), 0 < S.card → S.card ≤ 2*r →
  4*S.card < ((slots S).image f).card

theorem expanding (r : ℕ) (hn : 0 < n) (hs : 32768*r ≤ n) : ∃ f : Map6 n, Expands f r := by
  let total := Fintype.card (Map6 n)
  have pos : 0 < total := by simp [total]; positivity
  let U := fun k => (range k).biUnion fun j => bad n (j+1)
  have est (k : ℕ) (hk : k ≤ 2*r) : 2^k * (U k).card + total ≤ 2^k * total := by
    induction k with
    | zero => simp [U]
    | succ k ih =>
      have h := ih (by omega)
      have g : 2^(k+1) * (bad n (k+1)).card ≤ total := bad_count _ (by omega) (by omega)
      have e : U (k+1) = bad n (k+1) ∪ U k := by simp only [U,range_add_one,biUnion_insert]
      rw [e]
      have hh := Nat.mul_le_mul_left (2^(k+1)) (card_union_le (bad n (k+1)) (U k))
      rw [Nat.mul_add] at hh
      rw [pow_succ] at g hh ⊢
      rw [mul_right_comm (2^k) 2 (U k).card] at hh
      rw [mul_right_comm (2^k) 2 total]
      omega
  have miss : ∃ f, f ∉ U (2*r) := by
    by_contra! all
    have e : U (2*r) = univ := eq_univ_of_forall all
    have h := est (2*r) le_rfl
    rw [e,card_univ] at h
    change 2^(2*r) * total + total ≤ _ at h
    omega
  obtain ⟨f,hf⟩ := miss
  refine ⟨f,?_⟩
  intro S hp hb
  by_contra! h
  obtain ⟨T,ht,_,he⟩ := exists_subsuperset_card_eq (subset_univ _) h
    (by simp; omega : 4*S.card ≤ (univ : Finset (Fin n)).card)
  apply hf
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hp]
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,he⟩,Fintype.mem_piFinset.mpr ?_⟩⟩
  intro p; split
  · exact ht (mem_image_of_mem _ ‹_›)
  · exact mem_univ _

def privateVars (f : Map6 n) (S : Finset (Row n)) :=
  ((slots S).image f).filter fun j => ((slots S).filter fun p => f p = j).card = 1

theorem many_private {f : Map6 n} {r} (hf : Expands f r) (S : Finset (Row n))
    (hp : 0 < S.card) (hs : S.card ≤ 2*r) : 2*S.card < (privateVars f S).card := by
  let J := (slots S).image f
  let c := fun j => ((slots S).filter fun p => f p = j).card
  have h : (∑ _j ∈ J, 2) ≤ ∑ j ∈ J, (c j + if c j = 1 then 1 else 0) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨p,hh,e⟩ := mem_image.mp hj
    have hpos : 0 < c j := card_pos.mpr ⟨p,mem_filter.mpr ⟨hh,e⟩⟩
    split <;> omega
  have hc : ∑ j ∈ J, c j = S.card*6 := (card_eq_sum_card_image f (slots S)).symm.trans (slots_card S)
  rw [sum_add_distrib,hc,← sum_filter] at h
  simp only [sum_const,smul_eq_mul,mul_one] at h
  have hJ : 4*S.card < J.card := hf S hp hs
  change 2*S.card < (J.filter fun j => c j = 1).card
  omega

end Wire.Hard
