module

public import PromiseQuotientKernel

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw
open scoped Classical
variable {I : Type} {K R : Finset (Finset I)} {w : I → ℕ} {k : ℕ}

lemma cost_xor (w : I → ℕ) (S T : Finset I) :
    ∑ i ∈ symmDiff S T, w i ≤ (∑ i ∈ S, w i) + ∑ i ∈ T, w i := by
  calc
    _ ≤ ∑ i ∈ S ∪ T, w i :=
      sum_le_sum_of_subset_of_nonneg Finset.symmDiff_subset_union (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by rw [← sum_union_inter]; exact Nat.le_add_right _ _

lemma xor_shuffle (A B C D : Finset I) :
    symmDiff (symmDiff A B) (symmDiff C D) = symmDiff (symmDiff A C) (symmDiff B D) := by
  ext i
  simp only [mem_symmDiff]
  tauto

/-- An alphabet for the nonzero singleton classes. Zero letters need no
representative and repeated letters cancel under symmetric difference. -/
def Alphabet (K : Finset (Finset I)) (V : Finset I) :=
  ∀ i : I, {i} ∈ K ∨ ∃ v ∈ V, symmDiff ({i} : Finset I) {v} ∈ K

lemma shorten (c : Closed K) {V : Finset I} (letters : Alphabet K V) (S : Finset I) :
    ∃ T ⊆ V, T.card ≤ S.card ∧ symmDiff S T ∈ K := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simpa using c.zero⟩
  | @insert i S hi ih =>
    obtain ⟨T,sub,le,good⟩ := ih
    have e : symmDiff S {i} = insert i S := by
      ext j
      by_cases eq : j = i
      · subst j; simp [mem_symmDiff,hi]
      simp [mem_symmDiff,eq]
    rw [card_insert_of_notMem hi,← e]
    rcases letters i with zero|⟨v,hv,h⟩
    · refine ⟨T,sub,le.trans (Nat.le_succ _),?_⟩
      have b := c.add good zero
      have empty (A : Finset I) : symmDiff A ∅ = A := by ext; simp [mem_symmDiff]
      rw [← empty T,xor_shuffle,empty]
      exact b
    refine ⟨symmDiff T {v},?_,?_,?_⟩
    · exact Finset.symmDiff_subset_union.trans (union_subset sub (singleton_subset_iff.mpr hv))
    · exact (card_le_card Finset.symmDiff_subset_union).trans
        ((card_union_le T {v}).trans (by rw [card_singleton]; omega))
    rw [xor_shuffle]
    exact c.add good h

/-- A cap on minimum lengths, unlike a cap on all representatives, still
permits a large kernel. Counting is on the quotient alphabet alone. -/
theorem layer_count (c : Closed K) (sep : Separate K R) {V : Finset I} (letters : Alphabet K V)
    (length : ∀ S ∈ R, S.card = k)
    (minimal : ∀ S ∈ R, ∀ T, symmDiff S T ∈ K → k ≤ T.card) : R.card ≤ V.card.choose k := by
  choose f sub le hit using shorten c letters
  rw [← card_powersetCard]
  refine card_le_card_of_injOn f (fun S hs => mem_powersetCard.mpr
    ⟨sub S,le_antisymm ((le S).trans_eq (length S hs)) (minimal S hs _ (hit S))⟩) ?_
  intro S hs T ht eq
  exact sep.unique c hs ht (hit S) (by rw [eq]; exact hit T)

lemma layer_entropy {n r : ℕ} (hk : 0 < k) (h : r ≤ n.choose k) :
    (k:ℝ)^k*r ≤ (Real.exp 1*n)^k := by
  by_cases kn : k ≤ n
  case neg =>
    rw [Nat.choose_eq_zero_of_lt (by omega)] at h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero]
    positivity
  have hn : 0 < n := hk.trans_le kn
  let x := (k:ℝ)/n
  have xp : 0 < x := by unfold x; positivity
  have b : x^k * (n.choose k : ℝ) ≤ (x+1)^n := by
    rw [add_pow]
    simpa only [one_pow,mul_one] using single_le_sum
      (f:=fun j => x^j * (1:ℝ)^(n-j) * (n.choose j:ℝ))
      (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le kn))
  have b' : x^k*r ≤ Real.exp 1 ^ k := calc
    _ ≤ x^k * (n.choose k:ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)
    _ ≤ (x+1)^n := b
    _ ≤ (Real.exp x)^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _
    _ = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; congr 1; unfold x; field_simp
  have t := mul_le_mul_of_nonneg_right b' (show 0 ≤ (n:ℝ)^k by positivity)
  rw [mul_right_comm,← mul_pow,← mul_pow,show x*n = k by unfold x; field_simp] at t
  exact t

variable [Fintype I]

def moment (φ : Cube I → ℝ) (S : Finset I) := ∑ x, φ x * walsh S x

def quotientCost (K : Finset (Finset I)) (w : I → ℕ) (φ : Cube I → ℝ) :=
  sInf {m : ℕ | ∃ S Z, Z ∈ K ∧ moment φ (symmDiff S Z) ≠ 0 ∧ (∑ i ∈ S, w i) = m}

def Discount (K : Finset (Finset I)) (w : I → ℕ) (φ : Cube I → ℝ) (A : ℕ) :=
  ∀ Z ∈ K, ∃ T : Finset I, (∑ i ∈ T, w i) ≤ A ∧
    ∃ b : Bool, ∀ x, φ x ≠ 0 → walsh Z x = sgn b * walsh T x

/-- Apply the discount to the *single combined shift*. No factor for the
number of bins or layers occurs. -/
theorem discount_once {φ : Cube I → ℝ} {W A : ℕ} (c : Closed K) (cheap : Discount K w φ A)
    (pure : ∀ S, moment φ S ≠ 0 → W ≤ ∑ i ∈ S, w i)
    (nonzero : ∃ S, moment φ S ≠ 0) : W ≤ A + quotientCost K w φ := by
  let U := {m : ℕ | ∃ S Z, Z ∈ K ∧ moment φ (symmDiff S Z) ≠ 0 ∧ (∑ i ∈ S, w i) = m}
  obtain ⟨F,hF⟩ := nonzero
  have empty : symmDiff F ∅ = F := by ext; simp [mem_symmDiff]
  have ex : U.Nonempty := ⟨_,F,∅,c.zero,by rwa [empty],rfl⟩
  obtain ⟨S,Z,hZ,hit,eq⟩ := Nat.sInf_mem ex
  obtain ⟨T,hT,b,sign⟩ := cheap Z hZ
  have h : moment φ (symmDiff S Z) = sgn b * moment φ (symmDiff S T) := by
    rw [moment,moment,mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hx : φ x = 0
    · simp [hx]
    rw [← walsh_mul,← walsh_mul,sign x hx]; ring
  have good : moment φ (symmDiff S T) ≠ 0 := fun e => hit (by rw [h,e,mul_zero])
  apply (pure _ good).trans
  apply (cost_xor w S T).trans
  rw [add_comm]
  exact Nat.add_le_add hT eq.le

end PartialComposition.PriceQuotient
