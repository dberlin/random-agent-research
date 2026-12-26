module

public import HiddenMedoid

@[expose] public section
namespace LeakyCovers.PairScore
open Finset FacetErosion HiddenMedoid

variable {I Z : Type*} [Fintype I] [DecidableEq I]

abbrev Bits (s : Finset I) := ↥s → Bool

/-- Per exterior, one sweep of each private cube, not their product. -/
abbrev Query (Z : Type*) (D E : Finset I) :=
  Z × Bits (D ∪ E)ᶜ × (Bits (E \ D) ⊕ Bits (D \ E))

def joinBits (D E : Finset I) (o : Bits (D ∪ E)ᶜ) (a : Bits (E \ D))
    (b : Bits (D \ E)) (c : Bits (D ∩ E)) (i : I) : Bool :=
  if hd : i ∈ D then
    if he : i ∈ E then c ⟨i, mem_inter.mpr ⟨hd, he⟩⟩ else b ⟨i, mem_sdiff.mpr ⟨hd, he⟩⟩
  else if he : i ∈ E then a ⟨i, mem_sdiff.mpr ⟨he, hd⟩⟩
  else o ⟨i, mem_compl.mpr (by simp [hd, he])⟩

/-- The list of actual input points is fixed before learning any output. -/
def point (D E : Finset I) : Query Z D E → Z × (I → Bool)
  | (z, o, .inl a) => (z, joinBits D E o a (fun _ => false) (fun _ => false))
  | (z, o, .inr b) => (z, joinBits D E o (fun _ => false) b (fun _ => false))

private def splitCube (D E : Finset I) :
    (I → Bool) ≃ Bits (D ∪ E)ᶜ × Bits (E \ D) × Bits (D \ E) × Bits (D ∩ E) where
  toFun x := (fun i => x i, fun i => x i, fun i => x i, fun i => x i)
  invFun y := joinBits D E y.1 y.2.1 y.2.2.1 y.2.2.2
  left_inv x := by
    funext i
    by_cases hd : i ∈ D <;> by_cases he : i ∈ E <;> simp [joinBits, hd, he]
  right_inv := by
    rintro ⟨o,a,b,c⟩
    refine Prod.ext (funext ?_) (Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext ?_)))
    · intro i
      have h := mem_compl.mp i.property
      simp only [mem_union, not_or] at h
      simp [joinBits, h.1, h.2]
    · intro i
      have h := mem_sdiff.mp i.property
      simp [joinBits, h.1, h.2]
    · intro i
      have h := mem_sdiff.mp i.property
      simp [joinBits, h.1, h.2]
    · intro i
      have h := mem_inter.mp i.property
      simp [joinBits, h.1, h.2]

def crossCount {A B : Type*} [Fintype A] [Fintype B]
    (p : A → Bool) (r : B → Bool) : ℕ :=
  let u := ∑ a, Bool.toNat (p a)
  let v := ∑ b, Bool.toNat (r b)
  u * (Fintype.card B - v) + (Fintype.card A - u) * v

private theorem zeros {A : Type*} [Fintype A] (p : A → Bool) :
    Fintype.card A - ∑ a, Bool.toNat (p a) = ∑ a, Bool.toNat (!(p a)) := by
  have h : (∑ a, Bool.toNat (!(p a))) + (∑ a, Bool.toNat (p a)) = Fintype.card A := by
    rw [← sum_add_distrib]
    have one (a : A) : Bool.toNat (!(p a)) + Bool.toNat (p a) = 1 := by cases p a <;> rfl
    simp only [one, sum_const, card_univ, smul_eq_mul, mul_one]
  omega

private theorem crossCount_eq {A B : Type*} [Fintype A] [Fintype B]
    (p : A → Bool) (r : B → Bool) :
    crossCount p r = ∑ a, ∑ b, if p a = r b then 0 else 1 := by
  dsimp only [crossCount]
  rw [zeros, zeros, sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl; intro a _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro b _
  cases p a <;> cases r b <;> rfl

variable [Fintype Z]

/-- Integer postprocessing only. The common erased bits contribute their
multiplicity, without any oracle calls. -/
def numerator (D E : Finset I) (answers : Query Z D E → Bool) : ℕ :=
  (∑ z, ∑ o, crossCount (fun a => answers (z,o,.inl a)) (fun b => answers (z,o,.inr b))) *
    2 ^ (D ∩ E).card

def count (f : Z → (I → Bool) → Bool) (D E : Finset I) : ℕ :=
  numerator D E (Function.uncurry f ∘ point D E)

omit [Fintype I] in
private theorem bits_card (s : Finset I) : Fintype.card (Bits s) = 2 ^ s.card := by
  simp [Bits]

/-- Number of queries with multiplicity, including the two coincident
sweeps when D = E. The exterior may itself include any number of outer bits. -/
theorem evaluations {s q : ℕ} (hZ : Fintype.card Z = 2 ^ s) (D E : Finset I)
    (hd : D.card = q) (he : E.card = q) :
    Fintype.card (Query Z D E) = 2 ^ (s + Fintype.card I - q + 1) := by
  have h₁ := card_sdiff_add_card_inter E D
  have h₂ := card_sdiff_add_card_inter D E
  rw [inter_comm] at h₁
  have h₃ := card_union_add_card_inter D E
  have h₄ := card_le_univ (D ∪ E)
  have e₁ : s + (D ∪ E)ᶜ.card + (E \ D).card = s + Fintype.card I - q := by
    rw [card_compl]; omega
  have e₂ : (D \ E).card = (E \ D).card := by omega
  simp only [Query, Fintype.card_prod, Fintype.card_sum, bits_card, hZ, e₂]
  rw [← mul_assoc, mul_add, ← pow_add, ← pow_add, e₁, pow_succ, mul_two]

private theorem count_eq (f : Z → (I → Bool) → Bool) (D E : Finset I) :
    count f D E = ∑ x, if liftTable f D x = liftTable f E x then 0 else 1 := by
  unfold count numerator
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl; intro z _
  rw [← Equiv.sum_comp (splitCube D E).symm]
  simp only [Fintype.sum_prod_type, crossCount_eq, sum_mul, Function.comp_apply,
    Function.uncurry_apply_pair, point]
  apply sum_congr rfl; intro o _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  rw [← bits_card, ← Nat.cast_id (Fintype.card (Bits (D ∩ E))), mul_comm,
    ← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_congr rfl; intro c _
  have left : liftTable f D (z, joinBits D E o a b c) =
      f z (joinBits D E o a (fun _ => false) (fun _ => false)) := by
    apply congrArg (f z); funext i
    by_cases hd : i ∈ D <;> by_cases he : i ∈ E <;> simp [joinBits, hd, he]
  have right : liftTable f E (z, joinBits D E o a b c) =
      f z (joinBits D E o (fun _ => false) b (fun _ => false)) := by
    apply congrArg (f z); funext i
    by_cases hd : i ∈ D <;> by_cases he : i ∈ E <;> simp [joinBits, hd, he]
  change _ = if liftTable f D (z,joinBits D E o a b c) = liftTable f E (z,joinBits D E o a b c)
    then 0 else 1
  rw [left, right]

/-- Exact normalized Hamming disagreement, without any vote hypotheses. -/
theorem exact_pair {s : ℕ} (hZ : Fintype.card Z = 2 ^ s)
    (f : Z → (I → Bool) → Bool) (D E : Finset I) :
    disagreement (liftTable f D) (liftTable f E) =
      (count f D E : ℝ) / 2 ^ (s + Fintype.card I) := by
  rw [disagreement, avg, count_eq, Fintype.card_prod, hZ, Fintype.card_fun, Fintype.card_bool]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, Nat.cast_sum]
  congr 1
  apply sum_congr rfl; intro x _
  by_cases h : liftTable f D x = liftTable f E x <;> simp [ind,h]

/-- The full-cube sum is used only in the proof of the integer bit bound. -/
theorem count_le {s : ℕ} (hZ : Fintype.card Z = 2 ^ s)
    (f : Z → (I → Bool) → Bool) (D E : Finset I) :
    count f D E ≤ 2 ^ (s + Fintype.card I) := by
  rw [count_eq]
  calc
    _ ≤ ∑ _ : Z × (I → Bool), (1 : ℕ) := by
      apply sum_le_sum; intro x _
      split <;> simp
    _ = _ := by simp [hZ, pow_add]

/-- Comparing integer sums, with repeated cuts kept, implements exactly
the score ordering used by the hidden medoid theorem, including its ties. -/
theorem score_le_iff {Ω : Type*} [Fintype Ω] {s : ℕ} (hZ : Fintype.card Z = 2 ^ s)
    (f : Z → (I → Bool) → Bool) (D : Ω → Finset I) (i j : Ω) :
    score (fun k => liftTable f (D k)) i ≤ score (fun k => liftTable f (D k)) j ↔
    (∑ k, count f (D k) (D i)) ≤ ∑ k, count f (D k) (D j) := by
  let _ : Nonempty Ω := ⟨i⟩
  simp only [HiddenMedoid.score, avg, exact_pair hZ, div_eq_mul_inv, ← sum_mul]
  rw [mul_le_mul_iff_left₀ (by positivity), mul_le_mul_iff_left₀ (by positivity)]
  norm_cast

#check evaluations
#print axioms evaluations
#check exact_pair
#print axioms exact_pair
#check count_le
#print axioms count_le
#check score_le_iff
#print axioms score_le_iff
end LeakyCovers.PairScore
