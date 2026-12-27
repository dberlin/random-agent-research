module

public import Model
public import Prop9Lemmas

@[expose] public section

namespace VectorScores

/-- The Hamming weight of the bitwise XOR of three words given directly as inputs. -/
def directWeight {ℓ : ℕ} (x : Fin 3 × Fin ℓ → Bool) : ℕ :=
  (Finset.univ.filter fun q : Fin ℓ => ((x (0, q) ^^ x (1, q)) ^^ x (2, q)) = true).card

namespace Prop9

open Finset

variable {ℓ : ℕ}

/-- The XOR of the three input bits at position `q`. -/
def xb (x : Fin 3 × Fin ℓ → Bool) (q : Fin ℓ) : Bool := (x (0, q) ^^ x (1, q)) ^^ x (2, q)

/-- Block length at level `j`. -/
def cc (p j : ℕ) : ℕ := (2 ^ p - 1) * 2 ^ j

/-- The `i`-th block of positions at level `j`. -/
def block (ℓ p j i : ℕ) : Finset (Fin ℓ) := univ.filter fun q : Fin ℓ => (q : ℕ) / cc p j = i

/-- The XOR weight inside a block. -/
def Wn (p : ℕ) (x : Fin 3 × Fin ℓ → Bool) (j i : ℕ) : ℕ :=
  ((block ℓ p j i).filter fun q => xb x q = true).card

theorem cc_pos {p : ℕ} (hp : 1 ≤ p) (j : ℕ) : 0 < cc p j := by
  have h2 : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  unfold cc
  exact Nat.mul_pos (by omega) (by positivity)

theorem card_block_le {p : ℕ} (hp : 1 ≤ p) (j i : ℕ) : (block ℓ p j i).card ≤ cc p j := by
  have hc := cc_pos hp j
  have h : (block ℓ p j i).card ≤ (Finset.Ico (i * cc p j) (i * cc p j + cc p j)).card := by
    apply Finset.card_le_card_of_injOn (fun q : Fin ℓ => (q : ℕ))
    · intro q hq
      have hq' : (q : ℕ) / cc p j = i := by simpa [block] using hq
      subst hq'
      simp only [coe_Ico, Set.mem_Ico]
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hc⟩
    · intro a _ b _ h
      exact Fin.ext h
  simpa using h

theorem Wn_zero_lt {p : ℕ} (hp : 1 ≤ p) (x : Fin 3 × Fin ℓ → Bool) (i : ℕ) :
    Wn p x 0 i < 2 ^ p := by
  have h1 : Wn p x 0 i ≤ (block ℓ p 0 i).card := card_filter_le _ _
  have h2 := card_block_le (ℓ := ℓ) hp 0 i
  have h3 : cc p 0 = 2 ^ p - 1 := by simp [cc]
  have h4 : 0 < 2 ^ p := by positivity
  omega

theorem Wn_succ (p : ℕ) (x : Fin 3 × Fin ℓ → Bool) (j i : ℕ) :
    Wn p x (j + 1) i = Wn p x j (2 * i) + Wn p x j (2 * i + 1) := by
  unfold Wn
  rw [← card_union_of_disjoint]
  · congr 1
    ext q
    simp only [block, mem_filter, mem_univ, true_and, mem_union]
    have hcc : cc p (j + 1) = cc p j * 2 := by unfold cc; rw [pow_succ, mul_assoc]
    rw [hcc, ← Nat.div_div_eq_div_mul]
    generalize (q : ℕ) / cc p j = a
    have ha : a / 2 = i ↔ a = 2 * i ∨ a = 2 * i + 1 := by omega
    rw [ha]
    tauto
  · rw [disjoint_left]
    intro q h1 h2
    simp only [block, mem_filter, mem_univ, true_and] at h1 h2
    exact absurd (h1.1.symm.trans h2.1) (by omega)

theorem Wn_eq_zero (p : ℕ) (x : Fin 3 × Fin ℓ → Bool) (j i : ℕ) (hi : ℓ / cc p j + 1 ≤ i) :
    Wn p x j i = 0 := by
  unfold Wn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro q hq
  exfalso
  have hq' : (q : ℕ) / cc p j = i := by simpa [block] using hq
  have := Nat.div_le_div_right (c := cc p j) q.2.le
  omega

theorem directWeight_eq (p : ℕ) (x : Fin 3 × Fin ℓ → Bool) :
    directWeight x = ∑ i ∈ range (ℓ / cc p p + 1), Wn p x p i := by
  unfold directWeight
  rw [card_eq_sum_card_fiberwise (f := fun q : Fin ℓ => (q : ℕ) / cc p p)
    (t := range (ℓ / cc p p + 1))]
  · apply sum_congr rfl
    intro i _
    unfold Wn block
    congr 1
    ext q
    simp [xb, and_comm]
  · intro q _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right q.2.le)

/-- The decoder: the digits kept at all nodes determine the weight. -/
theorem decode {p : ℕ} (hp : 1 ≤ p) (x x' : Fin 3 × Fin ℓ → Bool)
    (h : ∀ j, j < p → ∀ i, i < ℓ / cc p (j + 1) + 1 → ∀ s, s < 2 →
      (Wn p x (j + 1) i).testBit (p - (j + 1) + s) =
        (Wn p x' (j + 1) i).testBit (p - (j + 1) + s)) :
    directWeight x = directWeight x' := by
  have key : ∀ j, j ≤ p → ∀ i, Wn p x j i / 2 ^ (p - j) = Wn p x' j i / 2 ^ (p - j) := by
    intro j
    induction j with
    | zero =>
      intro _ i
      rw [Nat.sub_zero, Nat.div_eq_of_lt (Wn_zero_lt hp x i),
        Nat.div_eq_of_lt (Wn_zero_lt hp x' i)]
    | succ j ih =>
      intro hj i
      by_cases hi : i < ℓ / cc p (j + 1) + 1
      · have e1 : p - j = p - (j + 1) + 1 := by omega
        have ih' := ih (by omega)
        rw [e1] at ih'
        have h0 := h j (by omega) i hi 0 (by omega)
        have h1 := h j (by omega) i hi 1 (by omega)
        rw [Wn_succ, Wn_succ] at h0 h1 ⊢
        exact merge_step (by rw [ih', ih']) h0 h1
      · rw [Wn_eq_zero p x _ i (by omega), Wn_eq_zero p x' _ i (by omega)]
  rw [directWeight_eq p x, directWeight_eq p x']
  apply sum_congr rfl
  intro i _
  have := key p le_rfl i
  simpa using this

theorem geom_half (p : ℕ) : ∑ j ∈ range p, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2) ^ p := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, ih]; ring

theorem card_bound (ℓ p : ℕ) (hp : 1 ≤ p) :
    ((∑ j : Fin p, (ℓ / cc p (j + 1) + 1) * 2 : ℕ) : ℝ) ≤
      2 * (ℓ : ℝ) / (2 ^ p - 1) + 2 * p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (ℓ / cc p (j + 1) + 1) * 2) p]
  have hD : (0 : ℝ) < 2 ^ p - 1 := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
    linarith
  have hL : (0 : ℝ) ≤ (ℓ : ℝ) / (2 ^ p - 1) := div_nonneg (Nat.cast_nonneg _) hD.le
  have hterm : ∀ j ∈ range p, (((ℓ / cc p (j + 1) + 1) * 2 : ℕ) : ℝ) ≤
      2 * ((ℓ : ℝ) / (2 ^ p - 1)) * (1 / 2) ^ (j + 1) + 2 := by
    intro j _
    have h1 : ((ℓ / cc p (j + 1) : ℕ) : ℝ) ≤ (ℓ : ℝ) / (cc p (j + 1) : ℝ) := Nat.cast_div_le
    have h2 : (cc p (j + 1) : ℝ) = (2 ^ p - 1) * 2 ^ (j + 1) := by
      unfold cc
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      ring
    have h3 : (ℓ : ℝ) / ((2 ^ p - 1) * 2 ^ (j + 1)) =
        (ℓ : ℝ) / (2 ^ p - 1) * (1 / 2) ^ (j + 1) := by
      rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv ((ℓ : ℝ) / (2 ^ p - 1))]
    rw [h2, h3] at h1
    push_cast
    linarith
  rw [Nat.cast_sum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, geom_half, sum_const, card_range, nsmul_eq_mul]
  have hpw : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  have : 2 * ((ℓ : ℝ) / (2 ^ p - 1)) * (1 - (1 / 2) ^ p) ≤ 2 * (ℓ : ℝ) / (2 ^ p - 1) := by
    rw [mul_div_assoc]
    nlinarith
  linarith

/-! ### One digit as a parity of modulo-three tests -/

/-- The input set read by a test: positions `J`, with word `w q` chosen at position `q`. -/
def sec (J : Finset (Fin ℓ)) (w : Fin ℓ → Fin 3) : Finset (Fin 3 × Fin ℓ) :=
  J.image fun q => (w q, q)

/-- The parity of the number of occurrences of the test set `T`. -/
def coeff (A : Finset (Fin ℓ)) (k : ℕ) (T : Finset (Fin 3 × Fin ℓ)) : ZMod 2 :=
  ∑ S ∈ A.powersetCard k, ∑ w : Fin ℓ → Fin 3, ∑ J ∈ S.powerset,
    if sec J w = T then 1 else 0

theorem cast_two (n : ℕ) : (n : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem prod_expand (S : Finset (Fin ℓ)) (f : Fin 3 → Fin ℓ → ZMod 2) :
    ∏ q ∈ S, ∑ c, f c q = ∑ w : Fin ℓ → Fin 3, ∏ q ∈ S, f (w q) q := by
  have h1 : ∀ q, (∑ c : Fin 3, if q ∈ S then f c q else 1) =
      if q ∈ S then ∑ c, f c q else 1 := by
    intro q
    split
    · rfl
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      decide
  calc ∏ q ∈ S, ∑ c, f c q = ∏ q, if q ∈ S then ∑ c, f c q else 1 :=
        (Fintype.prod_ite_mem S _).symm
    _ = ∏ q, ∑ c : Fin 3, if q ∈ S then f c q else 1 := by simp_rw [h1]
    _ = ∑ w : Fin ℓ → Fin 3, ∏ q, if q ∈ S then f (w q) q else 1 := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
        apply sum_congr rfl
        intro w _
        exact Fintype.prod_ite_mem S _

theorem xb_sum (x : Fin 3 × Fin ℓ → Bool) (q : Fin ℓ) :
    (if xb x q = true then (1 : ZMod 2) else 0) =
      ∑ c : Fin 3, if x (c, q) = true then (1 : ZMod 2) else 0 := by
  rw [Fin.sum_univ_three]
  unfold xb
  cases x (0, q) <;> cases x (1, q) <;> cases x (2, q) <;> decide

theorem sum_sec (J : Finset (Fin ℓ)) (w : Fin ℓ → Fin 3) (g : Fin 3 × Fin ℓ → ZMod 3) :
    ∑ v ∈ sec J w, g v = ∑ q ∈ J, g (w q, q) := by
  unfold sec
  rw [sum_image]
  intro a _ b _ h
  exact (Prod.ext_iff.1 h).2

theorem digit_eq (A : Finset (Fin ℓ)) (e k : ℕ) (hk : k = 2 ^ e) (x : Fin 3 × Fin ℓ → Bool) :
    (bitv ((A.filter fun q => xb x q = true).card.testBit e) : ZMod 2) =
      ∑ T, coeff A k T *
        (if (∑ v ∈ T, (bitv (x v) : ZMod 3)) = 2 * (k : ZMod 3) + 1 then 1 else 0) := by
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.one_le_two_pow
  -- step A
  have hA : (bitv ((A.filter fun q => xb x q = true).card.testBit e) : ZMod 2) =
      ∑ S ∈ A.powersetCard k, if (∀ q ∈ S, xb x q = true) then 1 else 0 := by
    have hps : (A.filter fun q => xb x q = true).powersetCard k =
        (A.powersetCard k).filter fun S => ∀ q ∈ S, xb x q = true := by
      ext S
      simp only [mem_powersetCard, mem_filter, subset_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun q hq => (h1 hq).1, h2⟩, fun q hq => (h1 hq).2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun q hq => ⟨h1 hq, h3 q hq⟩, h2⟩
    rw [← Finset.natCast_card_filter, ← hps, card_powersetCard, cast_two, hk]
    simp only [choose_two_pow_odd]
    rfl
  -- step B
  have hB : ∀ S ∈ A.powersetCard k, (if (∀ q ∈ S, xb x q = true) then (1 : ZMod 2) else 0) =
      ∑ w : Fin ℓ → Fin 3, ∑ J ∈ S.powerset,
        if (∑ v ∈ sec J w, (bitv (x v) : ZMod 3)) = 2 * (k : ZMod 3) + 1 then 1 else 0 := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hne : S.Nonempty := by rw [← card_pos]; omega
    have h1 : (if (∀ q ∈ S, xb x q = true) then (1 : ZMod 2) else 0) =
        ∏ q ∈ S, if xb x q = true then (1 : ZMod 2) else 0 := by
      rw [Finset.prod_ite_zero, prod_const_one]
      congr
    rw [h1, prod_congr rfl (fun q _ => xb_sum x q),
      prod_expand S (fun c q => if x (c, q) = true then (1 : ZMod 2) else 0)]
    apply sum_congr rfl
    intro w _
    have h2 : (∏ q ∈ S, if x (w q, q) = true then (1 : ZMod 2) else 0) =
        (((S.powerset.filter fun J => (∑ q ∈ J, (if x (w q, q) then (1 : ZMod 3) else 0)) =
          2 * (S.card : ZMod 3) + 1).card : ℕ) : ZMod 2) := by
      rw [prod_eq_subset_tests S hne (fun q => x (w q, q)), Finset.prod_ite_zero, prod_const_one]
    rw [h2, Finset.natCast_card_filter, hS.2]
    apply sum_congr rfl
    intro J _
    rw [sum_sec]
    rfl
  rw [hA, sum_congr rfl hB]
  unfold coeff
  simp_rw [Finset.sum_mul]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  apply sum_congr rfl
  intro J _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-! ### The representation -/

/-- Gates `(T, ρ)` test whether the number of ones among the inputs in `T` is `ρ` modulo
three; score `b` uses the tests for the `k b`-subsets of `A b`. -/
def mkRep {B : Type} (A : B → Finset (Fin ℓ)) (k : B → ℕ) :
    Rep (Fin 3 × Fin ℓ) Empty (Finset (Fin 3 × Fin ℓ) × ZMod 3) B Empty where
  bottom := fun g => g.elim
  midBot := fun _ g => g.elim
  midIn := fun i v => if v ∈ i.1 then 1 else 0
  midOff := fun _ => 0
  midAcc := fun i z => decide (z = i.2)
  binMid := fun b i => if i.2 = 2 * (k b : ZMod 3) + 1 then coeff (A b) (k b) i.1 else 0
  binBot := fun _ g => g.elim
  binIn := fun _ _ => 0
  binOff := fun _ => 0
  terMid := fun d => d.elim
  terBot := fun d => d.elim
  terIn := fun d => d.elim
  terOff := fun d => d.elim
  table := fun _ _ => false

theorem mkRep_mid {B : Type} (A : B → Finset (Fin ℓ)) (k : B → ℕ)
    (i : Finset (Fin 3 × Fin ℓ) × ZMod 3) (x : Fin 3 × Fin ℓ → Bool) :
    (mkRep A k).mid i x = decide ((∑ v ∈ i.1, (bitv (x v) : ZMod 3)) = i.2) := by
  simp [Rep.mid, Rep.midArg, mkRep]

theorem mkRep_score {B : Type} (A : B → Finset (Fin ℓ)) (k : B → ℕ) (b : B) (e : ℕ)
    (hk : k b = 2 ^ e) (x : Fin 3 × Fin ℓ → Bool) :
    (mkRep A k).binScore b x =
      bitv (((A b).filter fun q => xb x q = true).card.testBit e) := by
  rw [digit_eq (A b) e (k b) hk x]
  unfold Rep.binScore
  simp only [mkRep_mid]
  simp only [mkRep, univ_eq_empty, sum_empty, zero_mul, sum_const_zero, add_zero, zero_add]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro T _
  simp [bitv]

theorem coeff_ne_zero {A : Finset (Fin ℓ)} {k : ℕ} {T : Finset (Fin 3 × Fin ℓ)}
    (h : coeff A k T ≠ 0) : ∃ J w, J ⊆ A ∧ J.card ≤ k ∧ sec J w = T := by
  by_contra hne
  apply h
  unfold coeff
  apply sum_eq_zero; intro S hS
  apply sum_eq_zero; intro w _
  apply sum_eq_zero; intro J hJ
  rw [mem_powersetCard] at hS
  rw [mem_powerset] at hJ
  split
  · rename_i hT
    exact absurd ⟨J, w, hJ.trans hS.1, hS.2 ▸ card_le_card hJ, hT⟩ hne
  · rfl

/-- All test sets that may occur in a score for `(A, k)`. -/
def gateSet (A : Finset (Fin ℓ)) (k : ℕ) : Finset (Finset (Fin 3 × Fin ℓ)) :=
  (A.powerset.filter fun J => J.card ≤ k).biUnion fun J =>
    univ.image fun w : Fin ℓ → Fin 3 => sec J w

theorem card_sec_image (J : Finset (Fin ℓ)) :
    (univ.image fun w : Fin ℓ → Fin 3 => sec J w).card ≤ 3 ^ J.card := by
  have hsub : (univ.image fun w : Fin ℓ → Fin 3 => sec J w) ⊆
      (univ : Finset (↥J → Fin 3)).image (fun u => J.attach.image fun q => (u q, q.1)) := by
    intro T hT
    rw [mem_image] at hT ⊢
    obtain ⟨w, -, rfl⟩ := hT
    refine ⟨fun q => w q.1, mem_univ _, ?_⟩
    ext v
    simp [sec]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp

theorem card_gateSet_le (A : Finset (Fin ℓ)) (k : ℕ) :
    (gateSet A k).card ≤ ∑ i ∈ range (k + 1), A.card.choose i * 3 ^ i := by
  unfold gateSet
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum fun J _ => card_sec_image J).trans ?_
  rw [← sum_fiberwise_of_maps_to (g := fun J : Finset (Fin ℓ) => J.card) (t := range (k + 1))]
  · apply sum_le_sum
    intro i _
    rw [sum_congr rfl (g := fun _ => 3 ^ i)
      (by intro J hJ; rw [(mem_filter.1 hJ).2])]
    rw [sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    rw [← card_powersetCard]
    apply card_le_card
    intro J hJ
    simp only [mem_filter, mem_powerset, mem_powersetCard] at hJ ⊢
    exact ⟨hJ.1.1, hJ.2⟩
  · intro J hJ
    simp only [mem_filter, mem_powerset, mem_range] at hJ ⊢
    omega

theorem mkRep_count {B : Type} (A : B → Finset (Fin ℓ)) (k : B → ℕ) (b : B) :
    ((mkRep A k).oddMid b).card ≤ ∑ i ∈ range (k b + 1), (A b).card.choose i * 3 ^ i := by
  refine le_trans ?_ (card_gateSet_le (A b) (k b))
  have hsub : (mkRep A k).oddMid b ⊆ gateSet (A b) (k b) ×ˢ {2 * (k b : ZMod 3) + 1} := by
    intro i hi
    have hi' : (if i.2 = 2 * (k b : ZMod 3) + 1 then coeff (A b) (k b) i.1 else 0) ≠ 0 := by
      simpa [Rep.oddMid, mkRep] using hi
    rw [mem_product, mem_singleton]
    by_cases h2 : i.2 = 2 * (k b : ZMod 3) + 1
    · simp only [h2, ↓reduceIte] at hi'
      obtain ⟨J, w, hJ, hc, hT⟩ := coeff_ne_zero hi'
      refine ⟨?_, h2⟩
      simp only [gateSet, mem_biUnion, mem_filter, mem_powerset, mem_image, mem_univ, true_and]
      exact ⟨J, ⟨hJ, hc⟩, w, hT⟩
    · simp [h2] at hi'
  simpa using card_le_card hsub

theorem bitv_inj {a b : Bool} (h : (bitv a : ZMod 2) = bitv b) : a = b := by
  cases a <;> cases b <;> simp [bitv] at h ⊢

end Prop9

open Prop9 in
/-- Proposition 9. With `t = 2^p ≥ 2`: the XOR weight of three directly given words of length
`ℓ` is a function of at most `2ℓ/(t-1) + 2 log t` binary scores, each using at most `12^t`
weighted modulo-three gates on input bits; no bottom gates and no ternary scores. -/
theorem proposition9 (ℓ p : ℕ) (hp : 1 ≤ p) :
    ∃ (I B : Type) (_ : Fintype I) (_ : Fintype B)
      (R : Rep (Fin 3 × Fin ℓ) Empty I B Empty) (dec : (B → ZMod 2) → ℕ),
      (Fintype.card B : ℝ) ≤ 2 * (ℓ : ℝ) / (2 ^ p - 1) + 2 * p ∧
      (∀ b, (R.oddMid b).card ≤ 12 ^ 2 ^ p) ∧
      ∀ x, dec (fun b => R.binScore b x) = directWeight x := by
  classical
  let B : Type := Σ j : Fin p, Fin (ℓ / cc p ((j : ℕ) + 1) + 1) × Fin 2
  let A : B → Finset (Fin ℓ) := fun b => block ℓ p ((b.1 : ℕ) + 1) (b.2.1 : ℕ)
  let k : B → ℕ := fun b => 2 ^ (p - ((b.1 : ℕ) + 1) + (b.2.2 : ℕ))
  have hscore : ∀ (b : B) (x : Fin 3 × Fin ℓ → Bool), (mkRep A k).binScore b x =
      bitv ((Wn p x ((b.1 : ℕ) + 1) (b.2.1 : ℕ)).testBit
        (p - ((b.1 : ℕ) + 1) + (b.2.2 : ℕ))) :=
    fun b x => mkRep_score A k b _ rfl x
  refine ⟨Finset (Fin 3 × Fin ℓ) × ZMod 3, B, inferInstance, inferInstance, mkRep A k,
    fun s => if h : ∃ x, (fun b => (mkRep A k).binScore b x) = s
      then directWeight (Classical.choose h) else 0, ?_, ?_, ?_⟩
  · have hc : Fintype.card B = ∑ j : Fin p, (ℓ / cc p ((j : ℕ) + 1) + 1) * 2 := by
      simp [B, Fintype.card_sigma]
    rw [hc]
    exact card_bound ℓ p hp
  · intro b
    refine (mkRep_count A k b).trans ?_
    have hj : (b.1 : ℕ) < p := b.1.2
    have hs : (b.2.2 : ℕ) < 2 := b.2.2.2
    refine gate_count_bound (j := (b.1 : ℕ) + 1) (by omega) (by omega) ?_ ?_
    · exact card_block_le hp _ _
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro x
    have hex : ∃ x', (fun b => (mkRep A k).binScore b x') =
        fun b => (mkRep A k).binScore b x := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    apply decode hp
    intro j hj i hi s hs
    have h1 : (mkRep A k).binScore ⟨⟨j, hj⟩, ⟨i, hi⟩, ⟨s, hs⟩⟩ (Classical.choose hex) =
        (mkRep A k).binScore ⟨⟨j, hj⟩, ⟨i, hi⟩, ⟨s, hs⟩⟩ x :=
      congrFun hspec ⟨⟨j, hj⟩, ⟨i, hi⟩, ⟨s, hs⟩⟩
    rw [hscore, hscore] at h1
    exact bitv_inj h1

end VectorScores
