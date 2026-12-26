module

public import LookupDifferences

@[expose] public section

namespace PrimeLookup

open Finset

variable {ι : Type*} {p a : ℕ} {f : ℕ → ℤ}

/-- The alternating sum over the Boolean face supported on `S`. Weights may repeat
or vanish: the indices, not the weights, label the formal input variables. -/
def mixedCoeff (f : ℕ → ℤ) (w : ι → ℕ) (S : Finset ι) (c : ℕ) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * f (c + ∑ i ∈ T, w i)

theorem mixedCoeff_insert [DecidableEq ι] (f : ℕ → ℤ) (w : ι → ℕ) {S : Finset ι}
    {i : ι} (hi : i ∉ S) (c : ℕ) :
    mixedCoeff f w (insert i S) c = mixedCoeff f w S (c + w i) - mixedCoeff f w S c := by
  unfold mixedCoeff
  rw [sum_powerset_insert hi, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro T hT
  have hsub := mem_powerset.mp hT
  have hit : i ∉ T := fun h => hi (hsub h)
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hi, card_insert_of_notMem hit, sum_insert hit, ← add_assoc,
    Nat.add_sub_add_right, show S.card + 1 - T.card = S.card - T.card + 1 by omega, pow_succ]
  ring

/-- The multilinear expansion on all bit assignments, with offset `c`. -/
theorem weighted_expansion (f : ℕ → ℤ) (w : ι → ℕ) (S : Finset ι) (c : ℕ) (x : ι → Bool) :
    f (c + ∑ i ∈ S, w i * (x i).toNat) =
      ∑ T ∈ S.powerset, mixedCoeff f w T c * ∏ i ∈ T, ((x i).toNat : ℤ) := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp [mixedCoeff]
  | @insert i S hi ih =>
    rw [sum_insert hi, ← add_assoc, ih, sum_powerset_insert hi, ← sum_add_distrib]
    apply sum_congr rfl
    intro T hT
    have hit : i ∉ T := fun h => hi (mem_powerset.mp hT h)
    rw [mixedCoeff_insert f w hit, prod_insert hit]
    cases x i <;> simp
    ring

/-- A step of length `m` telescopes into `m` translated unit steps. -/
theorem mixedCoeff_shift (f : ℕ → ℤ) (w : ι → ℕ) (S : Finset ι) (c m : ℕ) :
    mixedCoeff f w S (c + m) - mixedCoeff f w S c =
      ∑ j ∈ range m, mixedCoeff (fwdDiff 1 f) w S (c + j) := by
  have h := sum_range_sub (fun j => mixedCoeff f w S (c + j)) m
  simp only [Nat.add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro j _
  unfold mixedCoeff
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  rw [← mul_sub, ← Nat.add_assoc c j 1, Nat.add_right_comm (c + j) 1]
  rfl

/-- Transfer any common divisor of the unit differences to arbitrary weighted shifts. -/
theorem mixedCoeff_dvd_of_difference (w : ι → ℕ) (S : Finset ι) (c : ℕ) {d : ℤ}
    (hd : ∀ t, d ∣ difference f S.card t) : d ∣ mixedCoeff f w S c := by
  classical
  induction S using Finset.induction_on generalizing f c with
  | empty => simpa [mixedCoeff, difference] using hd c
  | @insert i S hi ih =>
    rw [mixedCoeff_insert f w hi, mixedCoeff_shift]
    apply Finset.dvd_sum
    intro j _
    apply ih
    simpa only [card_insert_of_notMem hi, difference, Function.iterate_succ_apply] using hd

/-- Lemma 2 for the actual coefficient of the monomial indexed by `S`. -/
theorem mixedCoeff_dvd (hp : p.Prime) (ha : 0 < a) (hf : Function.Periodic f (p ^ a))
    (w : ι → ℕ) (S : Finset ι) (c s : ℕ)
    (hS : p ^ a - 1 + s * (p ^ a).totient < S.card) :
    (p : ℤ) ^ (s + 1) ∣ mixedCoeff f w S c :=
  mixedCoeff_dvd_of_difference w S c (fun t => difference_dvd hp ha hf s t hS)

/-- A modular gate also admits the expansion with arbitrary signed affine data,
by taking the least natural representatives in the residue ring. -/
theorem modular_gate_expansion (hp : p.Prime) (ha : 0 < a) (g : ZMod (p ^ a) → ℤ)
    (w : ι → ℤ) (S : Finset ι) (c : ℤ) :
    ∃ b : Finset ι → ℤ,
      (∀ x : ι → Bool, g ((c : ZMod (p ^ a)) + ∑ i ∈ S, (w i : ZMod (p ^ a)) * (x i).toNat) =
        ∑ T ∈ S.powerset, b T * ∏ i ∈ T, ((x i).toNat : ℤ)) ∧
      ∀ T s, p ^ a - 1 + s * (p ^ a).totient < T.card → (p : ℤ) ^ (s + 1) ∣ b T := by
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  let F : ℕ → ℤ := fun t => g t
  let W := fun i => (w i : ZMod (p ^ a)).val
  let C := (c : ZMod (p ^ a)).val
  have hF : Function.Periodic F (p ^ a) := by
    intro t
    simp only [F, Nat.cast_add, ZMod.natCast_self, add_zero]
  refine ⟨fun T => mixedCoeff F W T C, ?_, fun T s => mixedCoeff_dvd hp ha hF W T C s⟩
  intro x
  rw [← weighted_expansion F W S C x]
  simp only [F, W, C, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- Alternating the subset gates gives the unit-step coefficient times AND. -/
theorem mixedCoeff_bits (f : ℕ → ℤ) (x : ι → Bool) (S : Finset ι) (c : ℕ) :
    mixedCoeff f (fun i => (x i).toNat) S c =
      difference f S.card c * ∏ i ∈ S, ((x i).toNat : ℤ) := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp [mixedCoeff, difference]
  | @insert i S hi ih =>
    rw [mixedCoeff_insert _ _ hi, ih, ih, card_insert_of_notMem hi, prod_insert hi]
    cases x i <;> simp [difference, Function.iterate_succ_apply', fwdDiff, sub_mul]

/-- Normalize the boundary coefficient by an inverse of its unit part modulo `p`. -/
theorem lastResidue_normalized (hp : p.Prime) (ha : 0 < a) (s : ℕ) :
    ∃ k : ℤ, k * difference (lastResidue (p ^ a)) (p ^ a - 1 + s * (p ^ a).totient) 0 ≡
      (p : ℤ) ^ s [ZMOD (p : ℤ) ^ (s + 1)] := by
  obtain ⟨u, hu, h⟩ := lastResidue_unit hp ha s
  have hcop : IsCoprime (p : ℤ) u := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
    exact mt Int.natCast_dvd.mpr hu
  obtain ⟨l, k, hbez⟩ := hcop
  refine ⟨k, (h.mul_left k).trans ?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨l, ?_⟩
  linear_combination -(p : ℤ) ^ s * hbez

/-- The conjunction gadget at output exponent `s + 1`, with natural parallel-wire
multiplicities chosen once for all inputs, each strictly below the output modulus. -/
theorem lastResidue_conjunction (hp : p.Prime) (ha : 0 < a) (s : ℕ) (S : Finset ι)
    (hS : S.card = p ^ a - 1 + s * (p ^ a).totient) :
    ∃ m : Finset ι → ℕ, (∀ T, m T < p ^ (s + 1)) ∧ ∀ x : ι → Bool,
      (∑ T ∈ S.powerset, (m T : ℤ) * lastResidue (p ^ a) (∑ i ∈ T, (x i).toNat)) ≡
        (p : ℤ) ^ s * ∏ i ∈ S, ((x i).toNat : ℤ) [ZMOD (p : ℤ) ^ (s + 1)] := by
  obtain ⟨k, hk⟩ := lastResidue_normalized hp ha s
  let d := (p : ℤ) ^ (s + 1)
  have hd : 0 < d := pow_pos (by exact_mod_cast hp.pos) _
  let b := fun T : Finset ι => k * (-1 : ℤ) ^ (S.card - T.card)
  have hb (T) := Int.emod_nonneg (b T) hd.ne'
  refine ⟨fun T => (b T % d).toNat, ?_, ?_⟩
  · intro T
    have hlt := Int.emod_lt_of_pos (b T) hd
    rw [← Int.toNat_of_nonneg (hb T)] at hlt
    unfold d at hlt
    exact_mod_cast hlt
  intro x
  apply Int.ModEq.trans (b := k * mixedCoeff (lastResidue (p ^ a)) (fun i => (x i).toNat) S 0)
  · rw [mixedCoeff, mul_sum]
    apply Int.ModEq.sum
    intro T _
    rw [zero_add, ← mul_assoc, Int.toNat_of_nonneg (hb T)]
    exact (Int.mod_modEq (b T) d).mul_right _
  · rw [mixedCoeff_bits, ← mul_assoc, hS]
    exact hk.mul_right _

end PrimeLookup
