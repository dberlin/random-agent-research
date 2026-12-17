module
public import NarrowBase

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget SieveModel
open scoped Classical

/-- An exact product of more than b distinct primes above the cut, after removing p. -/
def many (m d b p : ℕ) := univ.filter fun x : Input m =>
  ∃ V : Finset ℕ, b < V.card ∧ (∀ q ∈ V, Nat.Prime q ∧ 2^d < q) ∧
    number x = p * periodOf V

def highPrimes (m d : ℕ) := (Nat.primesLE (2^(m+3))).filter (2^d < ·)

private lemma symm_bound (U : Finset ℕ) (i : ℕ) :
    (∑ V ∈ U.powersetCard i, 1 / (periodOf V : ℝ)) ≤ (harmonic U)^i / i.factorial := by
  induction U using Finset.induction_on generalizing i with
  | empty =>
    cases i with
    | zero => simp [periodOf]
    | succ i =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp [harmonic]
  | @insert p U hp ih =>
    cases i with
    | zero => simp [periodOf]
    | succ i =>
      have avoid {V} (h : V ∈ U.powersetCard i) : p ∉ V :=
        fun ht => hp ((mem_powersetCard.mp h).1 ht)
      have inj : Set.InjOn (fun V : Finset ℕ => insert p V) (U.powersetCard i : Set (Finset ℕ)) := by
        intro V hV W hW he
        simpa [avoid hV, avoid hW] using congrArg (fun T : Finset ℕ => T.erase p) he
      have dis : Disjoint (U.powersetCard (i+1)) ((U.powersetCard i).image (insert p)) := by
        refine disjoint_left.mpr ?_
        intro V hV h
        obtain ⟨W,_,rfl⟩ := mem_image.mp h
        exact hp ((mem_powersetCard.mp hV).1 (mem_insert_self ..))
      rw [powersetCard_succ_insert hp, sum_union dis, sum_image inj]
      have e : (∑ V ∈ U.powersetCard i, 1 / (periodOf (insert p V) : ℝ)) =
          (1 / (p:ℝ)) * ∑ V ∈ U.powersetCard i, 1 / (periodOf V : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl; intro V hV
        simp [periodOf,prod_insert (avoid hV),mul_comm]
      rw [e]
      apply (add_le_add (ih (i+1)) (mul_le_mul_of_nonneg_left (ih i) (by positivity))).trans
      have hn : 0 ≤ harmonic U := sum_nonneg fun _ _ => by positivity
      have hb := pow_add_mul_le_add_pow hn (b:=1/(p:ℝ)) (by positivity) (i+1)
      rw [show harmonic (insert p U) = harmonic U + 1/(p:ℝ) by simp [harmonic,hp,add_comm],
        Nat.factorial_succ,Nat.cast_mul]
      apply le_trans _ (div_le_div_of_nonneg_right hb (by positivity))
      rw [Nat.add_sub_cancel]
      exact le_of_eq (by field_simp)

/-- Counting only primes above 2^d lets the theta bound pay for d directly. -/
private lemma last_prime (d X a : ℕ) (hd : 0 < d) (ha : 0 < a) :
    (((Nat.primesLE (X/a)).filter (2^d < ·)).card : ℝ) ≤ 2 * X / (d * (a:ℝ)) := by
  let S := (Nat.primesLE (X/a)).filter (2^d < ·)
  have h : (S.card:ℝ) * ((d:ℝ) * log 2) ≤ log 4 * ↑(X/a) := calc
    _ = ∑ _ ∈ S, (d:ℝ) * log 2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, log p := by
      apply sum_le_sum; intro p hp
      rw [← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast (mem_filter.mp hp).2.le)
    _ ≤ ∑ p ∈ Nat.primesLE (X/a), log p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => log_natCast_nonneg _)
    _ ≤ _ := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have h' : (S.card:ℝ)*d ≤ 2*↑(X/a) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < log 2)
    linarith only [h]
  rw [le_div_iff₀ (by positivity),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg a)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self X a) (by norm_num)

/-- Finite version of (16), with the actual harmonic mass of the high primes. -/
theorem many_count (m d b p : ℕ) (hd : 0 < d) (hp : 0 < p) :
    ((many m d b p).card:ℝ) ≤ 16 * 2^m / (d * (p:ℝ)) *
      ∑ i ∈ Ico b ((highPrimes m d).card+1), (harmonic (highPrimes m d))^i / i.factorial := by
  let X : ℕ := 2^(m+3)
  let U := highPrimes m d
  let I := Ico b (U.card+1)
  let R (V : Finset ℕ) := ((Nat.primesLE (X/(p * periodOf V))).filter (2^d < ·)).image
    (fun q => p * periodOf V * q)
  have sub : (many m d b p).image number ⊆ I.biUnion fun i => (U.powersetCard i).biUnion R := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨V,hb,hV,he⟩ := (mem_filter.mp hx).2
    have hX : number x ≤ X := by unfold X; rw [pow_add,mul_comm]; exact (number_range x).2.le
    have hU : V ⊆ U := by
      intro q hq
      have hdv : q ∣ number x := he.symm ▸ dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) _
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by have := (number_range x).1;omega)
        hdv).trans hX,(hV q hq).1⟩,(hV q hq).2⟩
    obtain ⟨q,hq⟩ := card_pos.mp (Nat.zero_le b |>.trans_lt hb)
    have hsub := (erase_subset q V).trans hU
    have hq' := hV q hq
    have he' : p * periodOf (V.erase q) * q = number x := by
      rw [he,mul_assoc]; exact congrArg (p * ·) (prod_erase_mul _ id hq)
    refine mem_biUnion.mpr ⟨(V.erase q).card,mem_Ico.mpr ⟨?_,Nat.lt_succ_of_le (card_le_card hsub)⟩,
      mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨hsub,rfl⟩,mem_image.mpr ⟨q,
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hq'.1⟩,hq'.2⟩,he'⟩⟩⟩
    · rw [card_erase_of_mem hq]; omega
    · have hv := period_pos (U:=V.erase q) (fun r hr => (hV r (mem_erase.mp hr).2).1)
      rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,he']; exact hX
  have hc := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le))
  rw [card_image_of_injective _ number_inj] at hc
  refine le_trans (b:=∑ i ∈ I, ∑ V ∈ U.powersetCard i, ((R V).card:ℝ)) (by exact_mod_cast hc) ?_
  rw [mul_sum]
  apply sum_le_sum; intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_left (symm_bound U i) (by positivity))
  rw [mul_sum]
  apply sum_le_sum; intro V hV
  have hv := period_pos (U:=V) (fun r hr => (Nat.mem_primesLE.mp (mem_filter.mp
    ((mem_powersetCard.mp hV).1 hr)).1).2)
  refine le_trans (Nat.cast_le.mpr card_image_le) ((last_prime d X (p * periodOf V) hd
    (by positivity)).trans ?_)
  unfold X
  push_cast
  rw [pow_add]
  exact le_of_eq (by field_simp; ring)

/-- Exponential tilting at 2 controls every truncation of the factorial tail. -/
theorem factorial_tail (b L : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (∑ i ∈ Ico b L, H^i / i.factorial) ≤ exp (2*H) / 2^b := by
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by positivity : 0 ≤ 2*H) L)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show Ico b L ⊆ range L from fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => by positivity))
  apply sum_le_sum; intro i hi
  rw [mul_pow,div_mul_eq_mul_div,mul_comm (H^i)]
  gcongr
  · norm_num
  · exact (mem_Ico.mp hi).1

#print axioms many_count
#print axioms factorial_tail
end LeastPrimeBitBounds.Narrow
