module

public import LookupBudget
public import IntervalTable

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical

variable {D : Type} {k m N C : ℕ}

def monotoneBudget (k m N : ℕ) : ℕ :=
  let p := 2 * Nat.clog 2 k
  dyadicBudget k m p + 7 * (groups N (2^p) + 1) * (Nat.clog 2 m + Nat.clog 2 N + 1)

/-- Compute all the bits, not just the quotient. Concatenating the two programs
needs no selector on the outputs: each bit has a fixed source. -/
theorem monotoneLookup (pos : Fin (Nat.clog 2 m) → D) (f : Fin m → Fin N)
    (hf : Monotone f) (he : 0 < batchWidth k) :
    Fits (univ.image (binaryTable pos (fun i (j : Fin (Nat.clog 2 N)) => (f i).val.testBit j.val)))
      (monotoneBudget k m N) := by
  let p := 2 * Nat.clog 2 k
  let word := fun i (j : Fin p) => (f i).val.testBit j.val
  have lo : Fits (univ.image (binaryTable pos word)) (dyadicBudget k m p) := by
    revert pos
    rw [← (address_rounding k m).1]
    intro pos
    obtain ⟨l,hl,nl,all⟩ := binaryLookup pos word he
    rw [Fintype.card_fin] at nl
    exact ⟨l,hl,nl.trans (unpadded_le _ _ _ _ he),all⟩
  obtain ⟨a,ha,na,low⟩ := lo
  obtain ⟨b,hb,nb,high⟩ := monotoneHighBits pos f hf p
  refine ⟨a ++ b, Clone.concatenate ha hb, ?_, ?_⟩
  · rw [List.length_append]; exact Nat.add_le_add na nb
  intro g hg
  obtain ⟨j,_,rfl⟩ := mem_image.mp hg
  by_cases h : j.val < p
  · exact (low _ (mem_image_of_mem _ (mem_univ (⟨j.val,h⟩ : Fin p)))).mono (by simp)
  · let q : Fin (Nat.clog 2 N - p) := ⟨j.val - p, by omega⟩
    have eq (i : Fin m) : (f i).val.testBit j.val =
        ((f i).val / 2^p).testBit q.val := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      rw [show p + q.val = j.val by unfold q; simp; omega]
    have same : binaryTable pos (fun i (t : Fin (Nat.clog 2 N)) => (f i).val.testBit t.val) j =
        binaryTable pos (fun i (t : Fin (Nat.clog 2 N - p)) =>
          ((f i).val / 2^p).testBit t.val) q := by
      funext x u; simp only [binaryTable, eq]
    rw [same]
    exact (high _ (mem_image_of_mem _ (mem_univ q))).mono (by simp)

private theorem width_le (hm : m ≤ C * 2^k) : Nat.clog 2 m ≤ k + C := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add, Nat.mul_comm]
  exact hm.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

private theorem sq_le (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [Nat.pow_succ 2]; nlinarith

/-- The short-word and run charges together are O(2^k log k / k). -/
theorem monotone_rate (hk : 4 ≤ k) (hc : C ≤ k) (hj : 12 * Nat.clog 2 k ≤ k)
    (hm : m ≤ C * 2^k) (hn : N ≤ C * 2^k) :
    k * monotoneBudget k m N ≤ ((85*C+130)*Nat.clog 2 k)*2^k := by
  let j := Nat.clog 2 k
  let p := 2*j
  let g := groups N (2^p)
  have jpos : 1 ≤ j := Nat.clog_pos (by decide) (by omega)
  have sq := sq_le hk
  have gp : g*k^2 ≤ N + 2^p := by
    have h : k^2 ≤ 2^p := by
      unfold p; rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) k) _
    exact (Nat.mul_le_mul_left g h).trans ((Nat.div_mul_le_self (N + 2^p - 1) (2^p)).trans (by omega))
  have high : (g+1)*k^2 ≤ (C+2)*2^k := by
    have hp : 2^p ≤ 2^k := Nat.pow_le_pow_right (by decide) (by unfold p j; omega)
    rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
  have w : Nat.clog 2 m + Nat.clog 2 N + 1 ≤ 5*k := by
    have := width_le hm; have := width_le hn; omega
  have cost : k * (7 * (g+1) * (Nat.clog 2 m + Nat.clog 2 N + 1)) ≤ 35 * ((C+2)*2^k)*j := calc
    _ ≤ k * (7 * (g+1) * (5*k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w)
    _ = 35 * ((g+1)*k^2) := by ring
    _ ≤ 35 * ((C+2)*2^k) := Nat.mul_le_mul_left _ high
    _ ≤ _ := Nat.le_mul_of_pos_right _ jpos
  unfold monotoneBudget
  rw [Nat.mul_add]
  refine (Nat.add_le_add (dyadic_rate (by omega) hc hj hm (by omega)) cost).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _) _).trans ?_
  unfold j; exact le_of_eq (by ring)

/-- Uniform o(2^k) lookup for any monotone list, with shortest zero-padded addresses. -/
theorem monotone_eventually (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ {m N : ℕ} {D : Type}, m ≤ C*2^k → N ≤ C*2^k →
      ∀ (pos : Fin (Nat.clog 2 m) → D) (f : Fin m → Fin N), Monotone f →
        Fits (univ.image (binaryTable pos (fun i (j : Fin (Nat.clog 2 N)) => (f i).val.testBit j.val)))
          (monotoneBudget k m N) ∧ (monotoneBudget k m N : ℝ) ≤ ε * 2^k := by
  obtain ⟨z,hz⟩ := exists_nat_gt ((85*(C : ℝ)+130)/ε)
  refine ⟨C + 2^(2*(z+12)+4) + 4, ?_⟩
  intro k hk m N D hm hn pos f hf
  have hj := clog_small (z+12) (k := k) (by omega)
  have hk4 : 4 ≤ k := (Nat.le_add_left 4 _).trans hk
  have hC : C ≤ k := (Nat.le_add_right C _).trans ((Nat.le_add_right _ 4).trans hk)
  rw [Nat.add_mul] at hj
  refine ⟨monotoneLookup pos f hf (by unfold batchWidth; omega), ?_⟩
  have hc : (85*(C : ℝ)+130)*Nat.clog 2 k ≤ k*ε := calc
    _ ≤ (z*ε)*(Nat.clog 2 k : ℝ) := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hz).le (by positivity)
    _ = ((z * Nat.clog 2 k : ℕ) : ℝ)*ε := by rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hε.le
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k)
  have hb := (Nat.cast_le (α := ℝ)).mpr (monotone_rate hk4 hC (by omega) hm hn)
  push_cast at hb
  rw [← mul_assoc (k : ℝ) ε]
  exact hb.trans (mul_le_mul_of_nonneg_right hc (by positivity))

#check monotone_eventually
#print axioms monotoneLookup
#print axioms monotone_rate
#print axioms monotone_eventually
end Multi.Lookup
end
