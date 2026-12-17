module
public import ProfileBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! A weighted CRT estimate. Instead of enumerating sequences of samples,
condition on their accumulated congruence, and recurse on the remaining
number of steps. Duplicate moduli and ordered pair samples are permitted. -/
@[expose] public section
namespace DivisorProfiles.Error
noncomputable section
open Finset
variable {I : Type} {U : Finset I} {X B : ℕ} {d : I → ℕ} {w : I → ℕ → ℝ}

private theorem class_size (X M a : ℕ) (hm : 0 < M) (hx : M ≤ X) :
    (( (range X).filter (fun c => c % M = a)).card:ℝ) ≤ 2*X/M := by
  let T := (range X).filter (fun c => c % M = a)
  have card : T.card ≤ X/M + 1 := by
    rw [← card_range (X/M+1)]
    refine card_le_card_of_injOn (fun c => c/M) ?_ ?_
    · intro c hc
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hc).1).le))
    · intro c hc y hy eq
      exact (Nat.ext_div_modEq_iff _ _ _).mpr ⟨eq,(mem_filter.mp hc).2.trans (mem_filter.mp hy).2.symm⟩
  rw [le_div_iff₀ (by positivity)]
  have h := Nat.mul_le_mul_right M card
  rw [Nat.succ_mul] at h
  exact_mod_cast (show T.card*M ≤ 2*X by have := Nat.div_mul_le_self X M; omega)

private def live (U : Finset I) (d : I → ℕ) (M : ℕ) := U.filter fun i => M.Coprime (d i)

private theorem remaining (U : Finset I) (d : I → ℕ) (w : I → ℕ → ℝ)
    (cost : ∀ i ∈ U, ∀ r, 0 ≤ w i r) (M : ℕ) (i : I) (c : ℕ) :
    (∑ j ∈ live U d M, w j (c%d j)) ≤ (∑ j ∈ live U d (M*d i), w j (c%d j)) +
      ∑ j ∈ U with ¬ (d i).Coprime (d j), w j (c%d j) := by
  rw [live,live,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  simp only [Nat.coprime_mul_iff_left]
  split_ifs <;> first | linarith [cost j hj (c%d j)] | tauto

private theorem fiber (U : Finset I) (d : I → ℕ) (w : I → ℕ → ℝ) (B X : ℕ) (τ δ r : ℝ)
    (pos : 0 < τ) (err : 0 ≤ δ) (rate : 0 ≤ r)
    (cap : ∀ i ∈ U, 0 < d i ∧ d i ≤ B) (cost : ∀ i ∈ U, ∀ a, 0 ≤ w i a)
    (mean : (∑ i ∈ U, (∑ a ∈ range (d i), w i a) / d i) ≤ τ*r)
    (cross : ∀ i ∈ U, ∀ c : ℕ, (∑ j ∈ U with ¬(d i).Coprime (d j), w j (c%d j)) ≤ δ)
    (k M a : ℕ) (mp : 0 < M) (fit : M * B^k ≤ X) (C : Finset ℕ)
    (incl : ∀ c ∈ C, c < X ∧ c%M = a)
    (large : ∀ c ∈ C, τ + k*δ ≤ ∑ j ∈ live U d M, w j (c%d j)) :
    (C.card:ℝ) ≤ (2*X/M)*r^k := by
  induction k generalizing M a C with
  | zero =>
    rw [pow_zero,mul_one] at fit ⊢
    have sub : C ⊆ (range X).filter (fun c => c%M = a) := fun c hc =>
      mem_filter.mpr ⟨mem_range.mpr (incl c hc).1,(incl c hc).2⟩
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (class_size X M a mp fit)
  | succ k ih =>
    let F := (2*(X:ℝ)/M)*r^k
    have step (i : I) (hi : i ∈ live U d M) :
        (∑ c ∈ C, w i (c%d i)) ≤ F * ((∑ z ∈ range (d i), w i z) / d i) := by
      obtain ⟨hu,hco⟩ := mem_filter.mp hi
      obtain ⟨dp,db⟩ := cap i hu
      have fit' : M*d i*B^k ≤ X := by
        rw [pow_succ',← mul_assoc] at fit
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ db)).trans fit
      rw [← mul_div_assoc,← div_mul_eq_mul_div,mul_sum]
      rw [← sum_fiberwise_of_maps_to (fun c _ => mem_range.mpr (Nat.mod_lt c dp)) (fun c => w i (c%d i))]
      apply sum_le_sum; intro z hz
      let D := C.filter (fun c => c%d i = z)
      have h (c) (hc : c ∈ D) : c ∈ C := (mem_filter.mp hc).1
      let y := (Nat.chineseRemainder hco a z).val
      have cons (c) (hc : c ∈ D) : c < X ∧ c%(M*d i) = y%(M*d i) := by
        obtain ⟨le,eq⟩ := incl c (h c hc)
        refine ⟨le,(Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨?_,?_⟩⟩
        · have e : Nat.ModEq M y a := (Nat.chineseRemainder hco a z).property.1
          exact (show Nat.ModEq M c a by rw [Nat.ModEq,eq,← eq,Nat.mod_mod]).trans e.symm
        · have e : Nat.ModEq (d i) y z := (Nat.chineseRemainder hco a z).property.2
          have eq := (mem_filter.mp hc).2
          exact (show Nat.ModEq (d i) c z by rw [Nat.ModEq,eq,← eq,Nat.mod_mod]).trans e.symm
      have next (c) (hc : c ∈ D) : τ + k*δ ≤ ∑ j ∈ live U d (M*d i), w j (c%d j) := by
        have hx := (large c (h c hc)).trans (remaining U d w cost M i c)
        rw [Nat.cast_succ] at hx
        linarith only [hx,cross i hu c]
      have bound : (D.card:ℝ) ≤ F/d i := (ih _ _ (by positivity) fit' D cons next).trans_eq
        (by unfold F; push_cast; field_simp)
      rw [sum_congr (s₂ := D) (g := fun _ => w i z) rfl (fun c hc => congrArg (w i) (mem_filter.mp hc).2),
        sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right bound (cost i hu z)
    have total : (C.card:ℝ)*τ ≤ ∑ i ∈ live U d M, ∑ c ∈ C, w i (c%d i) := by
      rw [sum_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun c hc => (le_add_of_nonneg_right (by positivity)).trans (large c hc)
    have up := total.trans (sum_le_sum step)
    rw [← mul_sum] at up
    have mu := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => M.Coprime (d i)) U)
      (fun i hi _ => div_nonneg (sum_nonneg (fun z _ => cost i hi z)) (Nat.cast_nonneg (d i)))).trans mean
    apply le_of_mul_le_mul_right _ pos
    exact (up.trans (mul_le_mul_of_nonneg_left mu (by unfold F; positivity))).trans_eq
      (by unfold F; rw [pow_succ]; ring)

theorem sample {k : ℕ} {τ δ r : ℝ}
    (pos : 0 < τ) (err : 0 ≤ δ) (rate : 0 ≤ r)
    (cap : ∀ i ∈ U, 0 < d i ∧ d i ≤ B) (cost : ∀ i ∈ U, ∀ a, 0 ≤ w i a)
    (mean : (∑ i ∈ U, (∑ a ∈ range (d i), w i a) / d i) ≤ τ*r)
    (cross : ∀ i ∈ U, ∀ c : ℕ, (∑ j ∈ U with ¬(d i).Coprime (d j), w j (c%d j)) ≤ δ)
    (fit : B^k ≤ X) (C : Finset ℕ) (incl : ∀ c ∈ C, c < X)
    (large : ∀ c ∈ C, τ + k*δ ≤ ∑ j ∈ U, w j (c%d j)) :
    (C.card:ℝ) ≤ 2*X*r^k := by
  simpa using fiber U d w B X τ δ r pos err rate cap cost mean cross k 1 0 (by decide)
    (by simpa using fit) C (fun c hc => ⟨incl c hc,Nat.mod_one c⟩) (by simpa [live] using large)

#print axioms sample
end
end DivisorProfiles.Error
