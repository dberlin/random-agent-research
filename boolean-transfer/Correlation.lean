module
public import Simultaneous

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset Module
open scoped Classical
variable {m D : ℕ} {R J A B : Finset (Fin m)} {E : Type} [Field E] [CharP E 2] [Algebra Bit E]
variable (e : Encoding m D E)

/-- Count a full radical by translates of the row space. Every nonempty
fiber of a homogeneous test is a translate of its kernel. -/
theorem kernel_bound (s : Seed D) (y : Cube m) (hR : R ⊆ A) :
    Fintype.card (kernel e s y A J) * 2^R.card ≤ 2^A.card * Fintype.card (kernel e s y R J) := by
  let K := kernel e s y A J
  let H := kernel e s y R J
  let f := fun (x : K) (v : Side R) => ext0 A x.val + ext0 R v
  have hsub : ∀ x v, ∃ u : Side A, ext0 A u = f x v := by
    intro x v; obtain ⟨z,hz⟩ := ext0_lift hR v
    exact ⟨x.val+z, by rw [map_add, hz]⟩
  choose g hg using hsub
  have small (u : Side A) : (univ.filter fun p : K × Side R => g p.1 p.2 = u).card ≤ Fintype.card H := by
    let T := univ.filter fun p : K × Side R => g p.1 p.2 = u
    by_cases ht : T.Nonempty
    · obtain ⟨⟨x,v⟩,hx⟩ := ht
      have he (p : T) : f p.val.1 p.val.2 = f x v := by
        rw [← hg, ← hg, (mem_filter.mp p.property).2, (mem_filter.mp hx).2]
      have hh (p : T) : p.val.2 - v ∈ H := by
        intro z
        have eq : ext0 R (p.val.2-v) = ext0 A x.val - ext0 A p.val.1.val := by
          rw [map_sub]; have ht' := he p; unfold f at ht'; exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using ht')
        have hn (a : Cube m) : -a = a := by funext i; exact CharTwo.neg_eq _
        rw [eq, sub_eq_add_neg, hn, tri_add, x.property z, p.val.1.property z, add_zero]
      let i : T → H := fun p => ⟨p.val.2-v,hh p⟩
      have hi : Function.Injective i := by
        intro p q heq
        have hv : p.val.2 = q.val.2 := sub_left_inj.mp (congrArg Subtype.val heq)
        have heq' := (he p).trans (he q).symm
        unfold f at heq'; rw [hv] at heq'
        exact Subtype.ext (Prod.ext (Subtype.ext (ext0_inj A (add_right_cancel heq'))) hv)
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective i hi
    · change T.card ≤ _; rw [not_nonempty_iff_eq_empty.mp ht]; simp
  have he := sum_fiberwise (univ : Finset (K × Side R)) (fun p => g p.1 p.2) (fun _ => (1 : ℕ))
  have hsum := sum_le_sum (s := univ) (fun u _ => small u)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_prod, card_side] at he hsum
  rw [he] at hsum; exact hsum

/-- Squaring a column correlation and summing first over shifts kills all
shifts outside the radical by translation in a test direction. -/
theorem column_square (s : Seed D) (b y : Cube m) (hJ : J ⊆ A) :
    (∑ x : Side A, sign (evalData e s (b + ext0 A x + y) - evalData e s (b + ext0 A x)))^2 ≤
      (Fintype.card (kernel e s y A J) : ℚ) * 2^A.card := by
  let q := fun x : Side A => evalData e s (b + ext0 A x + y) - evalData e s (b + ext0 A x)
  have step (v : Side A) : (∑ x, sign (q (x+v) - q x)) ≤
      if v ∈ kernel e s y A J then (2 : ℚ)^A.card else 0 := by
    split
    · simpa using (sum_le_sum (s := univ) (f := fun x => sign (q (x+v) - q x))
        (g := fun _ => (1:ℚ)) fun x _ => by unfold sign; split <;> norm_num)
    · rename_i hv
      change ¬ ∀ z, tri e s (ext0 A v) (ext0 J z) y = 0 at hv
      push Not at hv; obtain ⟨z,hz⟩ := hv
      obtain ⟨w,hw⟩ := ext0_lift hJ z
      apply le_of_eq; apply cancel_sum (fun x => q (x+v) - q x) w
      intro x
      have ht := tri_diff e s (b+ext0 A x) (ext0 A v) (ext0 J z) y
      rw [(bitCases _).resolve_left hz] at ht
      unfold q
      rw [add_right_comm x w v, map_add, map_add, map_add, hw]
      simp only [← add_assoc] at ht ⊢
      rw [← ht]; abel
  have he : (∑ x, sign (q x))^2 = ∑ v, ∑ x, sign (q (x+v) - q x) := by
    rw [sq, sum_mul, sum_comm]
    apply sum_congr rfl; intro x _
    rw [mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro v; rw [sub_eq_add_neg, CharTwo.neg_eq, sign_add, mul_comm]; rfl
  rw [show (∑ x, sign (q x))^2 = _ from he]
  refine (sum_le_sum fun v _ => step v).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]

def loss (a : ℕ) := a / 128

theorem column_bound {s : Seed D} (good : Good e s) (b : Cube m) {y : Cube m}
    (hy : y ≠ 0) (hz : ∀ i ∈ A, y i = 0) (ha : 256 ≤ A.card) (hs : 256*m ≤ A.card*A.card) :
    (∑ x : Side A, sign (evalData e s (b + ext0 A x + y) - evalData e s (b + ext0 A x))) ≤
      (2:ℚ)^(A.card - loss A.card - 2) := by
  obtain ⟨R,hR,hr,hk⟩ := good A y (by omega) hy hz
  let J := A \ R
  have hp : probes m A.card ≤ A.card/32 + 1 := by
    have ht : 32 * (8*m/A.card) ≤ A.card := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < A.card by omega)
      rw [mul_assoc]; exact (Nat.mul_le_mul_left 32 (Nat.div_mul_le_self _ _)).trans (by omega)
    unfold probes; omega
  have hc : Fintype.card (kernel e s y A J) ≤ 2^(A.card - 2*loss A.card - 4) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^R.card by positivity)
    refine (kernel_bound e s y hR).trans ((Nat.mul_le_mul_left _ hk.le).trans ?_)
    rw [← pow_add, ← pow_add]; apply Nat.pow_le_pow_right (by decide); unfold loss; omega
  have hb := column_square e s b y (show J ⊆ A from sdiff_subset)
  apply le_of_sq_le_sq _ (by positivity)
  refine hb.trans ?_
  have hpow : ((2:ℚ)^(A.card - loss A.card - 2)) ^ 2 = 2^(A.card - 2*loss A.card - 4) * 2^A.card := by
    rw [← pow_mul, ← pow_add]; congr 1; unfold loss; omega
  rw [hpow]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

#print axioms column_bound
end BooleanTransfer
