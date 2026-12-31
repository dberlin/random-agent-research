module

public import ToeplitzUniform
public import SeedSelection

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Finset
open scoped Classical
variable {m : ℕ} {J : Type}

def order (m : ℕ) : Word m ≃ Fin (2^m) := finFunctionFinEquiv

def choose (a : J → Word m) (j : Fin m) (r : Random m) : Cube J :=
  fun i => decide ((order m (hash (a i) r)).val < 2^(m-(j.val+1)))

def charge (_ : Random m) : ℝ := (Fintype.card (Random m):ℝ)⁻¹

lemma nonnegative (r : Random m) : 0 ≤ charge r := by unfold charge; positivity

lemma mass (m : ℕ) : ∑ r : Random m, charge r = 1 := by
  simp only [charge,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

private def ok (j : Fin m) (x : Word m) : ℝ := if (order m x).val < 2^(m-(j.val+1)) then 1 else 0

private lemma prefix_key {K : Type} (e : K ≃ Fin (2^m)) (x : K) (j : Fin m) :
    x ∈ Seed.prefixSet e j ↔ (e x).val < 2^(m-(j.val+1)) := by
  unfold Seed.prefixSet
  rw [mem_filter]
  exact and_iff_right (mem_image.mpr ⟨e x,mem_univ _,e.symm_apply_apply x⟩)

private lemma frequency (j : Fin m) :
    (∑ x, ok j x)/(Fintype.card (Word m):ℝ) = rate j.val := by
  have eq (x) : ok j x = if x ∈ Seed.prefixSet (order m) j then (1:ℝ) else 0 := by
    have key := prefix_key (order m) x j
    unfold ok
    by_cases h : x ∈ Seed.prefixSet (order m) j
    · rw [ite_eq_left h,ite_eq_left (key.mp h)]
    rw [ite_eq_right h,ite_eq_right (mt key.mpr h)]
  simp_rw [eq]
  simpa using Seed.frequency (order m) j

theorem first (a : J → Word m) (j : Fin m) (i : J) :
    ∑ r, charge r * mark i (choose a j r) = rate j.val := by
  have e (r : Random m) : mark i (choose a j r) = ok j (hash (a i) r) := by simp [mark,choose,ok]
  simp_rw [charge,e,← Finset.mul_sum]
  rw [← div_eq_inv_mul,uniform _ (hash_add _) (fill _) (ok j),frequency]

theorem second (a : J ↪ Word m) (j : Fin m) {i l : J} (ne : i ≠ l) :
    ∑ r, charge r * (mark i (choose a j r)*mark l (choose a j r)) = rate j.val^2 := by
  let f (r : Random m) := (hash (a i) r,hash (a l) r)
  have add (r s) : f (r+s) = f r+f s := Prod.ext (hash_add _ _ _) (hash_add _ _ _)
  let q := fun p : Word m × Word m => ok j p.1 * ok j p.2
  have e (r : Random m) : mark i (choose a j r)*mark l (choose a j r) = q (f r) := by
    simp [mark,choose,q,f,ok]
  simp_rw [charge,e,← Finset.mul_sum]
  rw [← div_eq_inv_mul,uniform f add (fill_pair (a.injective.ne ne)) q,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type,← frequency j,div_pow,sq,sq]
  simp only [q,← Finset.mul_sum,← Finset.sum_mul]

end PartialComposition.Isolation.Toeplitz
