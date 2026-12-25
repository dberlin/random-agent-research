module
public import AddressDegree

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

variable {N d : ℕ}

/-- A deterministic adaptive tree sees addresses, not the index or its seed.
    The depth parameter is an upper bound; a branch may stop early. -/
inductive Probes (large : 16 ≤ depth N) : ℕ → (Index N → Bool) → Prop
  | stop (b : Bool) (d : ℕ) : Probes large d (fun _ => b)
  | inspect {d : ℕ} (j : Position N) (next : ℕ → Index N → Bool)
      (tail : ∀ a, Probes large d (next a)) :
      Probes large (d+1) (fun i => next (address large i j) i)

def indicator (large : 16 ≤ depth N) (r : Position N × ℕ) (i : Index N) : ℝ :=
  if address large i r.1 = r.2 then 1 else 0

theorem Probes.degree {large : 16 ≤ depth N} {f : Index N → Bool} (h : Probes large d f) :
    Deg (indicator large) d (fun i => sgn (f i)) := by
  induction h with
  | stop b d => exact Deg.constant _
  | @inspect d j next _ ih =>
    let S := univ.image (fun i => address large i j)
    have eq : (fun i => sgn (next (address large i j) i)) =
        fun i => ∑ a ∈ S, sgn (next a i) * indicator large (j,a) i := by
      funext i
      have mem : address large i j ∈ S := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      simp only [indicator, mul_ite, mul_one, mul_zero, sum_ite_eq, mem, ite_true]
    rw [eq]
    exact Deg.sum S _ (fun a _ => (ih a).mul (Deg.var (j,a)))

theorem balance_of_orthogonal (large : 16 ≤ depth N) (f : Index N → Bool)
    (ortho : ∑ i, sgn (emitTerm N large i).1 * sgn (f i) = 0) :
    2 * #{i | (emitTerm N large i).1 = f i} = termCount N (plan N) := by
  have pair (a b : Bool) : sgn a * sgn b = (if a = b then 2 else 0) - 1 := by
    cases a <;> cases b <;> norm_num [sgn]
  simp_rw [pair] at ortho
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    sub_eq_zero, card_univ, Fintype.card_fin, mul_one, mul_comm] at ortho
  exact_mod_cast ortho

/-- Exactly half of all records are classified correctly, not just at most half. -/
theorem adaptive_balance {large : 16 ≤ depth N} {f : Index N → Bool}
    (h : Probes large d f) (small : d < threshold N) :
    2 * #{i | (emitTerm N large i).1 = f i} = termCount N (plan N) :=
  balance_of_orthogonal large f (address_orthogonal large (Prod.fst : Position N × ℕ → Position N)
    (fun r a => if a = r.2 then 1 else 0) h.degree small)

/-- With `w = k^h`, the bound is at least `w^(1-1/r)` as soon as `k ≥ 4^r`. -/
theorem threshold_power (large : 16 ≤ depth N) {r : ℕ} (pos : 0 < r) (big : 4^r ≤ groups N) :
    (groups N ^ (plan N).length)^(r-1) ≤ threshold N ^ r := by
  let h := (plan N).length
  have power : (4^h)^r ≤ groups N ^ h := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left big _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4^h)^r by positivity)
  rw [← mul_pow, show threshold N * 4^h = groups N ^ h from threshold_width large]
  exact (Nat.mul_le_mul_left _ power).trans_eq (Nat.pow_pred_mul pos)

#check Probes.degree
#print axioms Probes.degree
#check adaptive_balance
#print axioms adaptive_balance
#check threshold_power
#print axioms threshold_power
end
end PartialComposition.Secret.Linear
