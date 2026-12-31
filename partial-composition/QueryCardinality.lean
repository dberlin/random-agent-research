module

public import QueryPrice
public import QueryConjunctions

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset Samples
open scoped Classical
variable {k r M : ℕ} {H : Fin k → Fin r → Bool}

/-- The same parity matrix partitions all width-k assignments into
    equal fibers; the Boolean signs are binary, not a growing field. -/
theorem syndrome_size (dist : Distance H) (pos : 0 < k/4) (fit : r ≤ k) (a : Cube (Fin r)) :
    #{x | a = syndrome H x} = 2^(k-r) := by
  have h := fiber_mass dist (by simpa only [Fintype.card_fin] using pos) (Function.Embedding.refl (Fin k)) a
  have eq (x : Cube (Fin k)) : x ∘ Function.Embedding.refl (Fin k) = x := rfl
  simp only [fiber,fair,eq,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h
  simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  rw [mul_comm,← div_eq_mul_inv,div_eq_iff (by positivity),one_mul] at h
  let U := (univ : Finset (Cube (Fin k)))
  have allU (x : Cube (Fin k)) : x ∈ U := mem_univ x
  let _ : DecidableEq (Fin k) := fun i j => Classical.propDecidable (i = j)
  have enum : (univ : Finset (Cube (Fin k))) = U := by
    ext x
    exact iff_of_true (mem_univ x) (allU x)
  rw [enum] at h
  have count : #{x ∈ U | a = syndrome H x} * 2^r = 2^k := by exact_mod_cast h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^r by positivity)
  exact count.trans (by rw [← pow_add,Nat.sub_add_cancel fit])

/-- Count all occurrences, including repeated clauses in different
    events. No deduplication takes place between the two colors. -/
theorem expansion_size (dist : Distance H) (pos : 0 < k/4) (fit : r ≤ k)
    (q : Bool × Fin M → Cube (Fin r)) :
    Fintype.card (term (syndrome H) q) = 2*M*2^(k-r) := by
  rw [Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  simp only [sum_boole,syndrome_size dist pos fit,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.cast_id]

end PartialComposition.Quantum.Comparison
