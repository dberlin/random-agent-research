module

public import ToeplitzRows

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Finset
variable {m : ℕ}

lemma hash_add (x : Word m) (r s : Random m) : hash x (r+s) = hash x r + hash x s := by
  funext i
  change row x (r.1+s.1) i + (r.2 i+s.2 i) = (row x r.1 i+r.2 i) + (row x s.1 i+s.2 i)
  rw [row_add]; abel

lemma fill (x : Word m) : Function.Surjective (hash x) := by
  intro y
  exact ⟨(0,y),by funext i; simp [hash,row]⟩

theorem fill_pair {x y : Word m} (h : x ≠ y) :
    Function.Surjective (fun r => (hash x r,hash y r)) := by
  rintro ⟨a,b⟩
  obtain ⟨u,hu⟩ := realizes (sub_ne_zero.mpr h) (a-b)
  rw [row_sub] at hu
  refine ⟨(u,a-row x u),Prod.ext ?_ ?_⟩
  · change row x u + (a-row x u) = a
    abel
  change row y u + (a-row x u) = b
  rw [sub_eq_iff_eq_add.mp hu.symm]
  abel

/-- Double-count translates, so no choice of an inverse or of a basis
    enters the generator. -/
lemma uniform {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A → B) (add : ∀ r s, f (r+s) = f r + f s) (onto : Function.Surjective f)
    (q : B → ℝ) : (∑ a, q (f a)) / (Fintype.card A:ℝ) = (∑ b, q b) / (Fintype.card B:ℝ) := by
  have lhs (b : B) : (∑ a, q (f a+b)) = ∑ a, q (f a) := by
    obtain ⟨s,rfl⟩ := onto b
    simp_rw [← add]
    exact Equiv.sum_comp (Equiv.addRight s) (fun a => q (f a))
  have rhs (a : A) : (∑ b, q (f a+b)) = ∑ b, q b := Equiv.sum_comp (Equiv.addLeft (f a)) q
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm (∑ b, q b)]
  have h : (∑ b, ∑ a, q (f a+b)) = ∑ a, ∑ b, q (f a+b) := sum_comm
  simpa only [lhs,rhs,sum_const,card_univ,nsmul_eq_mul] using h

end PartialComposition.Isolation.Toeplitz
