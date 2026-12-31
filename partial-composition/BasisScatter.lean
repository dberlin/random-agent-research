module

public import BasisScan

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Build
open ParityPrice ParityPrice.Tariff LocalRead
open scoped Classical
variable {N : ℕ}

def image (N : ℕ) (A : Matrix N) (x : Label N) : Label N :=
  (word (labels N)).symm fun i => dot (labels N) A[i.val] x.val

lemma image_eq (v : Valid N) (x : Label N) : image N (generate N) x = (rows v).permutation x := by
  change _ = (rows v).mix x.val
  apply (word _).injective
  funext i
  rw [image,Equiv.apply_symm_apply,word_bit,Rows.coordinate]
  change dot _ _ _ = decide ((decode (generate N)[i.val]).val x.val = -1)
  rw [← dot_tag]
  cases dot (labels N) (generate N)[i.val] x.val <;> norm_num [tag]

abbrev Directory (N : ℕ) := Vector (Label N) (2^labels N)

/-- A single write for each scanned syndrome, addressed by the transformed
    syndrome. This does not search for a preimage separately at each key. -/
def scatter (N : ℕ) (A : Matrix N) : List (Label N) → Directory N → Directory N
  | [],D => D
  | x::l,D => scatter N A l (D.set (image N A x).val x)

lemma scatter_spec (v : Valid N) (x : Label N) (l : List (Label N)) (D : Directory N)
    (h : x ∈ l ∨ D[((rows v).permutation x).val] = x) :
    (scatter N (generate N) l D)[((rows v).permutation x).val] = x := by
  induction l generalizing D with
  | nil => simpa only [scatter,List.not_mem_nil,false_or] using h
  | cons a l ih =>
    rw [scatter]
    apply ih
    by_cases e : x = a
    · subst a
      exact Or.inr (by simp [image_eq v])
    rcases h with mem|old
    · exact Or.inl ((List.mem_cons.mp mem).resolve_left e)
    have ne : ((rows v).permutation a).val ≠ ((rows v).permutation x).val :=
      fun eq => e ((rows v).permutation.injective (Fin.ext eq.symm))
    right
    simpa [image_eq v,ne] using old

def inverse (N : ℕ) (A : Matrix N) : Directory N :=
  scatter N A (List.finRange (2^labels N)) (Vector.replicate _ (Fin.ofNat _ 0))

theorem inverse_eq (v : Valid N) (s : Label N) :
    (inverse N (generate N))[s.val] = (rows v).permutation.symm s := by
  obtain ⟨x,rfl⟩ := (rows v).permutation.surjective s
  rw [Equiv.symm_apply_apply]
  exact scatter_spec v _ _ _ (.inl (List.mem_finRange x))

/-- The actual inverse table preserves every ordered rank, not only the
    set of realizable address patterns. -/
theorem ordered (v : Valid N) (s : Label N) (r : Fin (2^(groups N-labels N))) (j : Group N) :
    halfBit v j (inverse N (generate N))[s.val].val r.val = ((rows v).pattern s r).val j := by
  rw [inverse_eq v,Rows.lookup,Rows.restore,Fin.ofNat_val_eq_self s]

end PartialComposition.Secret.Linear.RowBasis.Build
