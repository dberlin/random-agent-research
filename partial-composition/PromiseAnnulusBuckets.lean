module

public import PromiseAnnulusStability

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

variable {G : Type} [Fintype G] {K R : ℕ}

/-- Low indices coalesce in a single bucket. Larger indices remain
separate so the joint cutoff can charge only their true weights. -/
def bucket (M : ℕ) (j : Fin R) : Option (Fin R) := if M ≤ j.val then some j else none

def piece (M : ℕ) (z : ℂ) (x : Option (Fin R)) :=
  ∑ j : Fin R, if bucket M j = x then term z j.val else 0

lemma head_piece (z : ℂ) {M : ℕ} (size : M ≤ R) :
    piece M z (none : Option (Fin R)) = ∑ j ∈ Finset.range M, term z j := by
  have h (j : Fin R) : (if bucket M j = none then term z j.val else 0) =
      if j.val < M then term z j.val else 0 := by
    by_cases e : M ≤ j.val
    · simp [bucket,e,not_lt.mpr e]
    simp [bucket,e,lt_of_not_ge e]
  unfold piece
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < M then term z j else 0),← sum_filter]
  have eq : (Finset.range R).filter (fun j => j < M) = Finset.range M := by
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun e => lt_of_lt_of_le e size
  rw [eq]

lemma tail_piece (z : ℂ) (M : ℕ) (j : Fin R) :
    piece M z (some j) = if M ≤ j.val then term z j.val else 0 := by
  unfold piece
  rw [sum_eq_single_of_mem j (mem_univ j)]
  · by_cases h : M ≤ j.val <;> simp [bucket,h]
  intro i _ h
  by_cases e : M ≤ i.val <;> simp [bucket,e,h]

def point (z : ℂ) (x : Option (Fin R)) := if x=none then Complex.exp z else 0

lemma deviation {z : ℂ} {M : ℕ} (size : M ≤ R) (cut : 8*‖z‖ + K ≤ (M:ℝ)) :
    ∑ j : Option (Fin R), ‖piece M z j-point z j‖ ≤ 3*tol K := by
  have head : ‖piece M z (none : Option (Fin R))-point (R:=R) z none‖ ≤ 2*tol K := by
    rw [head_piece _ size,point,ite_eq_left rfl,norm_sub_rev]
    exact remainder _ cut
  have tail : ∑ j : Fin R, ‖piece M z (some j)-point z (some j)‖ ≤ tol K := by
    simp only [tail_piece,point,Option.some_ne_none,↓reduceIte,sub_zero,apply_ite norm,norm_zero]
    rw [← sum_filter]
    exact discarded z cut R
  rw [Fintype.sum_option]
  linarith only [head,tail]

lemma regroup {T : Type} [Fintype T] (j : G → Fin R → T) (f : G → Fin R → ℂ)
    (keep : (G → T) → Prop) :
    (∑ x : G → Fin R, if keep (fun i => j i (x i)) then ∏ i, f i (x i) else 0) =
      ∑ a : G → T, if keep a then ∏ i, (∑ k, if j i k = a i then f i k else 0) else 0 := by
  let b := fun (a : G → T) (i : G) (k : Fin R) => if j i k = a i then f i k else 0
  have delta (a : G → T) (x : G → Fin R) :
      ∏ i, b a i (x i) = if (fun i => j i (x i)) = a then ∏ i, f i (x i) else 0 := by
    split
    · rename_i h
      subst a
      simp [b]
    rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have e (a : G → T) : (if keep a then ∏ i, ∑ k, b a i k else 0) =
      ∑ x : G → Fin R, if (fun i => j i (x i)) = a then
        (if keep a then ∏ i, f i (x i) else 0) else 0 := by
    by_cases h : keep a
    · rw [ite_eq_left h,Fintype.prod_sum (b a)]
      simp only [delta,ite_eq_left h]
    simp [h]
  change _ = ∑ a : G → T, if keep a then ∏ i, ∑ k, b a i k else 0
  simp_rw [e]
  rw [sum_comm]
  simp

end PartialComposition.PromiseGuard.Annulus
