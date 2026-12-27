module

public import RankMinors
public import RankSpecialize
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Polynomial Matrix

variable {I J F K : Type*} [Field F] [Field K] {M : I → J → F} {m : ℕ}

theorem Outer.map (h : Outer M m) (φ : F →+* K) : Outer (fun i j => φ (M i j)) m := by
  induction h with
  | zero => simp; exact Outer.zero
  | term f g => simp only [map_mul]; exact Outer.term _ _
  | add _ _ ih ig => simp only [Pi.add_apply,map_add]; exact ih.add ig
  | mono _ le ih => exact ih.mono le

theorem Outer.scale (h : Outer M m) (c : F) : Outer (fun i j => c * M i j) m := by
  induction h with
  | zero => simp; exact Outer.zero
  | term f g => simp only [← mul_assoc]; exact Outer.term _ _
  | add _ _ ih ig => simp only [Pi.add_apply,mul_add]; exact ih.add ig
  | mono _ le ih => exact ih.mono le

theorem Outer.minor (h : ¬ Outer M m) :
    ∃ (u : Fin (m+1) → I) (v : Fin (m+1) → J),
      (Matrix.of fun i j => M (u i) (v j)).det ≠ 0 := by
  have bad : ¬ Rectangle M Set.univ Set.univ m := by
    rintro ⟨N,hn,eq⟩
    rw [show M = N from funext fun i => funext fun j => (eq _ (Set.mem_univ i) _ (Set.mem_univ j)).symm] at h
    exact h hn
  obtain ⟨u,v,_,_,ne⟩ := Minors.exists_minor M Set.univ Set.univ m bad
  exact ⟨u,v,ne⟩

namespace Drop
abbrev Frac (F : Type*) [Field F] := FractionRing (Polynomial F)

def embed (F : Type*) [Field F] := algebraMap (Polynomial F) (Frac F)

theorem injective (F : Type*) [Field F] : Function.Injective (embed F) :=
  IsFractionRing.injective _ _

def generic (M : I → J → Polynomial F) (i : I) (j : J) := embed F (M i j)

theorem specialize {P : I → J → Polynomial F} (h : Outer (generic P) m) :
    Outer (fun i j => (P i j).coeff 0) m := by
  by_contra bad
  obtain ⟨u,v,ne⟩ := Outer.minor bad
  let A := Matrix.of fun i j => P (u i) (v j)
  have det : A.det ≠ 0 := by
    intro eq
    apply ne
    have e := congrArg (evalRingHom (0:F)) eq
    rw [RingHom.map_det,map_zero] at e
    simp only [coeff_zero_eq_eval_zero]
    exact e
  have unit : IsUnit ((embed F).mapMatrix A).det := by
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (injective F)).mpr det)
  have rect : Rectangle (generic P) Set.univ Set.univ m := ⟨_,h,fun _ _ _ _ => rfl⟩
  let B := (embed F).mapMatrix A
  have bound : B.rank ≤ m := rect.rank_le u v (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  have c := (rank_mul_le_left B B⁻¹).trans bound
  rw [mul_nonsing_inv B unit,rank_one,Fintype.card_fin] at c
  omega

/-- Subtract the constant coefficient before dividing by `X`. This gives a
characteristic-free coefficient estimate without differentiating with factorials. -/
theorem coefficient {P : I → J → Polynomial F} (h : Outer (generic P) m) (n : ℕ) :
    Outer (fun i j => (P i j).coeff n) (2^n * m) := by
  induction n generalizing P m with
  | zero => rw [pow_zero,one_mul]; exact specialize h
  | succ n ih =>
    let Q := fun i j => (P i j).divX
    have h0 := ((specialize h).map ((embed F).comp C)).scale (-1)
    have ne : embed F X ≠ 0 := (map_ne_zero_iff _ (injective F)).mpr X_ne_zero
    have next : Outer (generic Q) (m+m) := by
      convert (h.add h0).scale (embed F X)⁻¹ using 1
      funext i j
      simp only [generic,Pi.add_apply,RingHom.comp_apply,neg_one_mul,← sub_eq_add_neg,Q]
      apply mul_left_cancel₀ ne
      rw [mul_inv_cancel_left₀ ne,← map_mul,← map_sub]
      exact congrArg (embed F) (eq_sub_iff_add_eq.mpr (X_mul_divX_add (P i j)))
    simpa only [Q,coeff_divX,pow_succ,mul_assoc,two_mul] using ih next

end Drop
end PartitionRank
end
