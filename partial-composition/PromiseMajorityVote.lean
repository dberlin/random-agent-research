module

public import PromiseMajorityEdges
public import PromiseGuardMeans

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open Unbounded PromiseGuard
variable {m n : ℕ}

def vote (n : ℕ) : Promise (Cube (Fin n)) :=
  fun x => some (decide (0 < ∑ i, bit i x))

lemma vote_center {x : Cube (Fin n)} {b : Bool} (h : x ∈ SliceEdge.layer n b) :
    vote n x = some b := by
  have e := (mem_filter.mp h).2
  rw [vote]
  unfold bit
  rw [e]
  cases b <;> norm_num [sgn]

lemma vote_both (p : 0 < n) : Nonconstant (vote n) := by
  intro b
  refine ⟨fun _ => b,?_⟩
  have np : (0:ℝ) < n := by positivity
  cases b <;> simp [vote,bit,sgn,np]

lemma vote_upper (n : ℕ) : bdeg (vote n) ≤ n := by
  let f (x : Cube (Fin n)) := sgn (decide (0 < ∑ i, bit i x))
  have d := exactDegree (ordinary _) f
  rw [Fintype.card_fin] at d
  refine minimum (p:=f) ⟨d,fun _ => (abs_sgn _).le,?_⟩
  intro x b e
  rw [← Option.some.inj e]
  unfold f
  rw [← sq,sgn_sq]
  norm_num

lemma vote_mean (hm : 1 ≤ m) (x : Cube (Fin (2*m-1))) (b : Bool)
    (out : vote (2*m-1) x = some b) :
    1/((2*m-1:ℕ):ℝ) ≤ sgn b * average x := by
  have e (i) : bit i x = 2*(if x i = true then (1:ℝ) else 0)-1 := by
    unfold bit; cases x i <;> norm_num [sgn]
  have count : ∃ s : ℕ, (∑ i, if x i = true then (1:ℝ) else 0) = (s:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact ⟨_,rfl⟩
  obtain ⟨s,hs⟩ := count
  have sum : ∑ i, bit i x = 2*(s:ℝ) - (2*(m:ℝ)-1) := by
    simp_rw [e]
    rw [sum_sub_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Nat.cast_sub (show 1 ≤ 2*m by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have a : (0:ℝ) < ((2*m-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [average,Fintype.card_fin,← mul_div_assoc,div_le_div_iff_of_pos_right a,← Option.some.inj out,sum]
  rcases lt_or_ge s m with l|l
  · have h : (s:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast l
    rw [decide_eq_false (by linarith),show sgn false = -1 from rfl]
    linarith
  have h : (m:ℝ) ≤ s := by exact_mod_cast l
  rw [decide_eq_true (by linarith),show sgn true = 1 from rfl]
  linarith

private abbrev unitEnum : Fintype (Cube Unit) := inferInstance

private abbrev bitEnum (I : Type) [Fintype I] : Fintype (Cube I) := inferInstance

private lemma copy_wave (e : Fintype (Cube Unit)) :
    ∃ w : @Spectral.Pair (Cube Unit) Unit e (ordinary Unit).coord copy 1,
      @Spectral.Pair.rate (Cube Unit) Unit e (ordinary Unit).coord copy 1 w = 1/2 := by
  have he : e = unitEnum := Subsingleton.elim _ _
  rw [he]
  exact ⟨identityWave,rfl⟩

private lemma copy_form {I : Type} [Fintype I] [enum : Fintype (Cube I)]
    (f : Promise (Cube I)) (u v : Cube I → ℝ)
    (un : ∑ s, u s ^ 2 = 1) (vn : ∑ s, v s ^ 2 = 1) :
    ∃ F : Cube I → ℝ, (∀ x b, f x = some b → 1/3 ≤ sgn b * F x) ∧
      (∑ s, ∑ t, u s * v t * Spectral.adjacency (fun _ => 1/2) s t * (F t - F s)) ≤
        4*(bdeg f:ℝ) := by
  have eq : enum = bitEnum I := Subsingleton.elim _ _
  subst enum
  obtain ⟨w,rate⟩ := copy_wave (bitEnum Unit)
  let J := fun _ : I => Unit
  let g := fun _ : I => copy
  let P : Spectral.Waves (J:=J) g (fun _ => 1) := fun _ => w
  obtain ⟨p,h⟩ := optimal (blocks J) (composition f g)
  refine ⟨Spectral.average P p,Spectral.average_margin P p h,?_⟩
  have b := Spectral.form_bound P h u v un vn
  change Spectral.form P p (fun _ => @Spectral.Pair.rate (Cube Unit) Unit (bitEnum Unit)
    (ordinary Unit).coord copy 1 w) u v ≤ 4 * (degree (blocks J) (composition f g) : ℝ) at b
  rw [rate] at b
  exact b.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (copy_degree f)) (by norm_num))

/-- The tight middle layers yield a stronger price than N/100, using
only the bounded spectral-slope theorem for identity blocks. -/
theorem vote_lower (hm : 1 ≤ m) : m ≤ 12*bdeg (vote (2*m-1)) := by
  let n := 2*m-1
  obtain ⟨F,margin,bound⟩ := copy_form (vote n) (test n false) (test n true)
    (test_norm hm false) (test_norm hm true)
  have lo (x) (hx : x ∈ SliceEdge.layer n false) : F x ≤ -(1/3) := by
    have a := margin x false (vote_center hx)
    rw [show sgn false = -1 from rfl,neg_one_mul] at a
    linarith only [a]
  have hi (x) (hx : x ∈ SliceEdge.layer n true) : 1/3 ≤ F x := by
    have a := margin x true (vote_center hx)
    rwa [show sgn true = 1 from rfl,one_mul] at a
  have lower := (middle_form hm F lo hi).trans bound
  exact_mod_cast (show (m:ℝ) ≤ 12*bdeg (vote n) by linarith only [lower])

end PartialComposition.MajoritySeed
