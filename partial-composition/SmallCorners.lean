module

public import SmallProfile

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Interpolate Round
open scoped Classical

lemma corner {I : Type} [Fintype I] (p : Cube I → ℝ) (z : Cube I) :
    value p (fun i => sgn (z i)) = p z := by
  unfold value
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp [prob,← sq,sgn_sq]
  intro y _ hy
  obtain ⟨i,h⟩ := Function.ne_iff.mp hy
  have e : prob (fun i => sgn (z i)) y = 0 := by
    apply prod_eq_zero (mem_univ i)
    cases a : y i <;> cases b : z i <;> simp [a,b] at h <;> norm_num [sgn,b]
  rw [e,zero_mul]

/-- Before the final cubic the approximation is uniformly bounded by
    33/32 on all inputs. At any unambiguous corner its error is bounded
    by 2^(-m)/32 regardless of the number of input blocks. -/
theorem corners : ∃ C : ℕ, 0 < C ∧ ∀ {I J Ω : Type} [Fintype I] (x : J → Ω → ℝ)
    {d l : ℕ} {p : Cube I → ℝ}, Deg (ordinary I).coord d p → (∀ z, |p z| ≤ 1) →
    ∀ (r : I → Ω → ℝ), (∀ i, Deg x l (r i)) → (∀ i z, |r i z| ≤ 1) → ∀ m : ℕ,
    ∃ q, Deg x ((9*d+m)*(C*l)) q ∧ (∀ u, |q u| ≤ 33/32) ∧
      ∀ u z, (∀ i, 1/3 ≤ sgn (z i)*r i u) → |q u - p z| * 2^m ≤ 1/32 := by
  obtain ⟨C,hC,Hprofile⟩ := profile
  refine ⟨C*3,by positivity,?_⟩
  intro I J Ω inst x d l p hp b r D bound m
  obtain ⟨F,hF,val⟩ := polynomial hp x
  have unit (u : Ω) (y : I → ℝ) (h : ∀ i, |y i| ≤ 1) : ‖F u (fun i => y i)‖ ≤ 1 := by
    rw [val,Complex.norm_real,Real.norm_eq_abs]
    exact Interpolate.bounded h b
  let t := fun i z => cubic (r i z)
  let g := fun u => if ∀ i, 4/9 ≤ |t i u| then (2:ℝ) else 1
  have dg (i) : Deg x (3*l) (t i) := iter_deg (D i) 1
  have ht (i u) : |t i u| ≤ 1 := preserves (bound i u) 1
  have hg (u) : g u = 1 ∨ g u = 2 ∧ ∀ i, 4/9 ≤ |t i u| := by
    unfold g; split
    · exact .inr ⟨rfl,by assumption⟩
    · exact .inl rfl
  obtain ⟨q,dq,hq⟩ := Hprofile hF unit t dg ht g hg m
  let y := fun u i => H (t i u)
  have close (u) : |q u - value p (y u)| * g u ^ m ≤ 1/32 := by
    have a := hq u
    rw [val,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at a
    exact a
  refine ⟨q,by rw [mul_assoc C]; exact dq,?_,?_⟩
  · intro u
    have pos : 1 ≤ g u := by rcases hg u with e | ⟨e,_⟩ <;> linarith
    have e := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ pos)).trans (close u)
    have a : |value p (y u)| ≤ 1 := Interpolate.bounded (fun _ => range_H _) b
    have sum := abs_add_le (q u - value p (y u)) (value p (y u))
    rw [sub_add_cancel] at sum
    linarith only [sum,e,a]
  · intro u z h
    have outside (i) := widen (bound i u) (h i)
    have ey : y u = fun i => sgn (z i) := funext fun i => (outside i).2
    have gain : g u = 2 := ite_eq_left (fun i => (outside i).1)
    have e := close u
    rwa [ey,corner,gain] at e

end PartialComposition.SmallError
