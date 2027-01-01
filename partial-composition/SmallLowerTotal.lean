module
public import SmallLowerWindow
public import SmallLowerSeparation

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Spectral Round
open scoped Classical

open Unbounded

variable {I : Type} [Fintype I] {ε : ℝ}

/-- For a total outer function the bounded error parameter itself controls the
necessary precision as long as its negative binary logarithm is at most the
exact degree. Equality at the endpoint is included. -/
theorem total_precision (F : Cube I → Bool) (hε : 0 < ε) (he : ε ≤ 1/3)
    (floor : 1/(2:ℝ)^udeg (ordinary I) (fun x => some (F x)) 0 ≤ ε) :
    digits ε ≤ 2 * cost (ordinary I) (fun x => some (F x)) ε := by
  let f : Promise (Cube I) := fun x => some (F x)
  let d := cost (ordinary I) f ε
  obtain ⟨p,hp,hb,ha⟩ := SmallError.optimal (ordinary I) f hε.le
  by_cases legal : Deg (ordinary I).coord d (fun x => sgn (F x))
  · have hd : udeg (ordinary I) f 0 ≤ d :=
      udeg_le (p:=fun x => sgn (F x)) ⟨legal,by
        intro z w eq
        have e : F z = w := Option.some.inj eq
        change |sgn (F z) - sgn w| ≤ 0
        rw [e,sub_self,abs_zero]⟩
    have budget : 1/ε ≤ (2:ℝ)^udeg (ordinary I) f 0 := by
      rw [div_le_iff₀ hε,mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^udeg (ordinary I) f 0)).mp floor
    exact (digits_le budget).trans (hd.trans (show d ≤ 2*d by omega))
  have close (x : Cube I) : |sgn (F x) - p x| ≤ 2*ε := by
    have m := ha x (F x) rfl
    have b := abs_le.mp (hb x)
    cases u : F x <;> rw [u] at m <;> norm_num [sgn] at m ⊢ <;>
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨_,_,_,_,a,b⟩ := Face.obstruction F legal hp close
  have price : 1 ≤ (2:ℝ)^(d+1) * ε := by linarith only [a.trans b]
  have nz : d ≠ 0 := by intro z; rw [z] at price; norm_num at price; linarith
  have bound := digits_le ((div_le_iff₀ hε).mpr price)
  exact bound.trans (show d+1 ≤ 2*d by omega)

/-- Small-error composition for total outer functions at all precisions down
to 2^(-deg F), with absolute constants and arbitrary partial inner blocks. -/
theorem total_window : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] (J : I → Type) [∀ i,Fintype (J i)]
    (F : Cube I → Bool) (g : (i : I) → Promise (Cube (J i))) (ε : ℝ),
    1/(2:ℝ)^udeg (ordinary I) (fun x => some (F x)) 0 ≤ ε → ε ≤ 1/3 →
    Estimates c C (fun x => some (F x)) g ε := by
  obtain ⟨c,C,hc,hC,h⟩ := fixed_precision 2
  refine ⟨c,C,hc,hC,?_⟩
  intro I inst inh J fin F g ε floor he
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) floor
  exact h I J _ g ε hε he (total_precision F hε he floor)

end PartialComposition.SmallError
