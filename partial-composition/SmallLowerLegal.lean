module
public import SmallLowerTail

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Spectral Round
open scoped Classical

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {f : Promise (Cube ι)}
  {r n D k j : ℕ} {ε : ℝ}

lemma attained_le {I Ω : Type} [Fintype I] [Fintype Ω] {B : Bits I Ω} {F : Promise Ω}
    {p : Ω → ℝ} (h : Approx B F D p (1-2*ε)) : cost B F ε ≤ D :=
  Nat.sInf_le (s:={d | ∃ q, Approx B F d q (1-2*ε)}) ⟨p,h⟩

lemma extends_le {I Ω : Type} [Fintype I] [Fintype Ω] {B : Bits I Ω} {F G : Promise Ω}
    (hε : 0 ≤ ε) (ext : Extends F G) : cost B F ε ≤ cost B G ε := by
  obtain ⟨p,d,b,a⟩ := SmallError.optimal B G hε
  exact attained_le (p:=p) ⟨d,b,fun z w h => a z w (ext z w h)⟩

/-- On the chosen sign the entire averaging measure lives on completions of
that sign. No accuracy is needed on undefined inputs. -/
theorem average_margin (P : System g r) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1-2*ε))
    (z : Cube ι) (w : Bool) (legal : f z = some w) : 1-2*ε ≤ sgn w * avg P p z := by
  let W (x : Blocks J) := ∏ i, (P i).selected (z i) (x i)
  have total : ∑ x, W x = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun i y => (P i).selected (z i) y)]
    exact prod_eq_one fun i _ => (P i).selected_total _
  unfold avg
  rw [mul_sum]
  calc
    _ = ∑ x, (1-2*ε) * W x := by rw [← mul_sum,total,mul_one]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [← mul_assoc]
      by_cases t : complete g x z
      · apply mul_le_mul_of_nonneg_right (h.2.2 x w ((complete_value f t).trans legal))
        apply prod_nonneg
        intro i _
        unfold Pair.selected
        split <;> exact sq_nonneg _
      · unfold complete at t
        obtain ⟨i,bad⟩ := not_forall.mp t
        have zero : W x = 0 := prod_eq_zero (mem_univ i) ((P i).selected_support _ _ bad)
        change _ ≤ _ * W x
        rw [zero,mul_zero,mul_zero]

/-- The exact precision transfer after truncation. -/
theorem recovered (P : System g r) {p : Blocks J → ℝ}
    (h : Approx (blocks J) (composition f g) D p (1-2*ε)) (hε : 0 < ε) (he : ε ≤ 1/3)
    (l : 0 < n) (scale : 16384 * 2^k * n ≤ r)
    (cut : D ≤ n*(j+1)) (fit : digits ε ≤ k*(j+1)) : cost (ordinary ι) f ε ≤ 3*j := by
  obtain ⟨Q,d,u⟩ := approximate_average P p h.1 h.2.1 l scale cut fit
  have weak : Approx (blocks J) (composition f g) D p (1/3) :=
    ⟨h.1,h.2.1,fun x w e => le_trans (by linarith) (h.2.2 x w e)⟩
  have unit := (averaged P p weak).1
  have bound (z : Cube ι) : |Q z| ≤ 33/32 := by
    have v := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans (u z)
    have a := abs_le.mp v
    have b := abs_le.mp (unit z)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply attained_le (p:=fun z => cubic (Q z))
  refine ⟨(iter_deg d 1).mono (by rw [pow_one]),fun z => cubic_unit (bound z),?_⟩
  intro z w legal
  exact restore hε he (digits_spec ε) (bound z) (unit z) (average_margin P h z w legal)
    (by rw [abs_sub_comm]; exact u z)

end PartialComposition.SmallError
