module

public import PromiseSharpAccuracy

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset PromiseGuard.Annulus
open scoped Classical
variable {G : ℕ}

def halfMesh (G : ℕ) := 6*2^(100*G)+1
def meshSize (G : ℕ) := halfMesh G + halfMesh G + 1
abbrev Points (G : ℕ) := Mesh G (meshSize G)
abbrev Powers (G : ℕ) := Fin G → Fin (cutoff G + 40*G)

def keep (_ : Points G) (x : Powers G) := order (fun _ => 1) x ≤ cutoff G

def series (x : Powers G) := joint sigma (fun s => route (theta s)) keep x

lemma enough_mesh (i : Fin G) : 6*counts i ≤ meshSize G := by
  have a := (scales (Nat.zero_lt_of_lt i.isLt)).upper i
  unfold meshSize halfMesh; omega

lemma profile_error (t : Fin G → ℝ) (unit : ∀ i, |t i| ≤ 1) :
    ‖(∑ s : Points G, sigma s * phase (route (theta s)) t) - (profileOf t:ℂ)‖ ≤
      4^G*err G + 2*(G*(err G*4^G)) := by
  have safe (i : Fin G) : |freqAt t i|+4*(counts i:ℤ) ≤ meshSize G := by
    have a := (scales (Nat.zero_lt_of_lt i.isLt)).upper i
    have b : |freqAt t i| ≤ ((2^(100*G):ℕ):ℤ)+1 := by push_cast; exact freq_le t unit i
    unfold meshSize halfMesh; omega
  rw [← wave_eval t safe (by unfold meshSize; omega)]
  exact integration_error (a:=radius G) (by unfold radius; have := Lpos G; positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Lge G))) (halfMesh G) enough_mesh t unit (near_cost G) far_cost

/-- Sum in the same generic power enumeration as joint_eval and asSeries_eval. -/
def polynomialValue {I : Type} [Fintype I] {R : ℕ} (u : (I → Fin R) → ℂ)
    (t : I → ℝ) :=
  ∑ x, u x * (PromiseGuard.mon (PromiseGuard.Annulus.exponent x) t:ℂ)

lemma series_error (h : 0 < G) (t : Fin G → ℝ) (unit : ∀ i, |t i| ≤ 1) :
    |(polynomialValue series t).re - profileOf t| ≤ 1/200 := by
  let v := fun s : Points G => route (theta s)
  have near (s : Points G) : ‖partialSum (keep s) (v s) t - phase (v s) t‖ ≤ err G := by
    have cap : ∑ i, |v s i| ≤ ((2^(100*G):ℕ):ℝ) := by
      push_cast
      exact route_budget h _
    apply (PromiseGuard.Annulus.ordinary (K:=40*G) (R:=cutoff G + 40*G) _ _ unit cap le_rfl).trans
    rw [Fintype.card_fin]
    exact taylor_cost h
  rw [← Complex.ofReal_re (profileOf t),← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  have eval : polynomialValue series t =
      ∑ s : Points G, sigma s * partialSum (keep s) (v s) t :=
    joint_eval sigma v keep t
  rw [eval]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ s : Points G, sigma s * phase (v s) t) _).trans
  apply le_trans _ (full_cost h)
  apply add_le_add _ (profile_error t unit)
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (variation (G:=G) enough_mesh)
    (by unfold err; have := Lpos G; positivity : 0 ≤ err G))
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (near s) (norm_nonneg _)

lemma series_order (x : Powers G) (nz : series x ≠ 0) (r : Fin G) :
    counts r < ∑ i ∈ univ.filter (r ≤ ·), (x i).val := by
  by_contra! low
  apply nz
  exact annihilate sigma (fun s => route (theta s)) keep x ⟨keep (fun _ => none) x,fun _ => Iff.rfl⟩
    (vanish enough_mesh (PromiseGuard.Annulus.exponent x) r low)

lemma series_cap (x : Powers G) (nz : series x ≠ 0) : ∑ i, (x i).val ≤ cutoff G := by
  by_contra! high
  apply nz
  apply sum_eq_zero
  intro s _
  have no : ¬keep s x := by simpa [keep,order] using high
  rw [ite_eq_right no,mul_zero]

/-- A scalar filter at *every* positive G. No asymptotic error
hypothesis and no coefficient-norm premise remains. -/
theorem filter_exists (h : 0 < G) : Nonempty (Filter G) := by
  let P := asSeries (series (G:=G)) (1/200)
  have fit (t : Fin G → ℝ) (unit : ∀ i, |t i| ≤ 1) :
      |P.value t| ≤ 1 ∧ |P.value t-profileOf t| ≤ 2*(1/200) := by
    rw [show P = asSeries (series (G:=G)) (1/200) from rfl,asSeries_eval]
    exact PromiseGuard.Annulus.normalize (profile_unit t).1 (profile_unit t).2
      (by norm_num : (0:ℝ) ≤ 1/200) (series_error h t unit)
  refine ⟨⟨P,fun t u => (fit t u).1,?_,?_,?_⟩⟩
  · intro α ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact series_cap x (mem_filter.mp hx).2
  · intro α ha r
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact series_order x (mem_filter.mp hx).2 r
  intro t unit high
  have a := (fit t unit).2
  rw [profile_high t high] at a
  linarith only [(abs_le.mp a).1]

end PartialComposition.Sharp
