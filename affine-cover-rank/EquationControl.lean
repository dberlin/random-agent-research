import FlatGeometry
import Strong

/-! Affine equations certified by the actual values of masked tests. -/
namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {d n M : ℕ}

/-- A test need only be one on failures of its associated equation. -/
theorem equation_error (h T : Cube d → ℝ) (v : Cube d) (b : ZMod 2)
    (hit : ∀ x, dot v x ≠ b → T x = 1) (price : sp (h*T) ≤ M) :
    sp (h * (1 - sch v b)) ≤ 2*M := by
  have eq : h * (1 - sch v b) = h*T + sch v (b+1) * (h*T) := by
    rw [sch_add_one]
    funext x
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.one_apply,Pi.neg_apply]
    by_cases hx : dot v x = b
    · simp [sch,hx,CharTwo.add_self_eq_zero,sgn]
    · rw [hit x hx]; ring
  rw [eq]
  exact (sp_add_le _ _).trans ((Nat.add_le_add price ((sp_sch_mul _ _ _).trans price)).trans_eq
    (two_mul M).symm)

private lemma add_error (h : Cube d → ℝ) (u v : Cube d) (a b : ZMod 2) :
    sp (h * (1 - sch (u+v) (a+b))) ≤ sp (h * (1 - sch u a)) + sp (h * (1 - sch v b)) := by
  have e : sch (u+v) (a+b) = sch u a * sch v b := by
    funext x
    simp only [sch,Pi.mul_apply,dot_add_left,add_add_add_comm (dot u x) (dot v x) a b,sgn_add]
  rw [e,show h * (1 - sch u a * sch v b) =
    h * (1 - sch u a) + sch u a * (h * (1 - sch v b)) by ring]
  exact (sp_add_le _ _).trans (Nat.add_le_add_left (sp_sch_mul _ _ _) _)

/-- The joint answer map, including repeated equations. -/
def readings (v : Fin n → Cube d) : Cube d →ₗ[ZMod 2] Cube n where
  toFun x i := dot (v i) x
  map_add' x y := funext fun i => dot_add_right _ _ _
  map_smul' a x := by
    funext i
    change dot (v i) (a • x) = a * dot (v i) x
    rw [dot_comm,dot_smul,dot_comm x]

lemma dual_readings (v : Fin n → Cube d) (t : Cube n) (x : Cube d) :
    dot (∑ i, t i • v i) x = dot t (readings v x) := by
  simp only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,readings,
    LinearMap.coe_mk,AddHom.coe_mk,mul_sum,mul_assoc]
  rw [sum_comm]

variable (h : Cube d → ℝ) (T : Fin n → Cube d → ℝ) (v : Fin n → Cube d) (b : Cube n)
    (hit : ∀ i x, dot (v i) x ≠ b i → T i x = 1) (price : ∀ i, sp (h*T i) ≤ M)
include hit price

/-- All binary combinations are priced, including dependencies of the normals. -/
theorem combined_error (t : Cube n) :
    sp (h * (1 - sch (∑ i, t i • v i) (dot t b))) ≤ 2*n*M := by
  have step (s : Finset (Fin n)) :
      sp (h * (1 - sch (∑ i ∈ s, t i • v i) (∑ i ∈ s, t i * b i))) ≤ 2*s.card*M := by
    induction s using Finset.induction_on with
    | empty => simp [sch_zero,sp,wsupp,walsh]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi]
      have one : sp (h * (1 - sch (t i • v i) (t i * b i))) ≤ 2*M := by
        rcases zmod2_cases (t i) with e|e
        · simp [e,sch_zero,sp,wsupp,walsh]
        · simpa [e] using equation_error h (T i) (v i) (b i) (hit i) (price i)
      exact (add_error _ _ _ _ _).trans ((Nat.add_le_add one ih).trans_eq (by ring))
  simpa only [dot,card_univ,Fintype.card_fin] using step univ

/-- The normal span is large in the actual restricted domain, not just in
an abstract list of formal answers. -/
theorem span_error (u : Cube d) (hu : u ∈ Submodule.span (ZMod 2) (Set.range v)) :
    ∃ c, sp (h * (1 - sch u c)) ≤ 2*n*M := by
  obtain ⟨t,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hu
  exact ⟨dot t b, combined_error h T v b hit price t⟩

theorem consistent_error (z : Cube d) (hz : readings v z = b)
    (u : Cube d) (hu : u ∈ Submodule.span (ZMod 2) (Set.range v)) :
    sp (h * (1 - sch u (dot u z))) ≤ 2*n*M := by
  obtain ⟨t,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hu
  rw [dual_readings,hz]
  exact combined_error h T v b hit price t

/-- Orthogonal separation produces an actual contradictory combination. -/
theorem inconsistent_stop (bad : ¬ ∃ z, readings v z = b) : sp h ≤ 2*n*M := by
  have notmem : b ∉ perp (perp (LinearMap.range (readings v))) := by
    rw [perp_perp]; exact bad
  rw [mem_perp] at notmem
  push Not at notmem
  obtain ⟨t,ht,htb⟩ := notmem
  have id : (∑ i, t i • v i) = 0 := dot_eq_zero fun x => by
    rw [dual_readings]; exact mem_perp.mp ht _ ⟨x,rfl⟩
  rw [dot_comm] at htb
  have eb := (zmod2_cases (dot t b)).resolve_left htb
  have e := combined_error h T v b hit price t
  rw [id,eb,show (1 : ZMod 2) = 0+1 by simp,sch_add_one,sch_zero] at e
  have dbl : h * (1 - -(1 : Cube d → ℝ)) = fun x => (2:ℝ) * h x := by
    funext x
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,Pi.one_apply]; ring
  rwa [dbl,sp_const_mul (by norm_num)] at e

end
end AffineCoverRank.Flats
