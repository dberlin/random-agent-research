module

public import ExactComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Unbounded
open scoped Classical
variable {Ω : Type} [Fintype Ω]

/-- Finite-dimensional separation on any designated support. The test
family need not be closed or bounded. In particular it can contain full
lines as well as nonnegative rays. -/
theorem law_of_gap (active : Ω → Prop) (T : Set (Ω → ℝ)) (conv : Convex ℝ T)
    (inh : T.Nonempty) {a b : ℝ} (pos : 0 < a) (lt : a < b)
    (gap : ∀ p ∈ T, ¬ ∀ x, active x → p x < b) :
    ∃ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) ∧ (∀ x, ¬ active x → μ x = 0) ∧
      (∑ x, μ x) = 1 ∧ ∀ p ∈ T, a ≤ ∑ x, μ x * p x := by
  let U := {p : Ω → ℝ | ∀ x, active x → p x < b}
  have op : IsOpen U := by
    have eq : U = ⋂ x, {p : Ω → ℝ | active x → p x < b} := by ext; simp [U]
    rw [eq]
    apply isOpen_iInter_of_finite
    intro x
    by_cases live : active x
    · simp only [live,true_implies]
      exact isOpen_lt (continuous_apply x) continuous_const
    rw [show {p : Ω → ℝ | active x → p x < b} = Set.univ by ext; simp [live]]
    exact isOpen_univ
  have cv : Convex ℝ U := by
    intro p hp q hq u v hu hv uv x hx
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ ≤ u * max (p x) (q x) + v * max (p x) (q x) := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ..) hu) (mul_le_mul_of_nonneg_left (le_max_right ..) hv)
      _ = max (p x) (q x) := by rw [← add_mul,uv,one_mul]
      _ < _ := max_lt (hp x hx) (hq x hx)
  have dj : Disjoint U T := Set.disjoint_left.mpr (fun ⦃p⦄ h t => gap p t h)
  obtain ⟨L,u,left,right⟩ := geometric_hahn_banach_open cv op conv dj
  have up : 0 < u := by simpa using left 0 (show (0 : Ω → ℝ) ∈ U from fun _ _ => pos.trans lt)
  let w (x : Ω) := L (Pi.single x 1)
  have atom (x) (nz : w x ≠ 0) : active x ∧ 0 < w x := by
    by_contra bad
    have mem : (u/w x) • Pi.single x (1:ℝ) ∈ U := by
      intro y hy
      by_cases same : y = x
      · subst y
        have neg : w x ≤ 0 := le_of_not_gt (fun e => bad ⟨hy,e⟩)
        simp only [Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one]
        exact (div_nonpos_of_nonneg_of_nonpos up.le neg).trans_lt (pos.trans lt)
      simpa [Pi.single_apply,same] using pos.trans lt
    have h := left _ mem
    rw [map_smul,smul_eq_mul,show L (Pi.single x 1) = w x from rfl,div_mul_cancel₀ _ nz] at h
    exact lt_irrefl _ h
  have nn (x) : 0 ≤ w x := by
    by_cases z : w x = 0
    · exact z.ge
    exact (atom x z).2.le
  have form (p : Ω → ℝ) : L p = ∑ x, w x * p x := by
    rw [expand_functional]
    exact sum_congr rfl fun x _ => mul_comm _ _
  have total : 0 < ∑ x, w x := by
    by_contra! fail
    have vanish := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun x _ => nn x)).mp
      (le_antisymm fail (sum_nonneg fun x _ => nn x))
    obtain ⟨p,hp⟩ := inh
    have e := up.trans_le (right p hp)
    rw [form,sum_eq_zero (fun x hx => by rw [vanish x hx,zero_mul])] at e
    exact lt_irrefl _ e
  refine ⟨fun x => w x/(∑ y, w y),fun x => div_nonneg (nn x) total.le,?_,?_,?_⟩
  · intro x no
    have e : w x = 0 := Classical.byContradiction (fun h => no (atom x h).1)
    exact div_eq_zero_iff.mpr (.inl e)
  · rw [← sum_div,div_self total.ne']
  intro p hp
  have h := (left _ (show (fun _ : Ω => a) ∈ U from fun _ _ => lt)).le.trans (right p hp)
  rw [form,form,← sum_mul,mul_comm _ a] at h
  simp only [div_mul_eq_mul_div,← sum_div]
  exact (le_div_iff₀ total).mpr h

end PartialComposition.Endpoint
