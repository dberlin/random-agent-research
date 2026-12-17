module
public import RepairInterpolation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Basic
@[expose] public section
noncomputable section
namespace SignedRepair.Cube
open Finset SignedRepair.Finite Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Formula (I : Type) := Weights I →ᵃ[ℝ] Weights I

def domain (I : Type) [Fintype I] [DecidableEq I] : Set (Weights I) :=
  {p | (∑ x, p x) = 1 ∧ repairable p ∧ ∃ z, ∀ x, x ≠ z → 0 ≤ p x}

def fixed (z : Finset I) : Set (Weights I) :=
  {p | (∑ x, p x) = 1 ∧ repairable p ∧ ∀ x, x ≠ z → 0 ≤ p x}

structure Retraction (D : Set (Weights I)) (R : Weights I → Weights I) : Prop where
  continuous : ContinuousOn R D
  repair : ∀ p ∈ D, same p (R p) ∧ ∀ x, 0 ≤ R p x
  fixes : ∀ p ∈ D, (∀ x, 0 ≤ p x) → R p = p

def Uses (D : Set (Weights I)) (R : Weights I → Weights I) (L : ℕ) :=
  ∃ F : Fin L → Formula I, ∀ p ∈ D, ∃ i, R p = F i p

def achievable (D : Set (Weights I)) (L : ℕ) := ∃ R, Retraction D R ∧ Uses D R L

theorem restrict_fixed (z : Finset I) {L : ℕ} (h : achievable (domain I) L) : achievable (fixed z) L := by
  obtain ⟨R,hR,F,hF⟩ := h
  have sub : fixed z ⊆ domain I := fun _ hp => ⟨hp.1,hp.2.1,z,hp.2.2⟩
  exact ⟨R,⟨hR.continuous.mono sub,fun p hp => hR.repair p (sub hp),
    fun p hp => hR.fixes p (sub hp)⟩,F,fun p hp => hF p (sub hp)⟩

/-- Continuity forces a formula to recur at the endpoint and at a
    strictly positive parameter. No assumption on its selection region. -/
theorem recur {D : Set (Weights I)} {R : Weights I → Weights I} {L : ℕ}
    (hR : Retraction D R) (F : Fin L → Formula I) (hF : ∀ p ∈ D, ∃ i, R p = F i p)
    (p d : Weights I) (hp : p ∈ D) (hf : R p = p)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, t • d + p ∈ D) :
    ∃ i : Fin L, ∃ t : ℝ, 0 < t ∧ t • d + p ∈ D ∧ R (t • d + p) = t • (F i).linear d + p := by
  let path (t : ℝ) := t • d + p
  have ht : Tendsto path (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous path := (continuous_id.smul continuous_const).add continuous_const
    simpa [path] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hr := (hR.continuous p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,h⟩)
  have hall : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, R (path t) = F i (path t) → F i p = p := by
    apply eventually_all.mpr; intro i
    by_cases hi : F i p = p
    · exact Eventually.of_forall fun _ _ => hi
    have hg := ((F i).continuous_of_finiteDimensional.continuousAt.tendsto.comp ht).sub hr
    have hz : F i p - R p ≠ 0 := sub_ne_zero.mpr (by rwa [hf])
    exact (hg.eventually_ne hz).mono fun t he e => (he (sub_eq_zero.mpr e.symm)).elim
  obtain ⟨t,hpos,hd,hall⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (h.and hall)).exists
  obtain ⟨i,he⟩ := hF _ hd
  refine ⟨i,t,hpos,hd,he.trans ?_⟩
  have ha := (F i).map_vadd p (t • d)
  change F i (t • d + p) = _ + F i p at ha
  rw [ha,map_smul,hall i he]

def ray (z x : Finset I) : ℝ := (if ∅ = x then 1 else 0) - (if z = x then 1 else 0)

theorem ray_moment (z s : Finset I) : moment (ray z) s =
    (if s ⊆ ∅ then (1:ℝ) else 0) - (if s ⊆ z then 1 else 0) := by
  let f (x : Finset I) : ℝ := if s ⊆ x then 1 else 0
  have h (x) : (if s ⊆ x then ray z x else 0) = (if ∅ = x then f x else 0) - (if z = x then f x else 0) := by
    by_cases hs : s ⊆ x <;> simp [ray,f,hs]
  simp only [moment,h,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,f]

theorem moment_add (v p : Weights I) (t : ℝ) (s : Finset I) :
    moment (t • v + p) s = t * moment v s + moment p s := by
  unfold moment; rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro x _; split <;> simp

def uniform (S : Finset (Finset I)) (x : Finset I) : ℝ := if x ∈ S then 1 / (S.card:ℝ) else 0

theorem uniform_prob {S : Finset (Finset I)} (hs : S.Nonempty) : probability (uniform S) := by
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  constructor
  · simp only [uniform,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one_div,div_self hp.ne']
  · intro x; unfold uniform; split <;> positivity

theorem ray_good {pick : Mon I → Finset I} {rank : Mon I → ℕ} (h : Triangular pick rank)
    (z : Finset I) (S : Finset (Finset I)) (hs : S.Nonempty) (he : S = univ.image pick) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t • ray z + uniform S ∈ fixed z := by
  obtain ⟨v,hv,ho⟩ := h.interpolate (Finite.image feature (ray z))
  have hp := uniform_prob hs
  have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hh (x) : 0 < uniform S x ∨ 0 ≤ v x ∧ 0 ≤ uniform S x := by
    by_cases hx : x ∈ S
    · exact .inl (by simp [uniform,hx,hc])
    · exact .inr ⟨(ho x (by rwa [← he])).ge,(hp.2 x)⟩
  obtain ⟨a,ha,hv'⟩ := step _ _ hh
  apply (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 a from Ioc_mem_nhdsGT ha).mono
  intro t ht
  refine ⟨?_,⟨t • v + uniform S,same_iff.mpr ?_,?_⟩,?_⟩
  · rw [← moment_empty,moment_add,ray_moment,moment_empty,hp.1]; simp
  · intro j hj; rw [moment_add,moment_add,same_iff.mp (show same v (ray z) from hv) _ hj]
  · intro x; simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_comm] using hv' t ht.1.le ht.2 x
  · intro x hx
    have hr : 0 ≤ ray z x := by simp [ray,Ne.symm hx]; split <;> simp
    exact add_nonneg (mul_nonneg ht.1.le hr) (hp.2 x)
end SignedRepair.Cube
