module
public import RepairCube
@[expose] public section
noncomputable section
namespace SignedRepair.Cube
open Finset SignedRepair.Finite
variable {I : Type} [Fintype I] [DecidableEq I]

/-- An ordered transversal of the monomials. Later pivots may contribute
    to earlier tests, but not conversely. -/
structure Triangular (pick : Mon I → Finset I) (rank : Mon I → ℕ) : Prop where
  contains : ∀ i, i.val ⊆ pick i
  order : ∀ i j, i.val ⊆ pick j → i ≠ j → rank j < rank i

def columns (pick : Mon I → Finset I) : (Mon I → ℝ) →ₗ[ℝ] (Mon I → ℝ) where
  toFun u i := ∑ j, u j * feature (pick j) i
  map_add' := by intros; funext; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' := by intros; funext; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

theorem Triangular.interpolate {pick : Mon I → Finset I} {rank : Mon I → ℕ} (h : Triangular pick rank)
    (b : Mon I → ℝ) : ∃ v : Weights I, Finite.image feature v = b ∧ ∀ x, x ∉ univ.image pick → v x = 0 := by
  have inj : Function.Injective (columns pick) := by
    intro u v he
    by_contra hn
    let S := univ.filter fun i => u i ≠ v i
    have hs : S.Nonempty := by
      by_contra h'; apply hn; funext i; by_contra hi
      exact h' ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨i,hi,hm⟩ := S.exists_min_image rank hs
    have hz : (∑ j, (u-v) j * feature (pick j) i) = 0 :=
      congrFun (show columns pick (u-v) = 0 by rw [map_sub,he,sub_self]) i
    rw [sum_eq_single i] at hz
    · simp [h.contains i] at hz
      exact (mem_filter.mp hi).2 (sub_eq_zero.mp hz)
    · intro j _ hj
      by_cases h' : i.val ⊆ pick j
      · have he' : u j = v j := by
          by_contra hn'; exact (h.order i j h' hj.symm).not_ge (hm j (mem_filter.mpr ⟨mem_univ _,hn'⟩))
        simp [he']
      · simp [h']
    · simp
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj b
  let v (x) := ∑ j : Mon I with pick j = x, u j
  refine ⟨v,?_,?_⟩
  · funext i; rw [← hu]
    change (∑ x, v x * feature x i) = ∑ j, u j * feature (pick j) i
    rw [← sum_fiberwise univ pick (fun j => u j * feature (pick j) i)]
    apply sum_congr rfl; intro x _; unfold v; rw [sum_mul]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  · intro x hx; unfold v; apply sum_eq_zero; intro j hj
    exact (hx (mem_image.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩)).elim

theorem standard : Triangular (I := I) (fun j => j.val) (fun j => 2 - j.val.card) := by
  refine ⟨fun _ => Subset.rfl,fun i j h he => ?_⟩
  have hh : i.val.card < j.val.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,fun e => he (Subtype.ext e)⟩)
  have := (mem_tests _).mp j.property; omega

theorem basis_move (z : Finset I) : ∃ v : Weights I, (∀ x, 2 < x.card → v x = 0) ∧
    same v (fun x => if z = x then 1 else 0) := by
  obtain ⟨v,hv,he⟩ := standard.interpolate (feature z)
  refine ⟨v,fun x hx => he x ?_,?_⟩
  · intro ha; obtain ⟨j,_,rfl⟩ := mem_image.mp ha; exact hx.not_ge ((mem_tests _).mp j.property)
  · unfold same; rw [hv]; funext j; simp only [Finite.image,dot,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

/-- A common strictly positive step for finitely many one-sided bounds. -/
theorem step {X : Type} [Fintype X] (p d : X → ℝ) (h : ∀ i, 0 < p i ∨ 0 ≤ d i ∧ 0 ≤ p i) :
    ∃ t : ℝ, 0 < t ∧ ∀ a, 0 ≤ a → a ≤ t → ∀ i, 0 ≤ p i + a * d i := by
  classical
  let S := univ.filter fun i => d i < 0
  have hp (i) (hi : i ∈ S) : 0 < p i := (h i).resolve_right (fun e => (mem_filter.mp hi).2.not_ge e.1)
  have hx : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t ≤ p i / (-d i) := by
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun i => p i / (-d i)) hn
      exact ⟨_,div_pos (hp _ hi) (neg_pos.mpr (mem_filter.mp hi).2),hm⟩
    · exact ⟨1,one_pos,fun i hi => (hn ⟨i,hi⟩).elim⟩
  obtain ⟨t,ht,hm⟩ := hx
  refine ⟨t,ht,fun a ha ha' i => ?_⟩
  rcases lt_or_ge (d i) 0 with hi|hi
  · have := (le_div_iff₀ (neg_pos.mpr hi)).mp (ha'.trans (hm _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))
    linarith
  · exact add_nonneg ((h i).elim le_of_lt And.right) (mul_nonneg ha hi)
end SignedRepair.Cube
