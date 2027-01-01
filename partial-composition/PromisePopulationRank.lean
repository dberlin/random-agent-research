module

public import PromisePopulationOrbits
public import PromisePopulationProjection

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset ProductLaw PriceDensity Module
open scoped Classical
variable {I : Type} [Fintype I] {h m k : ℕ} (c : I → Fin h)

/-- The degree-k population slice is the image of the usual degree-k
space. A basis is not presupposed; some populations can be empty. -/
def panel (k : ℕ) : Submodule ℝ (Cube I → ℝ) := (space bit k).map (rotate c)

lemma panel_mono (km : k ≤ m) : panel c k ≤ panel c m := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,(show Deg bit k p from hp).mono km,rfl⟩

lemma panel_degree {p : Cube I → ℝ} (hp : p ∈ panel c k) : Deg bit k p := by
  obtain ⟨q,hq,rfl⟩ := hp
  change Deg bit k q at hq
  change Deg bit k (fun z => (∑ e : rotations c, q (z ∘ e.val)) / Fintype.card (rotations c))
  apply Deg.div
  refine Deg.sum univ (fun e : rotations c => fun z : Cube I => q (z ∘ e.val)) ?_
  intro e _
  have repr : (fun z : Cube I => q (z ∘ e.val)) =
      (fun z => ∑ S : Finset I, walshCoeff q S * walsh S (z ∘ e.val)) :=
    funext fun z => walsh_expansion _ _
  rw [repr]
  apply Deg.sum
  intro S _
  by_cases v : S.card ≤ k
  · exact ((Deg.prod S (fun i => bit (e.val i)) (fun i _ => Deg.var _)).smul _).mono v
  simp only [coeff_low hq (S:=S) (not_le.mp v),zero_mul]
  exact Deg.constant _

lemma panel_rank (m : ℕ) : finrank ℝ (panel c m) ≤ (m+1)^h := by
  let shape (S : Finset I) := fun a => (S.filter (fun i => c i = a)).card
  let X := Fin h → Fin (m+1)
  have ex (x : X) : ∃ p : Cube I → ℝ, ∀ S, (∀ a, shape S a = (x a).val) → rotate c (walsh S) = p := by
    by_cases yes : ∃ T, ∀ a, shape T a = (x a).val
    · obtain ⟨T,hT⟩ := yes
      exact ⟨_,fun S e => orbit_eq c S T (fun a => (e a).trans (hT a).symm)⟩
    exact ⟨0,fun S e => (yes ⟨S,e⟩).elim⟩
  choose f law using ex
  let V := Submodule.span ℝ (Set.range f)
  have le : panel c m ≤ V := by
    rintro _ ⟨p,hp,rfl⟩
    change Deg bit m p at hp
    have expand : p = ∑ S : Finset I, walshCoeff p S • walsh S := by
      funext z
      let eval : (Cube I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj z
      change p z = eval (∑ S : Finset I, walshCoeff p S • walsh S)
      rw [map_sum]
      exact (walsh_expansion p z).trans (sum_congr rfl fun _ _ => rfl)
    rw [expand,map_sum]
    apply Submodule.sum_mem
    intro S _
    rw [map_smul]
    by_cases sm : S.card ≤ m
    · let x : X := fun a => ⟨shape S a,Nat.lt_succ_of_le ((card_filter_le _ _).trans sm)⟩
      rw [law x S (fun _ => rfl)]
      exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self x))
    rw [coeff_low hp (S:=S) (not_le.mp sm),zero_smul]
    exact V.zero_mem
  have bound : finrank ℝ V ≤ Fintype.card X := finrank_range_le_card (R:=ℝ) f
  exact (Submodule.finrank_mono le).trans (bound.trans_eq (by simp [X]))

end PartialComposition.Population
