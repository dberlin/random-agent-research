module

public import PromisePriceProjection

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset ProductLaw PriceDensity
open scoped Classical
variable {I : Type} [Fintype I] {h : ℕ}

def rotations (c : I → Fin h) : Subgroup (Equiv.Perm I) where
  carrier := {e | ∀ i, c (e i) = c i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb i => (ha (b i)).trans (hb i)
  inv_mem' := by
    intro e he i
    change c (e.symm i) = c i
    simpa using (he (e.symm i)).symm

/-- A linear average over all within-population permutations. -/
def rotate (c : I → Fin h) : (Cube I → ℝ) →ₗ[ℝ] (Cube I → ℝ) where
  toFun := fun p z => (∑ e : rotations c, p (z ∘ e.val)) / Fintype.card (rotations c)
  map_add' := by intro p q; ext; simp [sum_add_distrib,add_div]
  map_smul' := by intro r p; ext; simp [← mul_sum,mul_div_assoc]

lemma rotate_apply (c : I → Fin h) (p : Cube I → ℝ) (z : Cube I) :
    rotate c p z = (∑ e : rotations c, p (z ∘ e.val)) / Fintype.card (rotations c) := rfl

lemma rotate_bound (c : I → Fin h) {p : Cube I → ℝ} {a : ℝ} (z : Cube I)
    (hp : ∀ e : rotations c, |p (z ∘ e.val)| ≤ a) : |rotate c p z| ≤ a := by
  rw [rotate_apply,abs_div,abs_of_pos (by positivity : 0 < (Fintype.card (rotations c):ℝ)),
    div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm a] using
    (sum_le_sum (s:=univ) fun e _ => hp e)

lemma rotate_move (c : I → Fin h) (p : Cube I → ℝ) (e : rotations c) :
    rotate c (fun z => p (z ∘ e.val)) = rotate c p := by
  ext z
  rw [rotate_apply,rotate_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight e) (fun u : rotations c => p (z ∘ u.val))

/-- Fibre sizes, including complements, determine the orbit. -/
lemma matching (c : I → Fin h) (S T : Finset I)
    (eq : ∀ a, (S.filter (fun i => c i = a)).card = (T.filter (fun i => c i = a)).card) :
    ∃ e : rotations c, S.map e.val.toEmbedding = T := by
  let f (U : Finset I) (i : I) := (c i,decide (i ∈ U))
  have count (U : Finset I) (a : Fin h) (b : Bool) :
      Fintype.card {i : I // f U i = (a,b)} =
        if b then (U.filter (fun i => c i = a)).card else
          (univ.filter (fun i => c i = a)).card - (U.filter (fun i => c i = a)).card := by
    rw [Fintype.card_subtype]
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      rw [← card_sdiff_of_subset (show U.filter (fun i => c i = a) ⊆ univ.filter (fun i => c i = a)
        from filter_subset_filter _ (subset_univ _))]
      congr 1
      ext i
      simp [f]; tauto
    simp only [ite_true]
    congr 1
    ext i
    simp [f,and_comm]
  have sizes (y) : Fintype.card {i : I // f S i = y} = Fintype.card {i : I // f T i = y} := by
    obtain ⟨a,b⟩ := y
    rw [count,count,eq]
  let bij (y) := Fintype.equivOfCardEq (sizes y)
  let e : Equiv.Perm I := Equiv.ofFiberEquiv (f:=f S) (g:=f T) bij
  have map (i) : f T (e i) = f S i := Equiv.ofFiberEquiv_map bij i
  refine ⟨⟨e,fun i => congrArg Prod.fst (map i)⟩,?_⟩
  ext x
  obtain ⟨i,rfl⟩ := e.surjective x
  change e.toEmbedding i ∈ S.map e.toEmbedding ↔ e i ∈ T
  rw [mem_map']
  have d := congrArg Prod.snd (map i)
  simpa [f] using d.symm

lemma orbit_eq (c : I → Fin h) (S T : Finset I)
    (eq : ∀ a, (S.filter (fun i => c i = a)).card = (T.filter (fun i => c i = a)).card) :
    rotate c (walsh S) = rotate c (walsh T) := by
  obtain ⟨e,rfl⟩ := matching c S T eq
  have l : walsh (S.map e.val.toEmbedding) = fun z => walsh S (z ∘ e.val) := by
    funext z
    rw [walsh,prod_map]; rfl
  rw [l,rotate_move]

end PartialComposition.Population
