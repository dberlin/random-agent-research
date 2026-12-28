module

public import PowerPassiveBoxMin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sort
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Probability.Independence.Basic

/-! Strict local minima for the passive-edge sampler of Theorem 33. Moving the
least rank in a closed neighbourhood to its centre can only delay a common
neighbour of earlier requirements. No vertex or edge is deleted. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset

variable {J : Type} [Fintype J] (G : SimpleGraph J)

/-- One strict order of all axes, with smaller ranks earlier. -/
abbrev Priority (J : Type) [Fintype J] := J ≃ Fin (Fintype.card J)

/-- All comparisons use the original graph, including neighbours which are
not themselves local minima. -/
def localMinima {α : Type} [LinearOrder α] (u : J → α) : Finset J :=
  univ.filter fun i => ∀ j, G.Adj i j → u i < u j

theorem mem_localMinima {α : Type} [LinearOrder α] (u : J → α) (i : J) :
    i ∈ localMinima G u ↔ ∀ j, G.Adj i j → u i < u j := by
  simp only [localMinima, mem_filter, mem_univ, true_and]

theorem localMinima_independent {α : Type} [LinearOrder α] (u : J → α) :
    Independent (fun j => G.neighborFinset j) (localMinima G u) := by
  intro i hi j hj e
  have h := (G.mem_neighborFinset i j).mp e
  exact lt_asymm ((mem_localMinima G u i).mp hi j h) ((mem_localMinima G u j).mp hj i h.symm)

private def winners (S : Finset J) : Finset (Priority J) :=
  univ.filter fun r => S ⊆ localMinima G r

private theorem winners_step {i : J} {S : Finset J} (hi : i ∉ S)
    (ind : Independent (fun j => G.neighborFinset j) (insert i S)) :
    #(winners G S) ≤ (G.degree i + 1) * #(winners G (insert i S)) := by
  let C := insert i (G.neighborFinset i)
  let swap (k : J) (r : Priority J) : Priority J := (Equiv.swap i k).trans r
  let B (k : J) := (winners G (insert i S)).image (swap k)
  have sub : winners G S ⊆ C.biUnion B := by
    intro r hr
    obtain ⟨k,hk,least⟩ := exists_min_image C r ⟨i,mem_insert_self _ _⟩
    have delay (j : J) (hj : j ≠ i) : r j ≤ swap k r j := by
      change r j ≤ r (Equiv.swap i k j)
      by_cases e : j = k
      · subst j
        rw [Equiv.swap_apply_right]
        exact least i (mem_insert_self _ _)
      · rw [Equiv.swap_apply_of_ne_of_ne hj e]
    refine mem_biUnion.mpr ⟨k,hk,mem_image.mpr ⟨swap k r,?_,?_⟩⟩
    · refine mem_filter.mpr ⟨mem_univ _,insert_subset ?_ ?_⟩
      · refine (mem_localMinima G _ _).mpr fun j e => ?_
        have h : swap k r i = r k := congrArg r (Equiv.swap_apply_left i k)
        apply lt_of_le_of_ne _ (fun eq => e.ne ((swap k r).injective eq))
        rw [h]
        exact (least j (mem_insert_of_mem ((G.mem_neighborFinset i j).mpr e))).trans
          (delay j e.ne.symm)
      · intro x hx
        have nx : x ≠ i := ne_of_mem_of_not_mem hx hi
        have nk : x ≠ k := by
          rintro rfl
          exact (mem_insert.mp hk).elim nx (ind i (mem_insert_self _ _) x (mem_insert_of_mem hx))
        refine (mem_localMinima G _ _).mpr fun j e => ?_
        have nj : j ≠ i := fun eq => ind x (mem_insert_of_mem hx) j
          (eq.symm ▸ mem_insert_self _ _) ((G.mem_neighborFinset x j).mpr e)
        have fixed : swap k r x = r x := congrArg r (Equiv.swap_apply_of_ne_of_ne nx nk)
        rw [fixed]
        exact ((mem_localMinima G r x).mp ((mem_filter.mp hr).2 hx) j e).trans_le (delay j nj)
    · apply Equiv.ext
      intro j
      change r (Equiv.swap i k (Equiv.swap i k j)) = r j
      exact congrArg r ((Equiv.swap i k).symm_apply_apply j)
  calc
    _ ≤ ∑ k ∈ C, #(B k) := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ C, #(winners G (insert i S)) := sum_le_sum fun _ _ => card_image_le
    _ = _ := by rw [sum_const, smul_eq_mul, show #C = G.degree i + 1 from
      card_insert_of_notMem (G.notMem_neighborFinset_self i)]

/-- Uniform distinct ranks: a simultaneous lower bound, with no disjointness
requirement on the closed neighbourhoods. The denominator counts all orders. -/
theorem localMinima_probability (S : Finset J) (ind : Independent (fun j => G.neighborFinset j) S) :
    (∏ i ∈ S, ((G.degree i : ℝ) + 1)⁻¹) ≤
      (#{r : Priority J | S ⊆ localMinima G r} : ℝ) / Fintype.card (Priority J) := by
  let : Nonempty (Priority J) := ⟨Fintype.equivFin J⟩
  have pos : 0 < (Fintype.card (Priority J) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ pos]
  change _ ≤ (#(winners G S) : ℝ)
  induction S using Finset.induction_on with
  | empty => simp [winners]
  | @insert i S hi ih =>
    have hS : Independent (fun j => G.neighborFinset j) S := fun x hx y hy =>
      ind x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    rw [prod_insert hi, mul_assoc, inv_mul_le_iff₀ (by positivity)]
    refine (ih hS).trans ?_
    exact_mod_cast winners_step G hi ind

section Continuous
open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The open order cell belonging to a given ranking. -/
def priorityCell (r : Priority J) : Set (J → I) := {u | StrictMono (u ∘ r.symm)}

private theorem priorityCell_lt {r : Priority J} {u : J → I} (h : u ∈ priorityCell r)
    (i j : J) : u i < u j ↔ r i < r j := by
  change StrictMono (u ∘ r.symm) at h
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h.lt_iff_lt (a := r i) (b := r j)

private theorem priorityCell_disjoint {r s : Priority J} (ne : r ≠ s) :
    Disjoint (priorityCell r) (priorityCell s) := by
  refine Set.disjoint_left.mpr fun u hr hs => ne ?_
  have h : StrictMono (s ∘ r.symm) := by
    intro i j hij
    exact (priorityCell_lt hs _ _).mp ((show StrictMono (u ∘ r.symm) from hr) hij)
  apply Equiv.ext
  intro i
  simpa using (h.apply_eq (x := r i)).symm

private theorem priorityCell_exists {u : J → I} (hu : Function.Injective u) :
    ∃ r : Priority J, u ∈ priorityCell r := by
  let _ : LinearOrder J := LinearOrder.lift' u hu
  let e := monoEquivOfFin J rfl
  exact ⟨e.symm.toEquiv,fun _ _ h => e.strictMono h⟩

private theorem priorities_injective :
    ∀ᵐ u ∂Measure.pi (fun _ : J => (volume : Measure I)), Function.Injective u := by
  let μ := fun _ : J => (volume : Measure I)
  have ind : iIndepFun (fun i : J => Function.eval i : J → (J → I) → I) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  change ∀ᵐ u ∂Measure.pi μ, ∀ i j, u i = u j → i = j
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases e : i = j
  · exact Filter.Eventually.of_forall fun _ _ => e
  have pair := (ind.indepFun e).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  rw [(measurePreserving_eval μ i).map_eq, (measurePreserving_eval μ j).map_eq] at pair
  have null : ((Measure.pi μ).map (fun u => (u i,u j))) (Set.diagonal I) = 0 := by
    rw [pair, Measure.measure_prod_null measurableSet_diagonal]
    exact Filter.Eventually.of_forall fun x => by
      change volume {y : I | x = y} = 0
      simp
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    measurableSet_diagonal] at null
  have hn : ∀ᵐ u ∂Measure.pi μ, u i ≠ u j := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    exact null
  exact hn.mono fun _ h eq => (h eq).elim

/-- The order of independent continuous uniform priorities is exactly uniform
on all rankings, for every event in the finite rank space. -/
theorem priorityCell_probability (A : Finset (Priority J)) :
    (Measure.pi (fun _ : J => (volume : Measure I))).real (⋃ r ∈ A, priorityCell r) =
      (#A : ℝ) / Fintype.card (Priority J) := by
  let μ := Measure.pi (fun _ : J => (volume : Measure I))
  let ν := Measure.pi (fun _ : Fin (Fintype.card J) => (volume : Measure I))
  let T := {v : Fin (Fintype.card J) → I | StrictMono v}
  have mt : MeasurableSet T := by
    change MeasurableSet {v : Fin (Fintype.card J) → I | ∀ i j, i < j → v i < v j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have pres (r : Priority J) : MeasurePreserving (fun u : J → I => u ∘ r.symm) μ ν :=
    MeasurePreserving.symm _ (measurePreserving_piCongrLeft
      (α := fun _ => I) (fun _ : J => volume) r.symm)
  have count (B : Finset (Priority J)) :
      μ.real (⋃ r ∈ B, priorityCell r) = (#B : ℝ) * ν.real T := by
    rw [measureReal_biUnion_finset (fun _ _ _ _ h => priorityCell_disjoint h)
      (fun r _ => mt.preimage (pres r).measurable)]
    have eq (r : Priority J) : μ.real (priorityCell r) = ν.real T :=
      (pres r).measureReal_preimage mt.nullMeasurableSet
    simp only [eq, sum_const, nsmul_eq_mul]
  have all : (⋃ r ∈ (univ : Finset (Priority J)), priorityCell r) =ᵐ[μ] Set.univ := by
    filter_upwards [priorities_injective (J := J)] with u hu
    obtain ⟨r,hr⟩ := priorityCell_exists hu
    rw [Set.mem_iUnion₂]
    exact ⟨fun _ => Set.mem_univ _,fun _ => ⟨r,mem_univ _,hr⟩⟩
  have norm := (count univ).symm.trans ((measureReal_congr all).trans probReal_univ)
  rw [card_univ] at norm
  let : Nonempty (Priority J) := ⟨Fintype.equivFin J⟩
  have pos : 0 < (Fintype.card (Priority J) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [count A, eq_div_iff pos.ne', mul_assoc, mul_comm (ν.real T), norm, mul_one]

/-- The strict local-minimum inclusion event under the actual iid `[0,1]` law. -/
theorem localMinima_iid (S : Finset J) (ind : Independent (fun j => G.neighborFinset j) S) :
    (∏ i ∈ S, ((G.degree i : ℝ) + 1)⁻¹) ≤
      (Measure.pi (fun _ : J => (volume : Measure I))).real {u | S ⊆ localMinima G u} := by
  refine (localMinima_probability G S ind).trans ?_
  rw [← priorityCell_probability]
  refine measureReal_mono ?_
  intro u hu
  obtain ⟨r,hr,cell⟩ := Set.mem_iUnion₂.mp hu
  intro i hi
  refine (mem_localMinima G u i).mpr fun j e => (priorityCell_lt cell i j).mpr ?_
  exact (mem_localMinima G r i).mp ((mem_filter.mp hr).2 hi) j e

end Continuous

variable {L : Type} {Y : J → Type} [∀ i, Fintype (Y i)] (label : ∀ i, Y i → L)

/-- Only labels in the finite alphabets need an order. -/
def priorityLabels : Finset L := univ.biUnion fun i => univ.image (label i)

def priorityLabel (i : J) (y : Y i) : priorityLabels label :=
  ⟨label i y,mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ _)⟩⟩

/-- All occurrences of a given label compare the same priorities. -/
def priorityBox (r : priorityLabels label → Priority J) : Box G label :=
  ⟨fun i => univ.filter fun y => i ∈ localMinima G (r (priorityLabel label i y)), by
    intro i x hx j _ e y hy eq
    have same : priorityLabel label i x = priorityLabel label j y := Subtype.ext eq
    have h := (mem_filter.mp hx).2
    rw [same] at h
    exact localMinima_independent G _ i h j (mem_filter.mp hy).2 ((G.mem_neighborFinset i j).mpr e)⟩

private theorem priorityRequirements_independent (p : ∀ i, Y i) (hp : Valid G.Adj label p)
    (l : priorityLabels label) :
    Independent (fun j => G.neighborFinset j) {i | priorityLabel label i (p i) = l} := by
  intro i hi j hj e
  exact hp i j ((G.mem_neighborFinset i j).mp e)
    (congrArg Subtype.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

open MeasureTheory in
/-- The same tuple bound directly on the product of iid `[0,1]` priority
vectors, one for each label in the finite alphabets. -/
theorem priorityBox_iid (p : ∀ i, Y i) (hp : Valid G.Adj label p) :
    (∏ i, ((G.degree i : ℝ) + 1)⁻¹) ≤
      (Measure.pi (fun _ : priorityLabels label =>
        Measure.pi fun _ : J => (volume : Measure unitInterval))).real
        {u | ∀ i, i ∈ localMinima G (u (priorityLabel label i (p i)))} := by
  let f (i : J) := priorityLabel label i (p i)
  let S (l : priorityLabels label) := univ.filter fun i => f i = l
  let E (l : priorityLabels label) := {v : J → unitInterval | S l ⊆ localMinima G v}
  have event : {u : priorityLabels label → J → unitInterval | ∀ i, i ∈ localMinima G (u (f i))} =
      Set.univ.pi E := by
    ext u
    constructor
    · intro h l _ i hi
      rw [← (mem_filter.mp hi).2]
      exact h i
    · exact fun h i => h (f i) (Set.mem_univ _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  rw [event, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    ← prod_fiberwise univ f (fun i => ((G.degree i : ℝ) + 1)⁻¹)]
  exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => by positivity)
    (fun l _ => localMinima_iid G (S l) (priorityRequirements_independent G label p hp l))

/-- Independent uniform orders across labels. Nonadjacent occurrences of a
repeated label are accounted for jointly by `localMinima_probability`. -/
theorem priorityBox_probability (p : ∀ i, Y i) (hp : Valid G.Adj label p) :
    (∏ i, ((G.degree i : ℝ) + 1)⁻¹) ≤
      (#{r | Contains G label (priorityBox G label r) p} : ℝ) /
        Fintype.card (priorityLabels label → Priority J) := by
  let f (i : J) := priorityLabel label i (p i)
  let S (l : priorityLabels label) := univ.filter fun i => f i = l
  have event : univ.filter (fun r => Contains G label (priorityBox G label r) p) =
      Fintype.piFinset (fun l => winners G (S l)) := by
    ext r
    rw [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨_,h⟩ l
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      rw [← (mem_filter.mp hi).2]
      exact (mem_filter.mp (h i)).2
    · intro h
      exact ⟨mem_univ _,fun i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (h (f i))).2
        (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩⟩
  rw [event, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ← prod_div_distrib, ← prod_fiberwise univ f (fun i => ((G.degree i : ℝ) + 1)⁻¹)]
  exact prod_le_prod₀ (fun l _ => prod_nonneg fun _ _ => by positivity)
    (fun l _ => localMinima_probability G (S l) (priorityRequirements_independent G label p hp l))

/-- Push forward the uniform order law and scale it to cover each eligible
passive tuple. The cover has exactly the product mass even for empty sides. -/
theorem priorityBox_fractional :
    let Ω := priorityLabels label → Priority J
    let M := ∏ i, ((G.degree i : ℝ) + 1)
    let w := fun B : Box G label => ∑ r : Ω,
      if priorityBox G label r = B then M / Fintype.card Ω else 0
    Fractional G label w ∧ (∑ B, w B) = M := by
  let : Nonempty (Priority J) := ⟨Fintype.equivFin J⟩
  intro Ω M w
  have pos : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have mpos : 0 < M := prod_pos fun _ _ => by positivity
  refine ⟨⟨fun B => sum_nonneg fun _ _ => ite_nonneg (by positivity) le_rfl,?_⟩,?_⟩
  · intro p hp
    have bound := priorityBox_probability G label p hp
    rw [prod_inv_distrib, inv_le_iff_one_le_mul₀' mpos] at bound
    unfold w
    rw [sum_comm]
    simp only [sum_ite_eq, mem_filter, mem_univ, true_and]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm _ M, mul_div_assoc]
    exact bound
  · unfold w
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ M pos.ne'

#print axioms Priority
#print axioms localMinima
#print axioms mem_localMinima
#print axioms localMinima_independent
#print axioms localMinima_probability
#print axioms priorityCell
#print axioms priorityCell_probability
#print axioms localMinima_iid
#print axioms priorityLabels
#print axioms priorityLabel
#print axioms priorityBox
#print axioms priorityBox_iid
#print axioms priorityBox_probability
#print axioms priorityBox_fractional
end SliceCore.TensorTransport.Power.Passive
