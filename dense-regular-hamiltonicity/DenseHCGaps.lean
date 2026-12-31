module

public import DenseHCFlow

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

/-- Among s+1 disjoint multiplicative gaps at most s can be occupied. -/
theorem empty_gap {T : Type} [Fintype T] (w : T → ℝ) {s : ℕ} (hs : Fintype.card T ≤ s)
    {H A : ℝ} (hh : 1 < H) (ha : 0 < A) :
    ∃ j ≤ s, ∀ x, w x ≤ A * H ^ j ∨ H * (A * H ^ j) ≤ w x := by
  by_contra! hn
  have ex : ∀ i : Fin (s + 1), ∃ x, A * H ^ i.val < w x ∧ w x < H * (A * H ^ i.val) :=
    fun i => hn _ (Nat.le_of_lt_succ i.isLt)
  choose f hf using ex
  have inc : StrictMono (w ∘ f) := by
    intro i j h
    have he : i.val + 1 ≤ j.val := h
    change w (f i) < w (f j)
    calc
      _ < H * (A * H ^ i.val) := (hf i).2
      _ = A * H ^ (i.val + 1) := by rw [pow_succ]; ring
      _ ≤ A * H ^ j.val := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh.le he) ha.le
      _ < _ := (hf j).1
  have inj : Function.Injective f := fun _ _ eq => inc.injective (congrArg w eq)
  have hcard := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at hcard
  omega

variable {I : Type}

/-- Labels are representatives, not a renumbering. Equality records the weak
components of the link relation. The universal property handles cuts in either
orientation. -/
structure Components (E : DGraph I) (g : I → I) : Prop where
  link : ∀ i j, E i j → g i = g j
  least : ∀ P : I → Prop, (∀ i j, E i j → (P i ↔ P j)) →
    ∀ i j, g i = g j → (P i ↔ P j)
  idem : ∀ i, g (g i) = g i

theorem components (E : DGraph I) : ∃ g, Components E g := by
  let rel := fun i j => ∀ P : I → Prop, (∀ a b, E a b → (P a ↔ P b)) → (P i ↔ P j)
  have ex : ∀ i, ∃ j, rel i j := fun i => ⟨i,fun _ _ => Iff.rfl⟩
  let g := fun i => Classical.choose (ex i)
  have spec : ∀ i, rel i (g i) := fun i => Classical.choose_spec (ex i)
  have same : ∀ i j, rel i j → g i = g j := by
    intro i j h
    have eq : rel i = rel j := by
      funext k
      apply propext
      exact ⟨fun hi P e => (h P e).symm.trans (hi P e),
        fun hj P e => (h P e).trans (hj P e)⟩
    let pick : {P : I → Prop // ∃ k, P k} → I := fun P => Classical.choose P.2
    exact congrArg pick (show (⟨rel i,ex i⟩ : {P : I → Prop // ∃ k, P k}) =
      ⟨rel j,ex j⟩ from Subtype.ext eq)
  refine ⟨g, fun i j he => same i j (fun _ h => h i j he), ?_,
    fun i => (same i _ (spec i)).symm⟩
  intro P hp i j h
  exact (spec i P hp).trans (h.symm ▸ (spec j P hp).symm)

namespace Components
variable {E E' : DGraph I} {g q : I → I}

theorem refines (h : Components E g) (h' : Components E' q) (hs : Contains E E') :
    ∀ i, g (q i) = g i := by
  intro i
  have he : ∀ a b, E' a b → (g a = g i ↔ g b = g i) := by
    intro a b e
    rw [h.link _ _ (hs _ _ e)]
  exact (h'.least (fun a => g a = g i) he i (q i) (h'.idem i).symm).mp rfl

theorem split (h : Components E g) (P : I → Prop) {i j : I} (hij : g i = g j)
    (hi : P i) (hj : ¬ P j) : ∃ a b, E a b ∧ g a = g i ∧ ¬ (P a ↔ P b) := by
  by_contra hn
  let Q := fun a => g a = g i ∧ P a
  have stable : ∀ a b, E a b → (Q a ↔ Q b) := by
    intro a b e
    have eq := h.link a b e
    by_cases ha : g a = g i
    · have iff : P a ↔ P b := Classical.byContradiction fun he => hn ⟨a,b,e,ha,he⟩
      exact and_congr (by rw [eq]) iff
    · have hb : g b ≠ g i := fun h' => ha (eq.trans h')
      simp [Q,ha,hb]
  exact hj ((h.least Q stable i j hij).mp ⟨rfl,hi⟩).2

end Components

/-- Split into consecutive batches without constructing a sorted list.
Each nonterminal step removes at least one edge and preserves an empty gap. -/
structure Batch {T : Type} (w : T → ℝ) (H V L U : ℝ) (s : ℕ) : Prop where
  start : H * V ≤ L
  order : L ≤ U
  span : U ≤ L * H ^ s
  lower : ∀ t, V < w t → L ≤ w t
  next : ∀ t, U < w t → H * U ≤ w t
  occurs : ∃ t, w t = U

theorem next_batch {T : Type} [Fintype T] (w : T → ℝ) {s : ℕ} (hs : Fintype.card T ≤ s)
    {H V : ℝ} (hh : 1 < H) (hv : 0 < V) (gap : ∀ t, V < w t → H * V ≤ w t)
    (more : ∃ t, V < w t) : ∃ L U, Batch w H V L U s := by
  let S := univ.filter fun t => V < w t
  obtain ⟨t,ht⟩ := more
  have ne : S.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨l,hl,hmin⟩ := exists_min_image S w ne
  have hvl := (mem_filter.mp hl).2
  obtain ⟨j,hj,hg⟩ := empty_gap w hs hh (hv.trans hvl)
  let R := univ.filter fun t => w t ≤ w l * H ^ j
  have mem : l ∈ R := mem_filter.mpr ⟨mem_univ _,
    le_mul_of_one_le_right (hv.trans hvl).le (one_le_pow₀ hh.le)⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image R w ⟨l,mem⟩
  have le := (mem_filter.mp hu).2
  refine ⟨w l,w u,gap _ hvl,hmax _ mem,le.trans ?_,?_,?_,u,rfl⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh.le hj) (hv.trans hvl).le
  · exact fun i hi => hmin i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  · intro i hi
    rcases hg i with left|right
    · exact ((not_lt_of_ge (hmax i (mem_filter.mpr ⟨mem_univ _,left⟩))) hi).elim
    · exact (mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ H)).trans right

end DenseHC.Factor
