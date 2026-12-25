module

public import TwoListGuardReserve

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Layout
open Classical Finset Rectangular

variable {I J D V F : Type} {X : I → Type} {a b c o : I} [Field F]
  [Fintype I] [∀ i, Fintype (X i)] [Fintype D] (M : Layout X J D a b c o)

include M in
omit [Fintype I] [∀ i, Fintype (X i)] [Fintype D] in
private theorem sector_exists : Nonempty D := by
  rcases M.cover o with e | e | e | ⟨d,_⟩
  · exact (M.ao e.symm).elim
  · exact (M.bo e.symm).elim
  · exact (M.co e.symm).elim
  · exact ⟨d⟩

/-- One prefix subsystem alone has a singleton slot for each first letter.
Thus the second list realizes *every* tensor on the entire grid. -/
theorem second_full (T : (∀ i, X i) → F) : Rectangular.Realizes T (patterns M.second) := by
  obtain ⟨d⟩ := M.sector_exists
  let p := patterns M.second
  let e (v : X a) := Fintype.equivFin M.Slot (.inr ⟨d,.inr (.inl v)⟩)
  have inj : Function.Injective e := by intro v w h; simpa [e] using h
  have parts (v) : (p (e v)).parts = {{a},univ \ {a}} := by
    simp [p,patterns,e,second,Sector.list,single,Cut.pat,Cut.rest]
  let f (v : X a) (B : Finset I) (x : ∀ i, X i) :=
    if B = {a} then (if x a = v then (1:F) else 0) else T (Function.update x a v)
  have diff : ({a} : Finset I) ≠ univ \ {a} := by
    intro eq
    have m : a ∈ univ \ ({a} : Finset I) := eq ▸ mem_singleton_self a
    simp at m
  change Rectangular.Realizes T p
  refine ⟨Function.extend e f 0,?_,fun x => ?_⟩
  · intro k B hb x y same
    by_cases h : ∃ v, e v = k
    · obtain ⟨v,rfl⟩ := h
      rw [inj.extend_apply]
      rw [parts] at hb
      rcases mem_insert.mp hb with rfl | rem
      · simp [f,same a (by simp)]
      obtain rfl := mem_singleton.mp rem
      simp only [f,ite_eq_right diff.symm]
      exact slice_free M.ab T v x y same
    · rw [Function.extend_apply' _ _ _ h]; rfl
  · have eq : T x = ∑ v : X a, (if x a = v then (1:F) else 0) * T (Function.update x a v) := by
      simp [ite_mul]
    rw [eq]
    apply Fintype.sum_of_injective e inj
    · intro k hk
      obtain ⟨B,⟨hb,_⟩,_⟩ := (p k).unique a
      rw [Function.extend_apply' _ _ _ hk]
      exact prod_eq_zero hb rfl
    · intro v
      rw [inj.extend_apply,parts,prod_insert (by simp [diff]),prod_singleton]
      simp only [f,ite_true,ite_eq_right diff.symm]

/-- For the two prescribed lists, retaining the three addressing axes,
baseline, nonkey outputs and a single later tuple suffices for feasibility. -/
theorem feasibility [∀ i, Nonempty (X i)] (j : J) (S : ∀ i, Finset (X i))
    (base : ∀ i, (S i).Nonempty) (ha : ∀ s, s ∈ S a) (hb : ∀ t, t ∈ S b)
    (hc : ∀ w, w ∈ S c) (ho : M.baseline ∈ S o) (labels : ∀ z ∉ Set.range M.key, M.label z ∈ S o) :
    (Rectangular.Realizes (M.data F j) (patterns (pair X M.ab)) ↔
      Rectangular.Realizes (Rect.keep S (M.data F j)) (patterns (pair X M.ab))) ∧
    (Rectangular.Realizes (M.data F j) (patterns M.second) ↔
      Rectangular.Realizes (Rect.keep S (M.data F j)) (patterns M.second)) :=
  ⟨iff_of_false (M.first_impossible j) (M.first_on_box j S base ha hb hc ho labels),
    iff_of_true (M.second_full _) (M.second_full _)⟩

/-- In particular the family of types occurring in the second list itself
has the same exact minimum rank on the small box as on the whole tensor. -/
theorem second_types [Fintype J] [Nonempty J] [Fintype V] [Nonempty I] (W : M.Reserve V)
    (hy : 2 ≤ Fintype.card (X b)) (α : J → F) (nz : ∃ j, α j ≠ 0) :
    let R := Set.range (patterns M.second)
    ∃ hr : R.Nonempty,
      let T := fun x => ∑ j, α j * M.data F j x
      let r := Fintype.card V + (if (∑ j, α j) = 0 then 0 else 1)
      rank hr T = r ∧ rank hr (Rect.keep W.box T) = r := by
  intro R
  have hm (k : M.Slot) : (M.second k).pat ∈ R := by
    exact ⟨Fintype.equivFin _ k,by simp [patterns]⟩
  let t : Except (X b) := ⟨0,by omega⟩
  let y : M.Slot := .inl (.inr t)
  let z : M.Slot := .inr ⟨W.primary,.inr (.inr ())⟩
  refine ⟨⟨_,hm y⟩,W.ranks _ ?_ ⟨_,hm y,?_⟩ ⟨_,hm z,?_⟩ α nz⟩
  · rintro _ ⟨k,rfl⟩
    simp [patterns,Cut.two]
  · simp [y,second,pair,Cut.pat,Cut.rest,single,sdiff_singleton_eq_erase]
  · simp [z,second,Sector.list,Cut.pat,Cut.rest,single,sdiff_singleton_eq_erase]

#check second_full
#print axioms second_full
#check feasibility
#print axioms feasibility
#check second_types
#print axioms second_types
end SliceCore.Block.Joint.TwoList.Layout
