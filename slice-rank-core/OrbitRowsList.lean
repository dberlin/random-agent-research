module

public import OrbitRowsTransport
public import Essential

@[expose] public section
noncomputable section
namespace SliceCore.Block.OrbitRows
open Classical Finset Joint.TwoList

variable {I K O F : Type} {X : I → Type} [Field F] [Fintype I] [Fintype K]

private theorem pair_iff (c : K → Cut I) (T : Point X → F) :
    Rectangular.Realizes T (patterns c) ↔ ∃ g u, Fixed c g ∧ Free c u ∧ T = eval g u := by
  constructor
  · rintro ⟨f,hf,eq⟩
    obtain ⟨dg,du,h⟩ := decode (c := c) (f := f) hf
    exact ⟨_,_,dg,du,funext fun x => (eq x).trans (h x)⟩
  · rintro ⟨g,u,dg,du,rfl⟩
    let e := (Fintype.equivFin K).symm
    refine ⟨fun k B => if B = (c (e k)).fixed then g (e k) else u (e k),?_,fun x => ?_⟩
    · intro k B hb
      change B ∈ ({(c (e k)).fixed,(c (e k)).rest} : Finset (Finset I)) at hb
      change Dep B (if B = (c (e k)).fixed then g (e k) else u (e k))
      rcases mem_insert.mp hb with rfl | h
      · rw [ite_eq_left rfl]; exact dg _
      · rw [mem_singleton.mp h,ite_eq_right (c (e k)).diff.symm]; exact du _
    · symm
      refine Fintype.sum_equiv e _ _ fun k => ?_
      simp [e,patterns,Cut.pat,Cut.diff,Ne.symm (Cut.diff _)]

/-- `none` is the output axis; it is never in a fixed block. -/
abbrev axes (O : Type) (X : I → Type) : Option I → Type
  | none => O
  | some i => X i

def point (o : O) (x : Point X) : Point (axes O X)
  | none => o
  | some i => x i

def table (R : O → Point X → F) (x : Point (axes O X)) := R (x none) (fun i => x (some i))

variable {D : K → Finset I} (ne : ∀ k, (D k).Nonempty)

def cut (ne : ∀ k, (D k).Nonempty) (k : K) : Cut (Option I) :=
  ⟨(D k).image some,(ne k).image _,none,by simp⟩

omit [Fintype I] [Fintype K] in
private theorem fixed_some (k : K) (i : I) : some i ∈ (cut ne k).fixed ↔ i ∈ D k := by
  simp [cut]

omit [Fintype K] in
private theorem free_some (k : K) (i : I) : some i ∈ (cut ne k).rest ↔ i ∈ univ \ D k := by
  simp [Cut.rest,fixed_some]

/-- Genuine ordered bipartitions are equivalent to shared generators and
independent row multipliers. No support is assumed to be proper on the inputs. -/
theorem realizes_iff (R : O → Point X → F) :
    Rectangular.Realizes (table R) (patterns (cut ne)) ↔
    ∃ g, Supported D g ∧ ∀ o, R o ∈ generated D g := by
  rw [pair_iff]
  constructor
  · rintro ⟨g,u,dg,du,eq⟩
    cases isEmpty_or_nonempty O with
    | inl h => exact ⟨0,fun _ _ _ _ => rfl,fun o => isEmptyElim o⟩
    | inr h =>
      obtain ⟨o₀⟩ := h
      refine ⟨fun k x => g k (point o₀ x),?_,fun o => ⟨fun k x => u k (point o x),?_,?_⟩⟩
      · intro k x y h
        apply dg k
        rintro (_ | i) hi
        · simp [cut] at hi
        · exact h i ((fixed_some ne k i).mp hi)
      · intro k x y h
        apply du k
        rintro (_ | i) hi
        · rfl
        · exact h i ((free_some ne k i).mp hi)
      · funext x
        refine (congrFun eq (point o x)).trans (sum_congr rfl fun k _ => ?_)
        refine congrArg (· * u k (point o x)) (dg k _ _ ?_)
        rintro (_ | i) hi
        · simp [cut] at hi
        · rfl
  · rintro ⟨g,dg,mem⟩
    have rep (o : O) : ∃ u, Supported (fun k => univ \ D k) u ∧ R o = eval g u := mem o
    choose u du eq using rep
    refine ⟨fun k x => g k (fun i => x (some i)),
      fun k x => u (x none) k (fun i => x (some i)),?_,?_,?_⟩
    · exact fun k x y h => dg k _ _ fun i hi => h _ ((fixed_some ne k i).mpr hi)
    · intro k x y h
      dsimp only
      rw [h none (by simp [Cut.rest,cut])]
      exact du _ k _ _ fun i hi => h _ ((free_some ne k i).mpr hi)
    · funext x
      exact congrFun (eq (x none)) _

variable [∀ i, Fintype (X i)] {q : ℕ} {g : K → Point X → F}
  {φ : Module.Dual F (Point X → F)}

/-- The same ordered list fails on every member of the disjoint-copy family.
Every coordinate indicator is essential, and any further box restriction
omitting its position realizes that list on the corresponding member. -/
theorem all_indicators (J : Type) [Fintype J] (len : Fintype.card K < q)
    (hg : Supported D g) (eq : generated D g = LinearMap.ker φ)
    (proper : ∀ u : K → Point X → F, Supported D u → generated D u ≠ ⊤) :
    ∃ T : J → Point (axes (J × Point X) X) → F,
      (∀ j, ¬ Rectangular.Realizes (T j) (patterns (cut ne))) ∧
      ∀ o : J × Point X, Rectangular.Essential T none q (fun a => if a = o then 1 else 0) ∧
        ∀ S : ∀ a, Finset (axes (J × Point X) X a), o ∉ S none →
          Rectangular.Realizes (Rect.keep S (T o.1)) (patterns (cut ne)) := by
  obtain ⟨R,G,fail,omitRow⟩ := omission_rows hg eq proper
  let U (j : J) (a : J × Point X) := if a.1 = j then R a.2 else 0
  let T (j : J) := table (U j)
  have bad (j : J) : ¬ Rectangular.Realizes (T j) (patterns (cut ne)) := by
    intro h
    obtain ⟨u,du,hu⟩ := (realizes_iff ne (U j)).mp h
    exact fail u du fun i => by simpa [U] using hu (j,i)
  refine ⟨T,bad,?_⟩
  rintro ⟨j,i⟩
  let c : J → F := fun a => if a = j then 1 else 0
  have mix : (fun p => ∑ a, c a * T a p) = T j := by funext p; simp [c,ite_mul]
  let V (a : J × Point X) := U j a - (if a = (j,i) then (1 : F) else 0) • R i
  have rep : Rectangular.Realizes (table V) (patterns (cut ne)) := by
    apply (realizes_iff ne V).mpr
    refine ⟨G i,(omitRow i).1,?_⟩
    rintro ⟨a,b⟩
    by_cases h : a = j
    · subst a
      by_cases same : i = b
      · subst b; simp [V,U]
      · simpa [V,U,Ne.symm same] using ((omitRow i).2 b).mpr same
    · simp [V,U,h]
  constructor
  · refine ⟨c,_,len,patterns (cut ne),fun p => R i (fun a => p (some a)),?_,?_,?_⟩
    · intro p r same
      exact congrArg (R i) (funext fun a => same (some a) (by simp))
    · have h (p) : (∑ a, c a * T a p) = T j p := congrFun mix p
      simp only [h]
      exact rep
    · rw [mix]; exact bad j
  · intro S missing
    have equal : Rect.keep S (T j) = Rect.keep S (table V) := by
      funext p
      unfold Rect.keep
      split
      · rename_i keep
        have diff : p none ≠ (j,i) := fun e => missing (e ▸ keep none)
        simp [T,table,V,diff]
      · rfl
    rw [equal]
    exact rep.masked S

/-- Theorem 15, from a single hyperplane and universal non-spanning to
both lower bounds. Even preserving feasibility of this one prescribed
list over the ground field forces the entire output side. -/
theorem obstruction (J : Type) [Fintype J] (len : Fintype.card K < q)
    (hg : Supported D g) (eq : generated D g = LinearMap.ker φ)
    (proper : ∀ u : K → Point X → F, Supported D u → generated D u ≠ ⊤) :
    ∃ T : J → Point (axes (J × Point X) X) → F,
      (∀ j, ¬ Rectangular.Realizes (T j) (patterns (cut ne))) ∧
      (∀ S, (∀ j, ¬ Rectangular.Realizes (Rect.keep S (T j)) (patterns (cut ne))) →
        (S none).card = Fintype.card J * ∏ i, Fintype.card (X i)) ∧
      (∀ S, Rectangular.Stable T q S → (S none).card = Fintype.card J * ∏ i, Fintype.card (X i)) ∧
      Module.finrank F (Submodule.span F {f | Rectangular.Essential T none q f}) =
        Fintype.card J * ∏ i, Fintype.card (X i) := by
  obtain ⟨T,fail,ess⟩ := all_indicators ne J len hg eq proper
  have size : Fintype.card (J × Point X) = Fintype.card J * ∏ i, Fintype.card (X i) := by
    rw [Fintype.card_prod]
    exact congrArg (Fintype.card J * ·) (Fintype.card_pi (α := X))
  have full (S : ∀ a, Finset (axes (J × Point X) X a))
      (bad : ∀ j, ¬ Rectangular.Realizes (Rect.keep S (T j)) (patterns (cut ne))) :
      (S none).card = Fintype.card J * ∏ i, Fintype.card (X i) := by
    have top : (S none : Finset (J × Point X)) = univ := by
      apply eq_univ_of_forall
      intro o
      by_contra missing
      exact bad o.1 ((ess o).2 S missing)
    exact (congrArg Finset.card top).trans (card_univ.trans size)
  refine ⟨T,fail,full,fun S stable => full S ?_,?_⟩
  · intro j h
    let c : J → F := fun a => if a = j then 1 else 0
    have back := stable F (RingHom.id F) c _ len (patterns (cut ne))
    have mix : (fun x => ∑ a, c a * RingHom.id F (T a x)) = T j := by
      funext x; simp [c,ite_mul]
    rw [mix] at back
    exact fail j (back.mpr h)
  · have top : Submodule.span F {f | Rectangular.Essential T none q f} =
        (⊤ : Submodule F (J × Point X → F)) := by
      apply top_unique
      rw [← (Pi.basisFun F (J × Point X)).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨o,rfl⟩
      apply Submodule.subset_span
      have e : Pi.basisFun F (J × Point X) o = (fun a => if a = o then (1 : F) else 0) := by
        funext a; simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]
      rw [e]
      exact (ess o).1
    rw [top,finrank_top,Module.finrank_pi]
    exact size

#check realizes_iff
#print axioms realizes_iff
#check all_indicators
#print axioms all_indicators
#check obstruction
#print axioms obstruction
end SliceCore.Block.OrbitRows
