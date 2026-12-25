module

public import MatchTransform
public import MatchSlices
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset

variable {r t b : ℕ} {U G D J F : Type} [Field F] (P : Design r t U G D)
  {R : Set (Pattern (Option (Fin r)))} [Fintype U] [Fintype G] [Fintype D] [Fintype J]

theorem exact_rank (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : P.Priced b) (hm : P.marked.Nonempty)
    {w : J → F} (hw : w ≠ 0) : rank hR (P.weighted hr w) = b + fee r t D :=
  le_antisymm (P.weighted_upper hR cuts hr ht hp w hm) (P.weighted_lower hR proper hr ht hp hm hw)

theorem data_rank (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : P.Priced b) (hm : P.marked.Nonempty)
    (F : Type) [Field F] (j : J) : rank hR (P.data F hr j) = b + fee r t D :=
  P.exact_rank hR proper cuts hr ht hp hm (Function.ne_iff.mpr ⟨j,by simp [basis]⟩)

def mark (j : J) (z : G) : J × Label r t G D := (j,.inl z)

/-- The singled-out row has just one point. All other output groups
vanish in this basis table, so erasing the whole label costs only this row. -/
theorem critical (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : P.Priced b) (F : Type) [Field F] (j : J)
    {z : G} (hz : z ∈ P.marked) :
    let T := P.omitRow hr (basis F j) z
    rank hR T + 1 = rank hR (P.data F hr j) ∧
      ∃ f : Point r t U G D J → F,
        (∀ x y, (∀ i, i ≠ none → x i = y i) → f x = f y) ∧
        ∀ x, P.data F hr j x = T x + (if out x = mark j z then 1 else 0) * f x := by
  intro T
  let f (x : Point r t U G D J) := P.cell F hr (.inl z) (arg x)
  have dep : ∀ x y, (∀ i, i ≠ none → x i = y i) → f x = f y := by
    intro x y h
    exact congrArg (P.cell F hr (.inl z)) (funext fun i => h (some i) (by simp))
  have eq (x) : P.data F hr j x = T x + (if out x = mark j z then 1 else 0) * f x := by
    have iff : out x = mark j z ↔ (out x).1 = j ∧ (out x).2 = .inl z := Prod.ext_iff
    by_cases e : (out x).2 = .inl z <;> simp [data,T,omitRow,weighted,basis,e,iff,f]
  refine ⟨le_antisymm ?_ ?_,f,dep,eq⟩
  · rw [P.data_rank hR proper cuts hr ht hp ⟨z,hz⟩ F j]
    exact P.omit_bound hR cuts hr ht hp _ hz
  · apply rank_le hR
    rw [funext eq]
    exact (ranked hR T).add (admits_slice (X := Alphabet r t U G D J) none (cuts none)
      (fun u : J × Label r t G D => if u = mark j z then (1 : F) else 0) f dep)

def ContainsMinima (hR : R.Nonempty) (hr : 3 ≤ r) (W : Submodule F (J × Label r t G D → F)) :=
  ∀ (j : J) (a : J × Label r t G D → F) (f T : Point r t U G D J → F),
    (∀ x y, (∀ i, i ≠ none → x i = y i) → f x = f y) →
    (∀ x, P.data F hr j x = T x + a (out x) * f x) →
    rank hR T + 1 = rank hR (P.data F hr j) → a ∈ W

def label (p : J × P.marked) : J × Label r t G D := mark p.1 p.2.val

omit [Fintype U] [Fintype G] [Fintype D] [Fintype J] in
theorem label_inj : Function.Injective (P.label (J := J)) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ h
  exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Sum.inl.inj (Prod.mk.inj h).2))

theorem dimension (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : P.Priced b)
    (W : Submodule F (J × Label r t G D → F)) (h : P.ContainsMinima hR hr W) :
    Fintype.card J * #P.marked ≤ Module.finrank F W := by
  let a (p : J × P.marked) (u : J × Label r t G D) : F := if u = P.label p then 1 else 0
  have mem (p : J × P.marked) : a p ∈ W := by
    obtain ⟨len,f,dep,eq⟩ := P.critical hR proper cuts hr ht hp F p.1 p.2.property
    exact h p.1 _ f _ dep eq len
  let v := fun p => (⟨a p,mem p⟩ : W)
  have li : LinearIndependent F v := by
    apply linearIndependent_iff'.mpr
    intro S c eq z hz
    have ev := congrArg (fun w : W => (w : J × Label r t G D → F) (P.label z)) eq
    simpa [v,a,sum_apply,P.label_inj.eq_iff,hz] using ev
  simpa only [Fintype.card_prod,Fintype.card_coe] using li.fintype_card_le_finrank

theorem output_count (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card) (cuts : HasCuts R)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : P.Priced b) (F : Type) [Field F]
    (S : ∀ i, Finset (Alphabet r t U G D J i))
    (keep : ∀ j, rank hR (P.data F hr j) ≤ rank hR (Rect.keep S (P.data F hr j))) :
    Fintype.card J * #P.marked ≤ (S none).card := by
  have sub : univ.image (P.label (J := J)) ⊆ S none := by
    intro u hu
    obtain ⟨⟨j,z⟩,_,rfl⟩ := mem_image.mp hu
    by_contra missing
    obtain ⟨len,f,_,eq⟩ := P.critical hR proper cuts hr ht hp F j z.property
    let T := P.omitRow hr (basis F j) z.val
    have he : Rect.keep S (P.data F hr j) = Rect.keep S T := by
      funext x
      unfold Rect.keep
      split
      · rename_i hx
        have ne : out x ≠ mark j z.val := by
          intro e
          apply missing
          change mark j z.val ∈ S none
          rw [← e]
          exact hx none
        rw [eq x,ite_eq_right ne,zero_mul,add_zero]
      · rfl
    obtain ⟨p,ok,real⟩ := ranked hR T
    have le := keep j
    rw [he] at le
    exact (Nat.not_succ_le_self _) (len.le.trans (le.trans (rank_le hR ⟨p,ok,real.masked S⟩)))
  have bound := card_le_card sub
  rw [card_image_of_injective _ P.label_inj,card_univ,Fintype.card_prod,Fintype.card_coe] at bound
  exact bound

#check exact_rank
#print axioms exact_rank
#check critical
#print axioms critical
#check dimension
#print axioms dimension
#check output_count
#print axioms output_count
end SliceCore.Block.Rectangular.MonomialCover.Design
