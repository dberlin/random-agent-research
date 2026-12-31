module

public import DenseHCRegularFlow

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {R : DGraph V} {D : ℕ}

/-- A hole is indexed by a column. All already matched columns except this
one remain matched, irrespective of who occupies them. -/
def matched (R : DGraph V) (f : Equiv.Perm V) (j : V) := R (f.symm j) j

theorem matching (reg : Regular R D) (pos : 0 < D) : ∃ f : Equiv.Perm V, ∀ i, R i (f i) := by
  let _ : Fintype (Equiv.Perm V) := Fintype.ofInjective (fun f : Equiv.Perm V => (f : V → V))
    (fun _ _ e => Equiv.ext (congrFun e))
  let score := fun f : Equiv.Perm V => (univ.filter (matched R f)).card
  obtain ⟨f,_,best⟩ := exists_max_image univ score ⟨Equiv.refl V,mem_univ _⟩
  refine ⟨f,?_⟩
  intro a
  by_contra bad
  have miss : ¬ matched R f (f a) := by simpa [matched] using bad
  let Good := fun g : Equiv.Perm V => ∀ j, matched R f j → matched R g j
  have optimal : ∀ g, Good g → ∀ j, matched R g j → matched R f j := by
    intro g better j hj
    have sub : univ.filter (matched R f) ⊆ univ.filter (matched R g) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,better i (mem_filter.mp hi).2⟩
    have eq := eq_of_subset_of_card_le sub (best g (mem_univ _))
    exact (mem_filter.mp (eq.symm ▸ (mem_filter.mpr ⟨mem_univ j,hj⟩ : j ∈ univ.filter (matched R g)))).2
  let Open := fun S : Finset V => a ∈ S ∧ ∀ x ∈ S, ∃ g : Equiv.Perm V,
    Good g ∧ g x = f a ∧ ∀ y ∉ S, g y = f y
  have seed : Open {a} := by
    refine ⟨mem_singleton_self _,?_⟩
    intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨f,fun _ e => e,rfl,fun _ _ => rfl⟩
  obtain ⟨S,hs,maximal⟩ := exists_max_image (univ.filter Open) Finset.card
    ⟨{a},mem_filter.mpr ⟨mem_univ _,seed⟩⟩
  have hs' := (mem_filter.mp hs).2
  have closed : ∀ x ∈ S, ∀ j, R x j → j ∈ S.image f ∧ j ≠ f a := by
    intro x hx j e
    obtain ⟨g,hg,eq,fix⟩ := hs'.2 x hx
    have ne : j ≠ f a := by
      intro h
      apply miss (optimal g hg _ _)
      unfold matched
      rw [← eq,g.symm_apply_apply,eq,← h]
      exact e
    refine ⟨?_,ne⟩
    let y := f.symm j
    have fy : f y = j := f.apply_symm_apply _
    suffices y ∈ S from mem_image.mpr ⟨y,this,fy⟩
    by_contra hy
    have gy : g y = j := (fix _ hy).trans fy
    let u := (Equiv.swap x y).trans g
    have gu : Good u := by
      intro k hk
      have kn : k ≠ f a := fun h => miss (h ▸ hk)
      by_cases kj : k = j
      · subst k
        have ux : u x = j := by simp [u,gy]
        unfold matched
        rw [show u.symm j = x from u.symm_apply_eq.mpr ux.symm]
        exact e
      have nx : g.symm k ≠ x := fun h => kn ((g.symm_apply_eq.mp h).trans eq)
      have ny : g.symm k ≠ y := fun h => kj ((g.symm_apply_eq.mp h).trans gy)
      have same : u.symm k = g.symm k := by simp [u,Equiv.swap_apply_of_ne_of_ne nx ny]
      unfold matched
      rw [same]
      exact hg _ hk
    have step : Open (insert y S) := by
      refine ⟨mem_insert_of_mem hs'.1,?_⟩
      intro z hz
      rcases mem_insert.mp hz with h|old
      · subst z
        refine ⟨u,gu,by simp [u,eq],?_⟩
        intro i hi
        have ix : i ≠ x := fun h => hi (h.symm ▸ mem_insert_of_mem hx)
        have iy : i ≠ y := fun h => hi (mem_insert.mpr (Or.inl h))
        exact (congrArg g (Equiv.swap_apply_of_ne_of_ne ix iy)).trans
          (fix i (fun h => hi (mem_insert_of_mem h)))
      · obtain ⟨m,hm,mz,out⟩ := hs'.2 _ old
        exact ⟨m,hm,mz,fun i hi => out _ (fun h => hi (mem_insert_of_mem h))⟩
    have larger := maximal _ (mem_filter.mpr ⟨mem_univ _,step⟩)
    rw [card_insert_of_notMem hy] at larger
    omega
  let T := (S.image f).erase (f a)
  have lower : S.card * D ≤ T.card * D := by
    have row : ∀ i ∈ S, (∑ j ∈ T, ind (R i j)) = D := by
      intro i hi
      rw [sum_subset (subset_univ T) (fun j _ hj => by
        have absent : ¬ R i j := fun e => hj (mem_erase.mpr (And.symm (closed i hi j e)))
        simp [ind,absent]),← size_sum,size_nat,(reg i).1]
    have col : ∀ j, (∑ i ∈ S, ind (R i j)) ≤ (D : ℝ) := by
      intro j
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => ind_nonneg _)).trans ?_
      rw [← size_sum,size_nat,(reg j).2]
    have count : (S.card : ℝ) * D ≤ T.card * (D : ℝ) := by
      calc
        _ = ∑ _i ∈ S, (D : ℝ) := by simp
        _ = ∑ i ∈ S, ∑ j ∈ T, ind (R i j) := sum_congr rfl fun i hi => (row i hi).symm
        _ = ∑ j ∈ T, ∑ i ∈ S, ind (R i j) := sum_comm
        _ ≤ ∑ _j ∈ T, (D : ℝ) := sum_le_sum fun j _ => col j
        _ = _ := by simp
    exact_mod_cast count
  have eq := card_erase_add_one (mem_image_of_mem f hs'.1)
  rw [card_image_of_injective _ f.injective] at eq
  have less : T.card < S.card := by change T.card + 1 = S.card at eq; omega
  exact (not_lt_of_ge lower) (Nat.mul_lt_mul_of_pos_right less pos)

end DenseHC.Factor
