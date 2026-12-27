module

public import RankGraph

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness

variable {I X E F : Type*} [Field F] {i j : I} {l r : E → I}

private def pair (i : I) (x y : X) (k : I) : X := if k = i then x else y

private theorem pair_on {S : Set I} {f g : (I → X) → F}
    (hf : On S f) (hg : On Sᶜ g) (hi : i ∈ S) (hj : j ∉ S)
    (cover : ∀ k, k = i ∨ k = j) :
    Outer (fun x y => f (pair i x y) * g (pair i x y)) 1 := by
  convert Outer.term (fun x => f (pair i x x)) (fun y => g (pair i y y)) using 1
  funext x y
  congr 1
  · apply hf
    intro k hk
    have e := (cover k).resolve_right (fun e => hj (e ▸ hk))
    simp [pair,e]
  · apply hg
    intro k hk
    have ne : k ≠ i := fun e => hk (e.symm ▸ hi)
    simp [pair,ne]

private theorem pair_outer {T : (I → X) → F} {m : ℕ} (cover : ∀ k, k = i ∨ k = j)
    (h : Cost T m) : Outer (fun x y => T (pair i x y)) m := by
  induction h with
  | zero => exact Outer.zero
  | @term S f g hl hr hf hg =>
    by_cases hi : i ∈ S
    · have hj : j ∉ S := by
        obtain ⟨k,hk⟩ := hr
        rcases cover k with rfl | rfl
        · exact (hk hi).elim
        · exact hk
      exact pair_on hf hg hi hj cover
    · have hj : j ∈ S := by
        obtain ⟨k,hk⟩ := hl
        rcases cover k with rfl | rfl
        · exact (hi hk).elim
        · exact hk
      have hff : On (Sᶜ)ᶜ f := by simpa using hf
      simpa only [mul_comm] using pair_on hg hff hi (fun h => h hj) cover
  | add _ _ ih ig => exact ih.add ig
  | mono _ le ih => exact ih.mono le

private theorem unpair_cost {M : X → X → F} {m : ℕ} (hne : i ≠ j) (h : Outer M m) :
    Cost (fun x : I → X => M (x i) (x j)) m := by
  induction h with
  | zero => exact Cost.zero
  | term f g =>
    refine Cost.term (S := {i}) (f := fun x => f (x i)) (g := fun x => g (x j))
      ⟨i,rfl⟩ ⟨j,hne.symm⟩ ?_ ?_
    · intro x y he; exact congrArg f (he i rfl)
    · intro x y he; exact congrArg g (he j hne.symm)
  | add _ _ ih ig => exact ih.add ig
  | mono _ le ih => exact ih.mono le

/-- Factor three for two axes. Multiple edges, either ordering of the endpoints,
loops and the edgeless graph are all allowed. -/
theorem two_roles {T : (I → X) → F} {n : ℕ} (hne : i ≠ j)
    (cover : ∀ k, k = i ∨ k = j) (h : BoxBound l r T n) : Completes l r T (3*n) := by
  cases isEmpty_or_nonempty E with
  | inl hE => exact h.noEdges.mono (by omega)
  | inr hE =>
    by_cases hl : ∃ e, l e = r e
    · obtain ⟨e,he⟩ := hl
      exact ⟨0,Cost.zero.mono (Nat.zero_le _),fun x hx => (hx e (congrArg x he)).elim⟩
    have orient (e : E) : (l e = i ∧ r e = j) ∨ (l e = j ∧ r e = i) := by
      rcases cover (l e) with hi | hj
      · exact Or.inl ⟨hi,(cover _).resolve_left (fun he => hl ⟨e,hi.trans he.symm⟩)⟩
      · exact Or.inr ⟨hj,(cover _).resolve_right (fun he => hl ⟨e,hj.trans he.symm⟩)⟩
    let M (x y : X) := T (pair i x y)
    have bound : ∀ U ⊆ Set.univ, ∀ V ⊆ Set.univ, Disjoint U V → Rectangle M U V n := by
      intro U _ V _ hd
      let A (k : I) := if k = i then U else V
      have ha : Admissible l r A := by
        intro e
        rcases orient e with ⟨hi,hj⟩ | ⟨hj,hi⟩
        · simpa [A,hi,hj,hne.symm] using hd
        · simpa [A,hi,hj,hne.symm] using hd.symm
      obtain ⟨W,hw,eq⟩ := h A ha
      refine ⟨_,pair_outer cover hw,?_⟩
      intro x hx y hy
      apply eq
      intro k
      by_cases hk : k = i <;> simp [A,pair,hk,hx,hy]
    obtain ⟨N,hn,eq⟩ := matrixCompletion M _ _ n bound
    refine ⟨_,unpair_cost hne hn,?_⟩
    intro x hx
    obtain ⟨e⟩ := hE
    have hxy : x i ≠ x j := by
      rcases orient e with ⟨hi,hj⟩ | ⟨hj,hi⟩
      · simpa only [hi,hj] using hx e
      · simpa only [hi,hj] using (hx e).symm
    rw [eq _ (Set.mem_univ _) _ (Set.mem_univ _) hxy]
    apply congrArg T
    funext k
    rcases cover k with hk | hk <;> simp [pair,hk,hne.symm]

theorem matrix_comparison [Fintype X] [Fintype I] [Nontrivial I]
    (hd : Fintype.card I = 2) (l r : E → I) (T : (I → X) → F) :
    disjoint l r T ≤ essential l r T ∧ essential l r T ≤ 3 * disjoint l r T := by
  let e := Fintype.equivFinOfCardEq hd
  let i := e.symm 0
  let j := e.symm 1
  have h : i ≠ j := e.symm.injective.ne (by decide)
  have cover (k : I) : k = i ∨ k = j := by
    have hk : e k = 0 ∨ e k = 1 := by omega
    simpa [i,j] using hk.imp (congrArg e.symm) (congrArg e.symm)
  exact ⟨disjoint_le_essential _ _ _,(two_roles h cover (disjoint_spec l r T)).bound⟩

end PartitionRank
end
