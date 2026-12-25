module

public import GridTest

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset

variable {n t q : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin 4)) (Fin n) K t} {e : Positions 4 n ≃ J}
  {f : Table (Fin 4) (Fin n) K}

private theorem add_bound (f g : Table (Fin 4) (Fin n) K) (S : Finset (Fin 4)) :
    (fullCut (f + g) S).rank ≤ (fullCut f S).rank + (fullCut g S).rank := by
  let A := fullCut f S
  let B := fullCut g S
  have eq : (fullCut (f + g) S).mulVecLin = A.mulVecLin + B.mulVecLin :=
    LinearMap.ext (Matrix.add_mulVec A B)
  unfold Matrix.rank
  rw [eq]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private def cross (f : Table (Fin 4) (Fin n) K) (q : ℕ) (c d : Fin 4) :
    Table (Fin 4) (Fin n) K := fun p => if q ≤ (p c).val ∧ q ≤ (p d).val then f p else 0

private theorem cross_rank (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) (kill : KillsProper G f)
    (supp : ∀ x, f x ≠ 0 → x ∈ pivots G e) (σ : Equiv.Perm (Fin 4)) :
    (fullCut (cross f q (σ 2) (σ 3)) {σ 0,σ 3}).rank ≤ 2 * (8*q*q + q) := by
  let τ := ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)).trans σ
  have t0 : τ 0 = σ 1 := by simp [τ,Equiv.swap_apply_def]
  have t2 : τ 2 = σ 3 := by simp [τ,Equiv.swap_apply_def]
  have t3 : τ 3 = σ 2 := by simp [τ,Equiv.swap_apply_def]
  have comp : ({σ 0,σ 3} : Finset (Fin 4))ᶜ = {τ 0,τ 3} := by
    ext a
    obtain ⟨i,rfl⟩ := σ.surjective a
    rw [t0,t3]
    simp only [mem_compl,mem_insert,mem_singleton,Equiv.apply_eq_iff_eq]
    fin_cases i <;> decide
  have split : cross f q (σ 2) (σ 3) = region σ q (· ≤ ·) f + region τ q (· < ·) f := by
    funext p
    simp only [cross,region,Pi.add_apply,t2,t3,Fin.le_def,Fin.lt_def]
    split_ifs <;> first | omega | simp only [zero_add,add_zero]
  rw [split,two_mul]
  apply (add_bound _ _ _).trans
  apply Nat.add_le_add (oriented_rank hq size fixed down kill supp σ _ (fun _ _ h => h))
  rw [← fullCut_compl,comp]
  exact oriented_rank hq size fixed down kill supp τ _ (fun _ _ h => h.le)

private theorem low_rank (A : Matrix (Fin n × Fin n) (Fin n × Fin n) K)
    (low : ∀ x, ∀ y, A x y ≠ 0 → x.1.val < q ∧ x.2.val < q) : A.rank ≤ q*q := by
  let S := univ.filter fun x : Fin n × Fin n => x.1.val < q ∧ x.2.val < q
  have small : S.card ≤ ((range q) ×ˢ (range q)).card := by
    apply card_le_card_of_injOn (fun x => (x.1.val,x.2.val))
    · intro x hx
      exact mem_product.mpr ⟨mem_range.mpr (mem_filter.mp hx).2.1,
        mem_range.mpr (mem_filter.mp hx).2.2⟩
    · exact fun _ _ _ _ eq => Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  refine (A.rank_le_card_of_support_subset S ?_).trans (by simpa using small)
  rw [Function.support_subset_iff']
  intro x hx
  funext y
  by_contra ne
  exact hx (mem_filter.mpr ⟨mem_univ _,low x y ne⟩)

private theorem two_low (σ : Equiv.Perm (Fin 4)) (q : ℕ)
    (low : ∀ x, f x ≠ 0 → ((x (σ 0)).val < q ∧ (x (σ 3)).val < q) ∨
      ((x (σ 1)).val < q ∧ (x (σ 2)).val < q)) :
    (fullCut f {σ 0,σ 3}).rank ≤ 2*q*q := by
  let g := fun x : Positions 4 n => if (x (σ 0)).val < q ∧ (x (σ 3)).val < q then f x else 0
  let k := fun x : Positions 4 n => if (x (σ 0)).val < q ∧ (x (σ 3)).val < q then 0 else f x
  have eq : f = g + k := by funext x; simp only [Pi.add_apply,g,k]; split <;> simp
  rw [eq,mul_assoc,two_mul]
  refine (add_bound _ _ _).trans (Nat.add_le_add ((full_le σ _).trans ?_) ((full_le σ _).trans ?_))
  · apply low_rank
    intro x y ne
    simp [flatten,g] at ne
    exact ⟨ne.1,ne.2.1⟩
  · rw [← Matrix.rank_transpose]
    apply low_rank
    intro x y ne
    simp only [Matrix.transpose_apply,flatten,Matrix.of_apply,k,pt_at] at ne
    split at ne
    · exact (ne rfl).elim
    have h := low _ ne
    simp only [pt_at] at h
    exact h.resolve_left (by assumption)

private theorem ordered_pair (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) (kill : KillsProper G f)
    (supp : ∀ x, f x ≠ 0 → x ∈ pivots G e) (σ : Equiv.Perm (Fin 4)) :
    (fullCut f {σ 0,σ 3}).rank ≤ 2*q*q + 8*(8*q*q + q) := by
  let S : Finset (Fin 4) := {σ 0,σ 3}
  let τ := (Equiv.swap (0 : Fin 4) 3).trans σ
  let ρ := (Equiv.swap (1 : Fin 4) 2).trans σ
  let ν := (Equiv.swap (1 : Fin 4) 2).trans τ
  let C (i j : Fin 4) := cross f q (σ i) (σ j)
  let H := (C 2 3 + C 2 0) + (C 1 3 + C 1 0)
  have bound : (fullCut H S).rank ≤ 8*(8*q*q + q) := by
    let r := 2*(8*q*q + q)
    have b (p) := cross_rank hq size fixed down kill supp p
    have b1 : (fullCut (C 2 0) S).rank ≤ r := by
      simpa [τ,Equiv.swap_apply_def,C,S,Finset.pair_comm] using b τ
    have b2 : (fullCut (C 1 3) S).rank ≤ r := by
      simpa [ρ,Equiv.swap_apply_def,C,S] using b ρ
    have b3 : (fullCut (C 1 0) S).rank ≤ r := by
      simpa [ν,τ,Equiv.swap_apply_def,C,S,Finset.pair_comm] using b ν
    have h1 := (add_bound (C 2 3) (C 2 0) S).trans (Nat.add_le_add (b σ) b1)
    have h2 := (add_bound (C 1 3) (C 1 0) S).trans (Nat.add_le_add b2 b3)
    exact ((add_bound _ _ S).trans (Nat.add_le_add h1 h2)).trans (by unfold r; omega)
  have rest : (fullCut (f - H) S).rank ≤ 2*q*q := by
    apply two_low σ
    intro p ne
    have nz : f p ≠ 0 := by
      intro z
      exact ne (by simp [H,C,cross,z])
    have low (s : Equiv.Perm (Fin 4)) (a : q ≤ (p (s 2)).val) (b : q ≤ (p (s 3)).val) :
        (p (s 0)).val < q ∧ (p (s 1)).val < q :=
      low_pair size fixed down a b (by rw [pt_read]; exact supp p nz)
    have l1 := low σ
    have l2 := low τ
    have l3 := low ρ
    have l4 := low ν
    simp [ν,τ,ρ,Equiv.swap_apply_def] at l2 l3 l4
    by_contra outside
    apply ne
    simp only [Pi.sub_apply,H,Pi.add_apply,C,cross]
    split_ifs <;> first | omega | simp only [zero_add,add_zero,sub_self]
  have eq : f = f - H + H := (sub_add_cancel f H).symm
  conv_lhs => rw [eq]
  exact (add_bound _ _ S).trans (Nat.add_le_add rest bound)

/-- All pair cuts of the very same functional. Summing the two low sides
and the eight ordered high regions incurs no alphabet-dependent factor. -/
theorem pair_rank (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) (kill : KillsProper G f)
    (supp : ∀ x, f x ≠ 0 → x ∈ pivots G e) (S : Finset (Fin 4)) (card : S.card = 2) :
    (fullCut f S).rank ≤ 74*q*q := by
  have co : Sᶜ.card = 2 := by rw [card_compl,card,Fintype.card_fin]
  obtain ⟨a,d,_,ad⟩ := card_eq_two.mp card
  obtain ⟨b,c,_,bc⟩ := card_eq_two.mp co
  let p : Fin 4 → Fin 4 := ![a,b,c,d]
  have onto : Function.Surjective p := by
    intro x
    by_cases hx : x ∈ S
    · rw [ad,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
    · have hn := mem_compl.mpr hx
      rw [bc,mem_insert,mem_singleton] at hn
      rcases hn with rfl | rfl
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  let σ := Equiv.ofBijective p (Finite.surjective_iff_bijective.mp onto)
  rw [ad]
  apply (ordered_pair hq size fixed down kill supp σ).trans
  have := Nat.le_mul_of_pos_right q hq
  simp only [mul_assoc]
  omega

#check pair_rank
#print axioms pair_rank
end SliceCore.Block.Joint.GridTest
