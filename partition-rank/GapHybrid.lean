module

public import GapRect

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {F : Type*} [Field F] {D G H : Type} [Fintype D] [Fintype G]
    [DecidableEq D] [DecidableEq G]

def agree (L : Finset D) (x y : D → G) := L.filter (fun j => x j = y j)

omit [Fintype D] [Fintype G] [DecidableEq D] in
theorem agree_symm (L : Finset D) (x y : D → G) : agree L x y = agree L y x := by
  ext; simp [agree,eq_comm]

private def delta (x y : G) : F := if x = y then 1 else 0

private def piece (χ : (D → G) → F) (S : Finset D) (x w : D → G) :=
  ∑ z : D → G, χ z * ((∏ j ∈ S, (delta (w j) (z j) - delta (x j) (z j))) *
    ∏ j ∈ univ \ S, delta (x j) (z j))

private theorem interpolate (χ : (D → G) → F) (x : D → G) :
    ∑ z : D → G, χ z * (∏ j, delta (x j) (z j)) = χ x := by
  rw [sum_eq_single x]
  · simp [delta]
  · intro y _ ne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm ne)
    rw [prod_eq_zero (mem_univ j) (by simp [delta,hj]),mul_zero]
  · simp

private theorem expansion (χ : (D → G) → F) (x w : D → G) :
    ∑ S ∈ (univ : Finset D).powerset.erase ∅, piece χ S x w = χ w - χ x := by
  have he : piece χ ∅ x w = χ x := by simpa [piece] using interpolate χ x
  rw [← he,sum_erase_eq_sub (mem_powerset.mpr (empty_subset _))]
  congr 1
  unfold piece
  rw [sum_comm,← interpolate χ w]
  apply sum_congr rfl; intro z _
  rw [← mul_sum,← Finset.prod_add]
  simp only [sub_add_cancel]

private theorem piece_rect [Fintype H] (χ : (D → G) → F) (S : Finset D)
    (pick : G → H) (put : H → G → G) (h : ∀ x, put (pick x) x = x) :
    Rect (fun x y : D → G => ∀ j ∈ S, x j ≠ y j)
      (fun x y => piece χ S x (fun j => put (pick (y j)) (x j)))
      ((Fintype.card H : ℝ)^S.card) := by
  let val (r : S → H) (x : D → G) := piece χ S x
    (fun j => if hj : j ∈ S then put (r ⟨j,hj⟩) (x j) else x j)
  have aux := Rect.rows (P := fun y x : D → G => ∀ j ∈ S, x j ≠ y j)
    (fun y j => y j.val |> pick) val (by
      intro y x ne j hj eq
      apply ne
      unfold val piece
      apply sum_eq_zero; intro z _
      rw [prod_eq_zero hj (by simp [hj,eq,h]),zero_mul,mul_zero])
  refine (aux.flip.mono (by simp)).cong ?_
  intro x y
  unfold val piece
  apply sum_congr rfl; intro z _
  congr 2
  apply prod_congr rfl; intro j hj; simp [hj]

variable [Fintype H] [DecidableEq H]

/-- The cut is arbitrary on whole words; the two expansions have the same hybrid word. -/
theorem hybrid (f : ℕ → F) (P : ℕ → Prop) (cost : ℕ → ℝ)
    (localCost : ∀ L : Finset D, L ≠ univ →
      Rect (fun x y : D → H × H => P (agree L x y).card)
        (fun x y => f (agree L x y).card) (cost L.card))
    (X Y : Set (D → H × H)) (hd : Disjoint X Y) :
    ∃ g, Rect (fun x y : D → H × H => P (agree univ x y).card) g
      (2 * ∑ S ∈ (univ : Finset D).powerset.erase ∅,
        (Fintype.card H : ℝ)^S.card * cost (univ \ S).card) ∧
      ∀ x ∈ X, ∀ y ∈ Y, g x y = f (agree univ x y).card := by
  let χ : (D → H × H) → F := fun x => if x ∈ X then 1 else 0
  let w (x y : D → H × H) (j : D) := ((y j).1,(x j).2)
  let T := (univ : Finset D).powerset.erase ∅
  let p := fun x y : D → H × H => P (agree univ x y).card
  let c (S : Finset D) := (Fintype.card H : ℝ)^S.card * cost (univ \ S).card
  let h (x y : D → H × H) := f (agree univ x y).card
  have combine (S : Finset D) (hs : S ∈ T) (a : (D → H × H) → (D → H × H) → F)
      (ha : Rect (fun x y => ∀ j ∈ S, x j ≠ y j) a ((Fintype.card H : ℝ)^S.card)) :
      Rect p (fun x y => a x y * h x y) (c S) := by
    have ne : univ \ S ≠ (univ : Finset D) := by
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
      intro eq
      exact (mem_sdiff.mp (eq.symm ▸ (mem_univ j) : j ∈ univ \ S)).2 hj
    have eq (x y : D → H × H) (hh : ∀ j ∈ S, x j ≠ y j) :
        agree (univ \ S) x y = agree univ x y := by
      ext j; simp only [agree,mem_filter,mem_sdiff,mem_univ,true_and]
      exact and_iff_right_of_imp fun e hj => hh j hj e
    refine (ha.mul (localCost _ ne) (R := p) (fun x y hx hy => by rwa [eq x y hx] at hy)).cong ?_
    intro x y
    by_cases hz : a x y = 0
    · simp [hz]
    · rw [eq x y (ha.support x y hz)]
  have left := Rect.sum T (fun S x y => piece χ S x (w x y) * h x y) c (fun S hs =>
    combine S hs _ (piece_rect χ S Prod.fst (fun v z => (v,z.2)) (fun _ => rfl)))
  have right := Rect.sum T (fun S x y => piece χ S y (w x y) * h x y) c (fun S hs =>
    combine S hs _ ((piece_rect χ S Prod.snd (fun v z => (z.1,v)) (fun _ => rfl)).flip.weaken
      (fun _ _ hh j hj => (hh j hj).symm)))
  rw [two_mul]
  refine ⟨_,right.add (left.scale (-1)),?_⟩
  intro x hx y hy
  have hy' := hd.notMem_of_mem_right hy
  change (∑ S ∈ T, piece χ S y (w x y) * h x y) +
    -1 * (∑ S ∈ T, piece χ S x (w x y) * h x y) = h x y
  unfold T
  rw [← sum_mul,← sum_mul,expansion,expansion]
  simp only [show χ x = 1 by simp [χ,hx],show χ y = 0 by simp [χ,hy']]
  ring

end PureWords.Gap
end
