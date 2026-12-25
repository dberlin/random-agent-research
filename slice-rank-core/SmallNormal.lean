module

public import SmallNormalCount

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset

variable {m n t q r : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {f : Table (Fin m) (Fin n) K} {I : Finset (Fin m)}

private theorem small_cuts (onI : On I f) (axes : I.card ≤ 3) (pos : 0 < r)
    (one : ∀ a ∈ I, (fullCut f {a}).rank ≤ r) (S : Finset (Fin m)) (sub : S ⊆ I) :
    (fullCut f S).rank ≤ r := by
  have short (T : Finset (Fin m)) (ht : T ⊆ I) (small : T.card ≤ 1) : (fullCut f T).rank ≤ r := by
    rcases small.eq_or_lt with eq | lt
    · obtain ⟨a,rfl⟩ := card_eq_one.mp eq
      exact one a (ht (mem_singleton_self _))
    rw [card_eq_zero.mp (by omega : T.card = 0)]
    exact (fullCut_empty _).trans pos
  by_cases h : S.card ≤ 1
  · exact short S sub h
  rw [← relative_cut onI]
  exact short _ sdiff_subset (by rw [card_sdiff_of_subset sub]; omega)

private theorem short_root {x : Positions m n} (pair : ShortPair q x) :
    ∃ a, (x a).val < Nat.sqrt q := by
  obtain ⟨i,j,_,prod⟩ := pair
  by_contra! high
  exact (Nat.lt_succ_sqrt q).not_ge
    ((Nat.mul_le_mul (Nat.succ_le_succ (high i)) (Nat.succ_le_succ (high j))).trans prod)

/-- The same strip argument works both for a two-axis table and for a
fibre on two live axes in a larger grid. -/
private theorem two_strips (hq : 0 < q) (onI : On I f) (axes : I.card = 2)
    (low : ∀ x, f x ≠ 0 → ∃ b ∈ I, (x b).val < Nat.sqrt q) :
    ∀ S ⊆ I, (fullCut f S).rank ≤ 2*Nat.sqrt q := by
  refine small_cuts onI (by omega) (Nat.mul_pos (by decide) (Nat.sqrt_pos.mpr hq)) ?_
  intro a ha
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (I \ {a}).card = 1 by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha),axes,card_singleton])
  refine strip_rank (range (Nat.sqrt q)) (card_range _).le onI a ha
    (fun y => (y b).val) (by simp [hb,← Fin.ext_iff]) ?_
  intro x hx high
  obtain ⟨c,hc,small⟩ := low x hx
  have ne : c ≠ a := by rintro rfl; omega
  have cb : c = b := mem_singleton.mp (hb ▸ (mem_sdiff.mpr ⟨hc,by simpa using ne⟩ : c ∈ I \ {a}))
  exact mem_range.mpr (cb ▸ small)

/-- At any prescribed admissible nonpivot in two dimensions, every cut
of the normal functional costs at most `2 ⌊√q⌋`. -/
theorem admissible_normal_two {G : System (univ : Finset (Fin 2)) (Fin n) K t}
    {e : Positions 2 n ≃ J} (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 2)
    (down : Down positionIndex (pivots G e)) {z} (miss : z ∉ pivots G e) (adm : ShortPair q z) :
    ∃ f : Table (Fin 2) (Fin n) K, f z = 1 ∧
      (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧
      (∀ x, f x ≠ 0 → ShortPair q x ∧ (x = z ∨ x ∈ pivots G e ∧ e x < e z)) ∧
      ∀ S : Finset (Fin 2), (fullCut f S).rank ≤ 2*Nat.sqrt q := by
  obtain ⟨f,⟨one,zero,supp⟩,_⟩ := normal_at miss
  have pair (x) (hx : f x ≠ 0) : ShortPair q x := by
    rcases supp x hx with rfl | h
    · exact adm
    exact short_pivot (by decide) size.le fixed down h.1
  refine ⟨f,one,zero,fun x hx => ⟨pair x hx,supp x hx⟩,fun S =>
    two_strips (by omega) (on_univ f) (by simp) ?_ S (subset_univ _)⟩
  intro x hx
  obtain ⟨a,ha⟩ := short_root (pair x hx)
  exact ⟨a,mem_univ _,ha⟩

section Three
variable {G : System (univ : Finset (Fin 3)) (Fin n) K t} {e : Positions 3 n ≃ J}
  {g : Table (Fin 3) (Fin n) K}

def AdmissibleThree (q : ℕ) (x : Positions 3 n) : Prop :=
  ShortPair q x ∧ ∀ a, (x a).val < 2*q*Nat.sqrt q

/-- Even without a width condition, one exceptional nonpivot adds at
most one projected column to those charged to the high pivot rows. -/
theorem three_cut_rank (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 3)
    (down : Down positionIndex (pivots G e)) {z : Positions 3 n}
    (supp : ∀ x, g x ≠ 0 → x = z ∨ x ∈ pivots G e) (S : Finset (Fin 3)) :
    (fullCut g S).rank ≤ 2*q := by
  refine small_cuts (on_univ g) (by simp) (by omega) ?_ S (subset_univ _)
  intro a ha
  let code := fun (x : Positions 3 n) (b : {b // b ≠ a}) => x b.val
  have same (x y) : code x = code y ↔ ∀ b, b ≠ a → x b = y b :=
    ⟨fun h b hb => congrFun h ⟨b,hb⟩,fun h => funext fun b => h b b.property⟩
  let D := (univ.filter fun x => x ∈ pivots G e ∧ q ≤ (x a).val).image code
  have card : (insert (code z) D).card ≤ q :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (high_columns_three size fixed down a code same) |>.trans size)
  refine strip_rank _ card (on_univ g) a ha code (by simp [same]) ?_
  intro x hx high
  rcases supp x hx with rfl | h
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h,high⟩,rfl⟩)

/-- A fibre beyond the third width cannot meet the designated point.
Its two-axis strips would cost too little to interpolate the prefix. -/
private theorem third_width (hq : 0 < q) (size : t ≤ q) (down : Down positionIndex (pivots G e))
    (kill : KillsProper G g) (single : {w | g w ≠ 0 ∧ w ∉ pivots G e}.Subsingleton)
    (exception : ∀ x, g x ≠ 0 → x ∉ pivots G e → AdmissibleThree q x)
    (pair : ∀ x, g x ≠ 0 → ShortPair q x) (x) (hx : g x ≠ 0) (a : Fin 3) :
    (x a).val < 2*q*Nat.sqrt q := by
  by_contra! far
  have hs := Nat.sqrt_pos.mpr hq
  let I := ({a} : Finset (Fin 3))ᶜ
  have out : a ∉ I := by simp [I]
  have high (b) (hb : b ∉ I) : 2*q*Nat.sqrt q ≤ (x b).val := by
    have eq : b = a := by simpa [I] using hb
    rwa [eq]
  have clean : Clean (pivots G e) g I x := by
    intro y hy same
    by_contra bad
    have lt := (exception y hy bad).2 a
    rw [same a out] at lt
    exact far.not_gt lt
  have price : ∀ S ⊆ I, (fullCut (fibre I x g) S).rank ≤ 2*Nat.sqrt q := by
    refine two_strips hq (fibre_on _ _ _) (by simp [I,card_compl]) ?_
    intro y hy
    obtain ⟨b,hb⟩ := short_root (pair (fill I x y) hy)
    have inside : b ∈ I := by
      by_contra bad
      simp only [fill,ite_eq_right bad] at hb
      exact hb.not_ge ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*q)).trans (high b bad))
    exact ⟨b,inside,by simpa only [fill,ite_eq_left inside] using hb⟩
  have budget : t*(2*Nat.sqrt q) ≤ 2*q*Nat.sqrt q := by nlinarith
  exact budget.not_gt (fibre_price (H:=2*q*Nat.sqrt q) (by positivity) le_rfl kill down single
    (I:=I) ⟨a,out⟩ x hx clean (fun b hb => Nat.succ_le_succ (high b hb)) price)

/-- The third width and the `2q` bound across every cut hold for the
same normal functional, with arbitrary order and designated nonpivot. -/
theorem admissible_normal_three (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 3)
    (down : Down positionIndex (pivots G e)) {z} (miss : z ∉ pivots G e) (adm : AdmissibleThree q z) :
    ∃ f : Table (Fin 3) (Fin n) K, f z = 1 ∧
      (∀ v ∈ G.space, (∑ x, f x * v x) = 0) ∧
      (∀ x, f x ≠ 0 → AdmissibleThree q x ∧ (x = z ∨ x ∈ pivots G e ∧ e x < e z)) ∧
      ∀ S : Finset (Fin 3), (fullCut f S).rank ≤ 2*q := by
  obtain ⟨f,⟨one,zero,supp⟩,_⟩ := normal_at miss
  have pair (x) (hx : f x ≠ 0) : ShortPair q x := by
    rcases supp x hx with rfl | h
    · exact adm.1
    exact short_pivot (by decide) size.le fixed down h.1
  have support (x) (hx : f x ≠ 0) : x = z ∨ x ∈ pivots G e := (supp x hx).imp_right And.left
  have kill : KillsProper G f := fun j _ u hu => zero _ (G.term j u hu)
  have only (y) (hy : f y ≠ 0) (bad : y ∉ pivots G e) := (support y hy).resolve_right bad
  have width := third_width (by omega : 0 < q) size.le down kill
    (fun _ h _ k => (only _ h.1 h.2).trans (only _ k.1 k.2).symm)
    (fun y hy bad => (only y hy bad).symm ▸ adm) pair
  exact ⟨f,one,zero,fun x hx => ⟨⟨pair x hx,width x hx⟩,supp x hx⟩,
    three_cut_rank size fixed down support⟩

theorem fresh_three (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 3)
    (T : Table (Fin 3) (Fin n) K) (fail : T ∉ G.space)
    (down : Down positionIndex (pivots (G.pencil T (on_univ T)) e)) :
    ∃ z, (∀ x, x ∈ pivots (G.pencil T (on_univ T)) e ∧ x ∉ pivots G e ↔ x = z) ∧
      AdmissibleThree q z := by
  obtain ⟨z,fresh,f,kill,supp,_,_,hz⟩ := fresh_separator G e T fail
  have pair (x) (hx : f x ≠ 0) := short_pivot (by decide) (Nat.succ_le_of_lt size)
    (pencil_fixed (by decide) fixed T) down (supp x hx)
  have width := third_width (by omega : 0 < q) (Nat.succ_le_of_lt size) down kill
    (fun _ h => (h.2 (supp _ h.1)).elim) (fun y hy bad => (bad (supp y hy)).elim) pair
  exact ⟨z,fresh,pair z hz,width z hz⟩

end Three
theorem fresh_two {G : System (univ : Finset (Fin 2)) (Fin n) K t}
    {e : Positions 2 n ≃ J} (size : t < q) (fixed : ∀ j, (G.D j).card + 2 ≤ 2)
    (T : Table (Fin 2) (Fin n) K) (fail : T ∉ G.space)
    (down : Down positionIndex (pivots (G.pencil T (on_univ T)) e)) :
    ∃ z, (∀ x, x ∈ pivots (G.pencil T (on_univ T)) e ∧ x ∉ pivots G e ↔ x = z) ∧
      ShortPair q z := by
  obtain ⟨z,fresh,f,_,supp,_,_,hz⟩ := fresh_separator G e T fail
  exact ⟨z,fresh,short_pivot (by decide) (Nat.succ_le_of_lt size)
    (pencil_fixed (by decide) fixed T) down (supp z hz)⟩

#check fresh_two
#print axioms fresh_two
#check fresh_three
#print axioms fresh_three
#check admissible_normal_two
#print axioms admissible_normal_two
#check three_cut_rank
#print axioms three_cut_rank
#check admissible_normal_three
#print axioms admissible_normal_three
end SliceCore.Block.Joint.GridTest
