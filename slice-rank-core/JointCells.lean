module

public import JointPrefix
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type*}
  {T : Fin m → ℕ} {idx : ∀ a, X a → ℕ} {c : Fin m → Fin m}
  {F : Type*} [Zero F] {f : (∀ a, X a) → F} {x : ∀ a, X a}

/-- The zero-based position `i` requires at least `i+1` small coordinates. -/
def Packed (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → F) : Prop :=
  ∀ x, f x ≠ 0 → ∀ i, i.val + 1 ≤ #{a | idx a (x a) ≤ T i}

/-- Conversion from order statistics to the support hypothesis. -/
theorem order_count_iff {α : Type*} [LinearOrder α] (v : Fin m → α) (i : Fin m) (b : α) :
    i.val + 1 ≤ #{a | v a ≤ b} ↔ v (Tuple.sort v i) ≤ b := by
  have eq : #{j | (v ∘ Tuple.sort v) j ≤ b} = #{a | v a ≤ b} :=
    card_equiv (Tuple.sort v) (fun _ => by simp)
  rw [← eq]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort v)

/-- The final count implies coverage; no cut need contain letters outside the support. -/
theorem Packed.fits (pack : Packed T idx f) (hx : f x ≠ 0) (a : Fin m) :
    ∃ i, idx a (x a) ≤ T i := by
  have hm := a.isLt
  let last : Fin m := ⟨m-1, by omega⟩
  have h := pack x hx last
  let s := univ.filter fun b => idx b (x b) ≤ T last
  have all : s = univ := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_fin]
    exact le_trans (by simp only [last]; omega : m ≤ last.val + 1) h
  have ha : a ∈ s := by rw [all]; exact mem_univ a
  exact ⟨last, (mem_filter.mp ha).2⟩

/-- The first cutoff containing an index, defined only when one exists. -/
def firstCut (T : Fin m → ℕ) (n : ℕ) (h : ∃ i, n ≤ T i) : Fin m :=
  (univ.filter fun i => n ≤ T i).min' (by simpa [Finset.Nonempty] using h)

variable [∀ a, Fintype (X a)]

/-- Each axis is restricted independently. Repeated endpoints give empty bands. -/
def band (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (a j : Fin m) : Finset (X a) :=
  univ.filter fun u => idx a u ≤ T j ∧ ∀ k < j, T k < idx a u

theorem mem_band {a j : Fin m} {u : X a} :
    u ∈ band T idx a j ↔ idx a u ≤ T j ∧ ∀ k < j, T k < idx a u := by
  simp [band]

theorem mem_firstCut {a : Fin m} {u : X a} (h : ∃ i, idx a u ≤ T i) :
    u ∈ band T idx a (firstCut T (idx a u) h) := by
  let s := univ.filter fun i => idx a u ≤ T i
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using h
  refine mem_band.mpr ⟨(mem_filter.mp (min'_mem s hs)).2, fun k hk => lt_of_not_ge fun he => ?_⟩
  exact hk.not_ge (min'_le s k (mem_filter.mpr ⟨mem_univ k, he⟩))

theorem band_le_iff (mono : Monotone T) {a j : Fin m} {u : X a}
    (hu : u ∈ band T idx a j) (i : Fin m) : idx a u ≤ T i ↔ j ≤ i := by
  obtain ⟨hi, lo⟩ := mem_band.mp hu
  exact ⟨fun h => le_of_not_gt fun lt => (lo i lt).not_ge h, fun h => hi.trans (mono h)⟩

/-- Positivity and injectivity are needed for physical lengths, not for partitioning. -/
theorem band_card_le (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a))
    {a j : Fin m} {H : ℕ} (bound : ∀ u ∈ band T idx a j, idx a u ≤ H) :
    Fintype.card ↥(band T idx a j) ≤ H := by
  rw [Fintype.card_coe]
  calc
    _ ≤ #(Icc 1 H) := card_le_card_of_injOn (idx a)
      (fun u hu => mem_Icc.mpr ⟨pos a u, bound u hu⟩) (inj a).injOn
    _ = H := by simp

def InCell (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (c : Fin m → Fin m) (x : ∀ a, X a) : Prop :=
  ∀ a, x a ∈ band T idx a (c a)

theorem unique_cell_of_fits (fits : ∀ a, ∃ i, idx a (x a) ≤ T i) :
    ∃! c, InCell T idx c x := by
  let tag := fun a => firstCut T (idx a (x a)) (fits a)
  have hit : InCell T idx tag x := fun a => mem_firstCut (fits a)
  refine ⟨tag, hit, fun d hd => funext fun a => ?_⟩
  obtain ⟨u,v⟩ := mem_band.mp (hit a)
  obtain ⟨r,s⟩ := mem_band.mp (hd a)
  exact le_antisymm (le_of_not_gt fun h => (s _ h).not_ge u)
    (le_of_not_gt fun h => (v _ h).not_ge r)

theorem unique_cell (pack : Packed T idx f) (hx : f x ≠ 0) :
    ∃! c, InCell T idx c x := unique_cell_of_fits (pack.fits hx)

/-- Only product boxes actually meeting the support are retained. -/
def cells (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → F) :
    Finset (Fin m → Fin m) := univ.filter fun c => ∃ x, f x ≠ 0 ∧ InCell T idx c x

theorem mem_cells : c ∈ cells T idx f ↔ ∃ x, f x ≠ 0 ∧ InCell T idx c x := by
  simp [cells]

theorem cells_card (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → F) :
    #(cells T idx f) ≤ m ^ m := by
  simpa using card_le_univ (cells T idx f)

/-- The restriction to the product of the bands, extended by zero to the original axes. -/
def cellPart (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → F)
    (c : Fin m → Fin m) (x : ∀ a, X a) : F := if InCell T idx c x then f x else 0

theorem cellPart_restrict (f : (∀ a, X a) → F) (u : ∀ a, ↥(band T idx a (c a))) :
    cellPart T idx f c (fun a => (u a).val) = f (fun a => (u a).val) :=
  ite_eq_left (show InCell T idx c _ from fun a => (u a).property)

section Sum
variable {R : Type*} [AddCommMonoid R] {g : (∀ a, X a) → R}

theorem sum_cells_of_fits (fits : ∀ y, g y ≠ 0 → ∀ a, ∃ i, idx a (y a) ≤ T i) :
    ∑ c ∈ cells T idx g, cellPart T idx g c = g := by
  funext y
  rw [Finset.sum_apply]
  by_cases hy : g y = 0
  · simp [cellPart, hy]
  obtain ⟨d, hd, only⟩ := unique_cell_of_fits (fits y hy)
  rw [sum_eq_single_of_mem d (mem_cells.mpr ⟨y, hy, hd⟩)]
  · exact ite_eq_left hd
  · exact fun e _ ne => ite_eq_right fun he => ne (only e he)

theorem sum_cells (pack : Packed T idx g) :
    ∑ c ∈ cells T idx g, cellPart T idx g c = g :=
  sum_cells_of_fits fun _ hx => pack.fits hx

end Sum

/-- Sorting **tags**, with the original axis as tie-breaker, works for the entire cell. -/
theorem ordered_tag (mono : Monotone T) (pack : Packed T idx f) (hc : c ∈ cells T idx f)
    (i : Fin m) : c (Tuple.sort c i) ≤ i := by
  obtain ⟨y, hy, hit⟩ := mem_cells.mp hc
  rw [← order_count_iff]
  refine (pack y hy i).trans (card_le_card ?_)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ a, (band_le_iff mono (hit a) i).mp (mem_filter.mp ha).2⟩

theorem ordered_band (mono : Monotone T) (pack : Packed T idx f) (hc : c ∈ cells T idx f)
    (i : Fin m) : ∀ u ∈ band T idx (Tuple.sort c i) (c (Tuple.sort c i)),
      idx (Tuple.sort c i) u ≤ T i :=
  fun _ hu => (band_le_iff mono hu i).mpr (ordered_tag mono pack hc i)

theorem ordered_length (mono : Monotone T) (pack : Packed T idx f) (hc : c ∈ cells T idx f)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a)) (i : Fin m) :
    Fintype.card ↥(band T idx (Tuple.sort c i) (c (Tuple.sort c i))) ≤ T i :=
  band_card_le pos inj (ordered_band mono pack hc i)

/-- `d,e` are the last two positions in a prefix. At height `T d`, either the
whole prefix is low or the suffix starting at `e` is uniformly high. -/
theorem prefix_split (mono : Monotone T) (pack : Packed T idx f) (hc : c ∈ cells T idx f)
    {d e : Fin m} (next : d.val + 1 = e.val) :
    (∀ j ≤ e, ∀ u ∈ band T idx (Tuple.sort c j) (c (Tuple.sort c j)),
      idx (Tuple.sort c j) u ≤ T d) ∨
    ((∀ j ≤ d, ∀ u ∈ band T idx (Tuple.sort c j) (c (Tuple.sort c j)),
      idx (Tuple.sort c j) u ≤ T d) ∧
     ∀ j > d, ∀ u ∈ band T idx (Tuple.sort c j) (c (Tuple.sort c j)),
      T d < idx (Tuple.sort c j) u) := by
  rcases le_or_gt (c (Tuple.sort c e)) d with low | high
  · exact Or.inl fun _ h _ hu => (band_le_iff mono hu d).mpr ((Tuple.monotone_sort c h).trans low)
  · refine Or.inr ⟨fun j h u hu => (ordered_band mono pack hc j u hu).trans (mono h), ?_⟩
    intro j hj u hu
    exact (mem_band.mp hu).2 d (high.trans_le (Tuple.monotone_sort c (show e ≤ j by omega)))

omit [∀ a, Fintype (X a)] in
/-- For *full* high slices, even outside the original cell, every low coordinate
of a support point is forced below the cut. The order can be any permutation. -/
theorem Packed.high_slice (pack : Packed T idx f) (hx : f x ≠ 0)
    (σ : Equiv.Perm (Fin m)) (d : Fin m)
    (high : ∀ j > d, T d < idx (σ j) (x (σ j))) :
    ∀ j ≤ d, idx (σ j) (x (σ j)) ≤ T d := by
  let s := univ.filter fun j => idx (σ j) (x (σ j)) ≤ T d
  have count : #s = #{a | idx a (x a) ≤ T d} := card_equiv σ fun _ => by simp [s]
  have sub : s ⊆ Iic d := fun j hj => mem_Iic.mpr (le_of_not_gt fun h =>
    (high j h).not_ge (mem_filter.mp hj).2)
  have eq : s = Iic d := eq_of_subset_of_card_le sub (by rw [Fin.card_Iic, count]; exact pack x hx d)
  intro j hj
  exact (mem_filter.mp (show j ∈ s by rw [eq]; exact mem_Iic.mpr hj)).2

/-- When the full high slices are re-split, every relevant cell has precisely
the original low axes as its first `d+1` axes. Their order may change. -/
theorem high_cell_order (mono : Monotone T) (pack : Packed T idx f)
    (hx : f x ≠ 0) (hit : InCell T idx c x) (σ : Equiv.Perm (Fin m)) (d : Fin m)
    (high : ∀ j > d, T d < idx (σ j) (x (σ j))) (j : Fin m) :
    σ.symm (Tuple.sort c j) ≤ d ↔ j ≤ d := by
  let p := (Tuple.sort c).trans σ.symm
  have sub : (Iic d).image p ⊆ Iic d := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    apply mem_Iic.mpr
    by_contra! big
    have ge := high (p k) big
    have le := ordered_band mono pack (mem_cells.mpr ⟨x, hx, hit⟩) k _ (hit _)
    rw [show σ (p k) = Tuple.sort c k from σ.apply_symm_apply _] at ge
    exact ge.not_ge (le.trans (mono (mem_Iic.mp hk)))
  have eq := eq_of_subset_of_card_le sub (card_image_of_injective _ p.injective).ge
  change p j ≤ d ↔ j ≤ d
  rw [← mem_Iic, ← eq, mem_image]
  constructor
  · rintro ⟨k, hk, he⟩
    exact p.injective he ▸ mem_Iic.mp hk
  · exact fun hj => ⟨j, mem_Iic.mpr hj, rfl⟩

section Rank
variable {K A B U V : Type*} [Field K] [Fintype A] [Fintype B] [Fintype U] [Fintype V]

private theorem restrict_cols (D : Matrix A B K) (v : V → B)
    (support : ∀ a b, D a b ≠ 0 → b ∈ Set.range v) :
    D.rank ≤ (D.submatrix id v).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  by_cases hb : b ∈ Set.range v
  · obtain ⟨t, rfl⟩ := hb
    exact Submodule.subset_span (Set.mem_range_self (f := (D.submatrix id v).col) t)
  · have zero : D.col b = 0 := funext fun a => by
      exact not_ne_iff.mp fun h => hb (support a b h)
    rw [zero]
    exact Submodule.zero_mem _

/-- Zero extension costs no rank, including when a restricted alphabet is empty. -/
theorem rank_on_support (D : Matrix A B K) (u : U → A) (v : V → B)
    (support : ∀ a b, D a b ≠ 0 → a ∈ Set.range u ∧ b ∈ Set.range v) :
    D.rank = (D.submatrix u v).rank := by
  refine le_antisymm ((restrict_cols D v (fun a b h => (support a b h).2)).trans ?_)
    (D.rank_submatrix_le u v)
  rw [← Matrix.rank_transpose, ← Matrix.rank_transpose (D.submatrix u v)]
  exact restrict_cols (D.submatrix id v).transpose u fun b a h => (support a (v b) h).1

/-- A cut of dependent axes, with rows on `S` and all other axes in the columns. -/
def cutMatrix (S : Fin m → Prop) [DecidablePred S] (g : (∀ a, X a) → K) :
    Matrix (∀ a : {i // S i}, X a) (∀ a : {i // ¬S i}, X a) K :=
  Matrix.of fun r s => g ((Equiv.piEquivPiSubtypeProd S X).symm (r, s))

/-- The zero-extended and physical product restrictions have identical ranks
for every cut. No reordering of values within any interval is involved. -/
theorem cell_rank (S : Fin m → Prop) [DecidablePred S] (g : (∀ a, X a) → K)
    (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (c : Fin m → Fin m) :
    (cutMatrix S (cellPart T idx g c)).rank =
      (cutMatrix S (X := fun a => ↥(band T idx a (c a))) fun y => g (fun a => (y a).val)).rank := by
  let Y := fun a => ↥(band T idx a (c a))
  let u := fun (r : ∀ i : {a // S a}, Y i) (i : {a // S a}) => (r i).val
  let v := fun (s : ∀ i : {a // ¬S a}, Y i) (i : {a // ¬S a}) => (s i).val
  let e := Equiv.piEquivPiSubtypeProd S X
  let D := cutMatrix S (cellPart T idx g c)
  have support : ∀ r s, D r s ≠ 0 → r ∈ Set.range u ∧ s ∈ Set.range v := by
    intro r s h
    have hit : InCell T idx c (e.symm (r, s)) := by
      by_contra he
      exact h (ite_eq_right he)
    exact ⟨⟨fun i => ⟨_, hit i⟩, congrArg Prod.fst (e.apply_symm_apply (r, s))⟩,
      ⟨fun i => ⟨_, hit i⟩, congrArg Prod.snd (e.apply_symm_apply (r, s))⟩⟩
  rw [rank_on_support D u v support]
  congr 1
  ext r s
  let y := (Equiv.piEquivPiSubtypeProd S Y).symm (r, s)
  have eq : e.symm (u r, v s) = fun a => (y a).val := by
    funext a
    by_cases h : S a <;> simp [e, u, v, y, h]
  change cellPart T idx g c (e.symm (u r, v s)) = g (fun a => (y a).val)
  rw [eq, cellPart_restrict]

end Rank

/-- Summation interface to `grid_rank`, for any flattening `join`. Only the
local rank claims remain; neither a decomposition nor a cell count is assumed. -/
theorem physical_grid_rank {K A B : Type} [Field K] [Fintype A] [Fintype B]
    {q M : ℕ} {C : ℕ → ℕ → ℕ → Prop} (hq : 0 < q) (hM : 0 < M) (G : Grid q M C)
    {g : (∀ a, X a) → K} (pack : Packed T idx g) (count : m ^ m ≤ M)
    (join : A → B → ∀ a, X a)
    (localRank : ∀ c ∈ cells T idx g,
      let D := Matrix.of fun a b => cellPart T idx g c (join a b)
      C (m-1) D.rank D.transpose.rank) :
    (Matrix.of fun a b => g (join a b)).rank ≤ M * limit q M (m-1) := by
  let D := fun c => Matrix.of fun a b => cellPart T idx g c (join a b)
  have eq : (∑ c ∈ cells T idx g, D c) = Matrix.of fun a b => g (join a b) := by
    ext a b
    rw [Matrix.sum_apply]
    simpa only [Finset.sum_apply, D, Matrix.of_apply] using congrFun (sum_cells pack) (join a b)
  rw [← eq]
  exact grid_rank hq hM G _ _ D ((cells_card T idx g).trans count) localRank

/-- To apply the prefix induction it suffices to supply its full-prefix
relation on the actual small product alphabets, not on the ambient ones. -/
theorem physical_cut_rank {Y : Fin m → Type} [∀ a, Fintype (Y a)]
    {index : ∀ a, Y a → ℕ} {K : Type} [Field K] {g : (∀ a, Y a) → K}
    {q M : ℕ} {C : ℕ → ℕ → ℕ → Prop} (hq : 0 < q) (hM : 0 < M) (G : Grid q M C)
    (pack : Packed T index g) (count : m ^ m ≤ M) (S : Fin m → Prop) [DecidablePred S]
    (localRank : ∀ c ∈ cells T index g,
      let r := (cutMatrix S (X := fun a => ↥(band T index a (c a))) fun y =>
        g (fun a => (y a).val)).rank
      C (m-1) r r) :
    (cutMatrix S g).rank ≤ M * limit q M (m-1) := by
  refine physical_grid_rank hq hM G pack count
    (fun r s => (Equiv.piEquivPiSubtypeProd S Y).symm (r, s)) ?_
  intro c hc
  let D := cutMatrix S (cellPart T index g c)
  change C (m-1) D.rank D.transpose.rank
  rw [Matrix.rank_transpose, cell_rank]
  exact localRank c hc

#check order_count_iff
#print axioms order_count_iff
#check unique_cell
#print axioms unique_cell
#check sum_cells_of_fits
#print axioms sum_cells_of_fits
#check sum_cells
#print axioms sum_cells
#check cells_card
#print axioms cells_card
#check ordered_band
#print axioms ordered_band
#check ordered_length
#print axioms ordered_length
#check prefix_split
#print axioms prefix_split
#check Packed.high_slice
#print axioms Packed.high_slice
#check high_cell_order
#print axioms high_cell_order
#check cell_rank
#print axioms cell_rank
#check physical_grid_rank
#print axioms physical_grid_rank
#check physical_cut_rank
#print axioms physical_cut_rank
end SliceCore.Block.Joint
