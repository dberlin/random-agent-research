module

public import BandLatticePortion

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band
open Finset SliceCore.Block.Band.Lattice

private theorem loss_bound (L : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    ((part L stepTail stepP d).card : ℝ) ≤ sectorLoss d / 2 * (L : ℝ)^2 + 4 * L := by
  have h := (step_sector L (le_refl stepP) hd).2
  rw [max_eq_left (sub_nonneg.mpr constants.2.2.2.1)] at h
  unfold sectorLoss
  linarith only [h]

/-- The two sectors covering the loss need not satisfy the threshold on the
larger coordinate. This is an upper bound even without sorting the pivots. -/
private theorem core_pair (L : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :
    ((1 - a - b)^2 - sectorLoss a - sectorLoss b) / 2 * (L : ℝ)^2 - 9 * L ≤
      (omitted L corePortion a b).card := by
  have cover : above L a b ⊆ omitted L corePortion a b ∪
      part L stepTail stepP b ∪ (part L stepTail stepP a).image Prod.swap := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hxy,hax,hby⟩ := mem_above.mp h
    rw [mem_union,mem_union]
    by_cases ht : stepTail L ((L : ℝ) - max (x : ℝ) y) (min (x : ℝ) y)
    · rcases le_total (y : ℝ) x with he | he
      · rw [max_eq_left he,min_eq_right he] at ht
        exact Or.inl (Or.inr ((mem_part le_rfl).mpr
          ⟨mem_sector.mpr ⟨hx,hy,hxy,ht.1,hby⟩,ht⟩))
      · rw [max_eq_right he,min_eq_left he] at ht
        exact Or.inr (mem_image.mpr ⟨(y,x),(mem_part le_rfl).mpr
          ⟨mem_sector.mpr ⟨hy,hx,by omega,ht.1,hax⟩,ht⟩,rfl⟩)
    · exact Or.inl (Or.inl (mem_omitted.mpr ⟨hx,hy,hxy,hax,hby,ht⟩))
  have count := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_image_of_injective _ Prod.swap_injective] at count
  have h := (triangle_estimate L ha hb).1
  rw [max_eq_left (show 0 ≤ 1 - a - b by linarith)] at h
  have e := Nat.cast_le (α := ℝ) |>.mpr count
  push_cast at e
  linarith only [h,e,loss_bound L ha,loss_bound L hb]

/-- Finite core saving, for all normalized dimensions in the simplex. -/
theorem core_lattice (L : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 1) :
    coreSaving a b c * (L : ℝ)^2 - 27 * L ≤ savedSites L corePortion a b c := by
  unfold coreSaving savedSites
  push_cast
  linarith only [core_pair L ha hb (by linarith),core_pair L ha hc (by linarith),
    core_pair L hb hc (by linarith)]

/-- Four disjoint contributions: both sectors in the `(b,c)` arm and one
sector in each arm involving `a`. The latter two have width at most `b+c`;
no assumption that `a` was actually enlarged to `1-b-c` is needed. -/
private def four (L : ℕ) (P : Portion) (t b c : ℝ) : ℝ :=
  ((part L P t b).card : ℝ) + (part L P t c).card +
    (part L P (min t (b+c)) b).card + (part L P (min t (b+c)) c).card

private theorem four_le (L : ℕ) (P : Portion) {t a b c : ℝ} (ht : t ≤ stepP)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b + c ≤ t) (ha : a + b + c ≤ 1) :
    four L P t b c ≤ savedSites L P a b c := by
  have sub {u v d : ℝ} (h : v ≤ 1 - u) : part L P u d ⊆ omitted L P v d := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hl,hx',hy',hP⟩ := mem_omitted.mp hxy
    exact mem_omitted.mpr ⟨hx,hy,hl,(mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L)).trans_lt hx',hy',hP⟩
  have small : t + t ≤ 1 := by linarith only [ht,constants.2.2.2.2]
  have cover : part L P t c ∪ (part L P t b).image Prod.swap ⊆ omitted L P b c := by
    apply union_subset (sub (by linarith))
    rw [← omitted_swap L P c b]
    exact image_mono Prod.swap (sub (u := t) (v := c) (d := b) (by linarith))
  have dis : Disjoint (part L P t c) ((part L P t b).image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ h₁ h₂
    obtain ⟨⟨u,v⟩,h₃,h₄⟩ := mem_image.mp h₂
    have he : v = x ∧ u = y := Prod.mk.inj h₄
    obtain ⟨rfl,rfl⟩ := he
    exact (sector_order ht ((mem_part ht).mp h₁).1).not_ge
      (sector_order ht ((mem_part ht).mp h₃).1).le
  have bc := card_le_card cover
  rw [card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective] at bc
  have ab := card_le_card (sub (u := b+c) (v := a) (d := b) (by linarith))
  have ac := card_le_card (sub (u := b+c) (v := a) (d := c) (by linarith))
  rw [four,min_eq_right hs,savedSites]
  exact_mod_cast (show (part L P t b).card + (part L P t c).card + (part L P (b+c) b).card +
    (part L P (b+c) c).card ≤ (omitted L P a b).card + (omitted L P a c).card +
      (omitted L P b c).card by omega)

private def area (u d : ℝ) := max (u - d) 0 ^ 2 / 2

/-- Both branches of `F_t`, including irrelevant inner tails. -/
private theorem four_area (t : ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    tailSaving t b c = area t b + area t c + area (min t (b+c)) b + area (min t (b+c)) c := by
  unfold tailSaving area
  split
  next hs =>
    rw [min_eq_right hs,max_eq_left (show 0 ≤ t - b by linarith),
      max_eq_left (show 0 ≤ t - c by linarith),max_eq_left (show 0 ≤ b + c - b by linarith),
      max_eq_left (show 0 ≤ b + c - c by linarith)]
    ring
  next hs => rw [min_eq_left (le_of_not_ge hs)]; ring

private theorem four_tail (L : ℕ) {t b c : ℝ} (ht : t ≤ stepP) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    tailSaving t b c * (L : ℝ)^2 - 4 * L ≤ four L (tailPortion t) t b c ∧
    four L (tailPortion t) t b c ≤ tailSaving t b c * (L : ℝ)^2 + 8 * L := by
  have single {u d : ℝ} (hu : u ≤ t) (hd : 0 ≤ d) :
      area u d * (L : ℝ)^2 - L ≤ (part L (tailPortion t) u d).card ∧
      ((part L (tailPortion t) u d).card : ℝ) ≤ area u d * (L : ℝ)^2 + 2 * L := by
    have eq : part L (tailPortion t) u d = sector L u d := by
      ext ⟨x,y⟩
      rw [mem_part (hu.trans ht)]
      exact and_iff_left_of_imp fun h => (mem_sector.mp h).2.2.2.1.trans_le
        (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg L))
    rw [eq]
    exact sector_estimate L (hu.trans ht) hd
  obtain ⟨l₁,r₁⟩ := single le_rfl hb
  obtain ⟨l₂,r₂⟩ := single le_rfl hc
  obtain ⟨l₃,r₃⟩ := single (min_le_left t (b+c)) hb
  obtain ⟨l₄,r₄⟩ := single (min_le_left t (b+c)) hc
  rw [four_area t hb hc,four]
  exact ⟨by linarith only [l₁,l₂,l₃,l₄], by linarith only [r₁,r₂,r₃,r₄]⟩

private theorem four_step (L : ℕ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : b+c ≤ stepP) :
    (tailSaving stepP b c - (2 * stepE + max (b+c-stepM) 0) *
      (max (stepR-b) 0 + max (stepR-c) 0)) * (L : ℝ)^2 - 12 * L ≤ four L stepTail stepP b c := by
  have l₁ := (step_sector L (le_refl stepP) hb).1
  have l₂ := (step_sector L (le_refl stepP) hc).1
  have l₃ := (step_sector L hs hb).1
  have l₄ := (step_sector L hs hc).1
  have e : max (stepP - stepM) 0 = 2 * stepE := by
    rw [max_eq_left (sub_nonneg.mpr constants.2.2.2.1)]
    unfold stepP stepM
    ring
  rw [e] at l₁ l₂
  rw [four_area stepP hb hc,four,min_eq_right hs]
  unfold area
  linarith only [l₁,l₂,l₃,l₄]

private theorem four_remove (L : ℕ) (P : Portion) {t v b c : ℝ} (ht : t ≤ stepP) (hv : v ≤ t) :
    four L P t b c - four L (tailPortion v) v b c ≤
      four L (fun l w y => P l w y ∧ ¬tailPortion v l w y) t b c := by
  let Q : Portion := fun l w y => P l w y ∧ ¬tailPortion v l w y
  have single (u d : ℝ) (hu : u ≤ t) : ((part L P u d).card : ℝ) ≤
      (part L Q u d).card + ((part L (tailPortion v) (min v u) d).card : ℝ) := by
    have cover : part L P u d ⊆ part L Q u d ∪ part L (tailPortion v) (min v u) d := by
      rintro ⟨x,y⟩ h
      obtain ⟨hz,hP⟩ := (mem_part (hu.trans ht)).mp h
      by_cases h' : tailPortion v L ((L : ℝ) - x) y
      · apply mem_union_right
        refine (mem_part ((min_le_right v u).trans (hu.trans ht))).mpr ⟨?_,h'⟩
        obtain ⟨hx,hy,hxy,hw,hd⟩ := mem_sector.mp hz
        rw [mem_sector,min_mul_of_nonneg _ _ (Nat.cast_nonneg L)]
        exact ⟨hx,hy,hxy,lt_min h' hw,hd⟩
      · exact mem_union_left _ ((mem_part (hu.trans ht)).mpr ⟨hz,hP,h'⟩)
    exact_mod_cast (card_le_card cover).trans (card_union_le _ _)
  have l₁ := single t b le_rfl
  have l₂ := single t c le_rfl
  have l₃ := single (min t (b+c)) b (min_le_left _ _)
  have l₄ := single (min t (b+c)) c (min_le_left _ _)
  rw [min_eq_left hv] at l₁ l₂
  rw [← min_assoc,min_eq_left hv] at l₃ l₄
  change four L P t b c - four L (tailPortion v) v b c ≤ four L Q t b c
  unfold four
  linarith only [l₁,l₂,l₃,l₄]

/-- The stepped portion `D ∖ E_k`. No sorting is required beyond designating
`b,c` as a pair of thresholds with small sum. -/
theorem stepped_lattice (L : ℕ) {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha : a + b + c ≤ 1) (hs : b + c ≤ stepP) :
    steppedSaving b c * (L : ℝ)^2 - 20 * L ≤ savedSites L steppedPortion a b c := by
  obtain ⟨_,hkr,hrm,hmp,_⟩ := constants
  have hk := hkr.trans (hrm.trans hmp)
  refine le_trans ?_ (four_le L steppedPortion le_rfl hb hc hs ha)
  refine le_trans ?_ (four_remove L stepTail le_rfl hk)
  unfold steppedSaving
  linarith only [four_step L hb hc hs,(four_tail L hk hb hc).2]

/-- Any relevant shell, including the final nonempty shell. -/
theorem shell_lattice (L : ℕ) {t a b c : ℝ} (ht : t ≤ stepP) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha : a + b + c ≤ 1) (hs : b + c ≤ t) :
    shellSaving t b c * (L : ℝ)^2 - 12 * L ≤ savedSites L (shellPortion t) a b c := by
  have hv : t / 2 ≤ t := by linarith
  refine le_trans ?_ (four_le L (shellPortion t) ht hb hc hs ha)
  refine le_trans ?_ (four_remove L (tailPortion t) ht hv)
  unfold shellSaving
  linarith only [(four_tail L ht hb hc).1,(four_tail L (hv.trans ht) hb hc).2]

#check core_lattice
#print axioms core_lattice
#check stepped_lattice
#print axioms stepped_lattice
#check shell_lattice
#print axioms shell_lattice
end SliceCore.Block.Band
