module

public import ChartHighTemplateRange
public import ChartParityCover
public import ChartTableCover

@[expose] public section
namespace SphericalCovering.ChartParityTable
open ChartPartition Set

/-! The same panel number refers to different physical intervals in the two
rows. Only complete panels are paired; each row keeps its own two clips. -/

variable {n m k l u s t a b i : ℕ}

/-- The first and last possible panels. An exact grid hit leaves an empty
clip on the outside, so that the adjacent full panel is still shareable. -/
structure Frame (n l u : ℕ) : Prop where
  low : 101 ≤ n
  high : n ≤ 365
  first : 12 ≤ l
  last : u < 86
  order : l < u
  left : edge n l < start n
  left' : start n ≤ edge n (l+1)
  right : edge n u ≤ stop n
  right' : stop n < edge n (u+1)

private theorem edge_mono (hn : 101 ≤ n) : StrictMono (edge n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h : 101 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold edge
  push_cast
  linarith

private theorem Frame.bounds (f : Frame n l u)
    (h : max (start n) (edge n i) < min (stop n) (edge n (i+1))) : i ∈ Icc l u := by
  have mono := (edge_mono f.low).monotone
  constructor
  · by_contra! hi
    exact h.not_ge ((min_le_right _ _).trans ((mono hi).trans (le_max_of_le_left f.left.le)))
  · by_contra! hi
    exact h.not_ge ((min_le_left _ _).trans (f.right'.le.trans (le_max_of_le_right (mono hi))))

/-- With two genuine clips, the entire closed range of indices is active. -/
theorem Frame.active (f : Frame n l u) (hl : start n < edge n (l+1))
    (hu : edge n u < stop n) (i : ℕ) :
    max (start n) (edge n i) < min (stop n) (edge n (i+1)) ↔ i ∈ Icc l u := by
  refine ⟨f.bounds, fun hi => ?_⟩
  have mono := edge_mono f.low
  exact max_lt (lt_min (hl.trans_le ((mono.monotone f.order).trans f.right))
      (hl.trans_le (mono.monotone (Nat.succ_le_succ hi.1))))
    (lt_min ((mono.monotone hi.2).trans_lt hu) (mono (Nat.lt_succ_self i)))

def Panel (n i : ℕ) : Prop := Checked n (edge n i) (edge n (i+1))

def Clips (n l u : ℕ) : Prop :=
  (start n < edge n (l+1) → Checked n (start n) (edge n (l+1))) ∧
  (edge n u < stop n → Checked n (edge n u) (stop n))

/-- Remove every vacuous test, including a possible zero-width end clip. -/
theorem Frame.table_iff (f : Frame n l u) :
    Table n ↔ Clips n l u ∧ ∀ i ∈ Ioo l u, Panel n i := by
  have mono := edge_mono f.low
  have inner (j : ℕ) (hj : j ∈ Ioo l u) :
      start n ≤ edge n j ∧ edge n (j+1) ≤ stop n :=
    ⟨f.left'.trans (mono.monotone hj.1), (mono.monotone hj.2).trans f.right⟩
  have hmid := mono.monotone f.order
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · have c := h l ⟨f.first, f.order.trans f.last⟩
      simpa only [max_eq_left f.left.le, min_eq_right (hmid.trans f.right)] using c
    · have c := h u ⟨f.first.trans f.order.le, f.last⟩
      simpa only [max_eq_right (f.left'.trans hmid), min_eq_left f.right'.le] using c
    · intro j hj
      obtain ⟨ha,hb⟩ := inner j hj
      have c := h j ⟨f.first.trans hj.1.le, hj.2.trans f.last⟩
      simp only [max_eq_right ha, min_eq_right hb] at c
      exact c (mono (Nat.lt_succ_self j))
  · rintro ⟨⟨hl,hu⟩,h⟩ j _
    dsimp only
    intro hj
    obtain ⟨ha,hb⟩ := f.bounds hj
    rcases ha.eq_or_lt with rfl|ha
    · rw [max_eq_left f.left.le, min_eq_right (hmid.trans f.right)] at hj ⊢
      exact hl hj
    rcases hb.eq_or_lt with rfl|hb
    · rw [max_eq_right (f.left'.trans hmid), min_eq_left f.right'.le] at hj ⊢
      exact hu hj
    obtain ⟨h₀,h₁⟩ := inner j ⟨ha,hb⟩
    rw [max_eq_right h₀, min_eq_right h₁]
    exact h j ⟨ha,hb⟩

/-- A shared run, half-open in the panel index. -/
def Paired (m k a b : ℕ) : Prop :=
  ∀ i ∈ Ico a b, ∀ {n : ℕ}, n = m ∨ n = k → Panel n i

/-- A single checked window per row suffices for an entire paired run. -/
theorem Paired.of_checked (hm : 101 ≤ m) (hk : 101 ≤ k)
    (h : ∀ {n : ℕ}, n = m ∨ n = k → Checked n (edge n a) (edge n b)) :
    Paired m k a b := by
  intro j hj n hn
  have mono := (edge_mono (show 101 ≤ n by omega)).monotone
  exact ChartWindowProof.crop (h hn) (mono hj.1) (mono hj.2)

/-- The two clips and exactly those full panels not in the common run.
This includes a possibly longer initial or final run, in either row. -/
def Remainder (n l u a b : ℕ) : Prop :=
  Clips n l u ∧ ∀ i ∈ Ioo l u, i ∉ Ico a b → Panel n i

def Checks (m k l u s t : ℕ) : Prop :=
  let a := max (l+1) (s+1)
  let b := min u t
  Paired m k a b ∧ Remainder m l u a b ∧ Remainder k s t a b

/-- Intersect the two runs of complete panels. No ordering of the two
left or right cutoffs is required, even if the intersection is empty. -/
theorem tables_iff (fm : Frame m l u) (fk : Frame k s t) :
    Table m ∧ Table k ↔ Checks m k l u s t := by
  rw [fm.table_iff, fk.table_iff]
  constructor
  · rintro ⟨⟨cm,hm⟩,⟨ck,hk⟩⟩
    refine ⟨?_,⟨cm,fun j hj _ => hm j hj⟩,⟨ck,fun j hj _ => hk j hj⟩⟩
    rintro j ⟨ha,hb⟩ n (rfl|rfl)
    · exact hm j ⟨by omega,by omega⟩
    · exact hk j ⟨by omega,by omega⟩
  · rintro ⟨h,⟨cm,hm⟩,⟨ck,hk⟩⟩
    refine ⟨⟨cm,?_⟩,⟨ck,?_⟩⟩
    · intro j hj
      by_cases he : j ∈ Ico (max (l+1) (s+1)) (min u t)
      · exact h j he (.inl rfl)
      exact hm j hj he
    · intro j hj
      by_cases he : j ∈ Ico (max (l+1) (s+1)) (min u t)
      · exact h j he (.inr rfl)
      exact hk j hj he

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ}

theorem Checks.strict (h : Checks m k l u s t) (fm : Frame m l u) (fk : Frame k s t)
    (hc : UnitCapCover v r) (hd : Module.finrank ℝ E = n) (hn : n = m ∨ n = k)
    (hr : r ∈ Ioo 0 (Real.pi / 2)) (hp : start n ≤ capParameter n r) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  obtain ⟨hm,hk⟩ := (tables_iff fm fk).mpr h
  rcases hn with rfl|rfl
  · exact hc.strict_of_high_table hd fm.low fm.high hr hm hp
  · exact hc.strict_of_high_table hd fk.low fk.high hr hk hp

private theorem frame103 : Frame 103 42 83 := by
  constructor <;> norm_num [edge, start, highStart, stop, exteriorCut]

private theorem frame105 : Frame 105 41 83 := by
  constructor <;> norm_num [edge, start, highStart, stop, exteriorCut]

theorem active103105 (i : ℕ) :
    (max (start 103) (edge 103 i) < min (stop 103) (edge 103 (i+1)) ↔ i ∈ Icc 42 83) ∧
    (max (start 105) (edge 105 i) < min (stop 105) (edge 105 (i+1)) ↔ i ∈ Icc 41 83) := by
  refine ⟨frame103.active ?_ ?_ i, frame105.active ?_ ?_ i⟩ <;>
    norm_num [edge, start, highStart, stop, exteriorCut]

/-- Panel 45 is already certified. The 39 remaining paired indices are
43–44 and 46–82. Panel 42 is full only in dimension 105. -/
structure Remaining103105 : Prop where
  early : Paired 103 105 43 45
  late : Paired 103 105 46 83
  first103 : Checked 103 18 (edge 103 43)
  last103 : Checked 103 (edge 103 83) (1751/50)
  first105 : Checked 105 18 (edge 105 42)
  extra105 : Panel 105 42
  last105 : Checked 105 (edge 105 83) (357/10)

private theorem checks103105 : Checks 103 105 42 83 41 83 ↔ Remaining103105 := by
  have c103 : Clips 103 42 83 ↔ Checked 103 18 (edge 103 43) ∧
      Checked 103 (edge 103 83) (1751/50) := by
    unfold Clips
    rw [show start 103 = 18 by norm_num [start,highStart],
      show stop 103 = 1751/50 by norm_num [stop,exteriorCut]]
    simp only [show (18:ℝ) < edge 103 (42+1) by norm_num [edge],
      show edge 103 83 < 1751/50 by norm_num [edge], true_implies]
  have c105 : Clips 105 41 83 ↔ Checked 105 18 (edge 105 42) ∧
      Checked 105 (edge 105 83) (357/10) := by
    unfold Clips
    rw [show start 105 = 18 by norm_num [start,highStart],
      show stop 105 = 357/10 by norm_num [stop,exteriorCut]]
    simp only [show (18:ℝ) < edge 105 (41+1) by norm_num [edge],
      show edge 105 83 < 357/10 by norm_num [edge], true_implies]
  change Paired 103 105 43 83 ∧ Remainder 103 42 83 43 83 ∧
    Remainder 105 41 83 43 83 ↔ _
  unfold Remainder
  rw [c103,c105]
  constructor
  · rintro ⟨h,⟨⟨a,b⟩,_⟩,⟨⟨c,d⟩,e⟩⟩
    refine ⟨?_,?_,a,b,c,e 42 ⟨by decide,by decide⟩ (by simp),d⟩
    · intro j hj
      exact h j ⟨hj.1, hj.2.trans (by decide)⟩
    · intro j hj
      exact h j ⟨le_trans (by decide) hj.1, hj.2⟩
  · intro h
    refine ⟨?_,⟨⟨h.first103,h.last103⟩,?_⟩,⟨⟨h.first105,h.last105⟩,?_⟩⟩
    · rintro j ⟨ha,hb⟩ n hn
      rcases lt_trichotomy j 45 with hj|rfl|hj
      · exact h.early j ⟨ha,hj⟩ hn
      · exact ChartParity105I45.paired hn
      exact h.late j ⟨hj,hb⟩ hn
    · exact fun j hj he => (he ⟨hj.1,hj.2⟩).elim
    · rintro j ⟨ha,hb⟩ he
      rw [mem_Ico] at he
      have : j = 42 := by omega
      exact this.symm ▸ h.extra105

theorem tables103105 : Table 103 ∧ Table 105 ↔ Remaining103105 :=
  (tables_iff frame103 frame105).trans checks103105

theorem Remaining103105.strict (h : Remaining103105) (hc : UnitCapCover v r)
    (hd : Module.finrank ℝ E = n) (hn : n = 103 ∨ n = 105)
    (hr : r ∈ Ioo 0 (Real.pi / 2)) (hp : 18 ≤ capParameter n r) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  apply (checks103105.mpr h).strict frame103 frame105 hc hd hn hr
  rwa [show start n = 18 by rcases hn with rfl|rfl <;> norm_num [start,highStart]]

end SphericalCovering.ChartParityTable
