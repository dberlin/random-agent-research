module

public import Packing
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! A monochromatic restriction for a separately queried minimum. Only the
transcripts of actual winners appear in the interface. -/
namespace Separate
open Finset
open scoped Classical
noncomputable section
variable {X Y K : Type} [DecidableEq X]

/-- The winning transcript on f is replayable on any table agreeing on its rows.
The comparison of two replayed transcripts does not depend on other rows. -/
structure Model (X Y K : Type) where
  key : (X → Y) → K
  path : (X → Y) → Finset X
  out : (X → Y) → Y
  rank : (X → Y) → K → ℕ
  inj : ∀ f, Function.Injective (rank f)
  least : ∀ f k, rank f (key f) ≤ rank f k
  replay : ∀ f g, key f = key g → (∀ i ∈ path f, i ∈ path g → f i = g i) →
    path f = path g ∧ out f = out g
  lt : (X → Y) → (X → Y) → Prop
  stable : ∀ f g h, (∀ i ∈ path f, f i = h i) → (∀ i ∈ path g, g i = h i) →
    (lt f g ↔ rank h (key f) < rank h (key g))

def Near (s : Finset X) (b f : X → Y) := ∀ i, i ∉ s → f i = b i

def budget : ℕ → ℕ
  | 0 => 0
  | t+1 => budget t + 100*(t+2)*(t+1) + 2*(t+1)

theorem budget_closed (t : ℕ) :
    3 * budget t = 100*t*(t+1)*(t+2) + 3*t*(t+1) := by
  induction t with
  | zero => simp [budget]
  | succ t ih =>
    rw [budget, mul_add, mul_add, ih]
    ring

#print axioms budget_closed

namespace Model
variable (m : Model X Y K)

def Fixed (s : Finset X) (b : X → Y) :=
  ∀ f, Near s b f → m.key f = m.key b ∧ m.out f = m.out b

private theorem baseline {s : Finset X} {b f : X → Y} (hf : Near s b f)
    (hb : ∀ i ∈ m.path b, b i = f i) (hk : m.key f ≠ m.key b) :
    ∃ i ∈ m.path f ∩ s, f i ≠ b i := by
  have l := (m.least f (m.key b)).lt_of_ne (fun e => hk (m.inj f e))
  have r := (m.stable f b f (fun _ _ => rfl) hb).mpr l
  by_contra! h
  have e (i) (hi : i ∈ m.path f) : f i = b i := by
    by_cases a : i ∈ s
    · exact h i (mem_inter.mpr ⟨hi,a⟩)
    · exact hf i a
  exact (m.least b _).not_gt ((m.stable f b b e (fun _ _ => rfl)).mp r)

variable [Fintype X] [Fintype Y]

/-- Either a small restriction fixes the minimum, or all later winners
must spend at least one query in the newly fixed part. -/
private theorem step (s : Finset X) (b : X → Y) (t : ℕ)
    (width : ∀ f, Near s b f → (m.path f ∩ s).card ≤ t) :
    ∃ c u, Near s b c ∧ u ⊆ s ∧ s.card ≤ u.card + (100*(t+1)*t + 2*t) ∧
      (m.Fixed u c ∨ ∀ f, Near u c f → (m.path f ∩ u).card < t) := by
  let V := {f : X → Y // Near s b f ∧ (∀ i ∈ m.path b, b i = f i) ∧ m.key f ≠ m.key b}
  have bb : Near s b b := fun _ _ => rfl
  let B := m.path b ∩ s
  have cb : B.card ≤ t := width b bb
  by_cases hv : Nonempty V
  case neg =>
    refine ⟨b, s \ B, bb, sdiff_subset, ?_, Or.inl ?_⟩
    · have := le_card_sdiff B s
      omega
    intro f hf
    have a : Near s b f := fun i hi => hf i fun h => hi (mem_sdiff.mp h).1
    have d : ∀ i ∈ m.path b, b i = f i := by
      intro i hi; symm; apply hf; intro h
      exact (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hi,(mem_sdiff.mp h).1⟩)
    have k : m.key f = m.key b := by by_contra ne; exact hv ⟨⟨f,a,d,ne⟩⟩
    exact ⟨k,(m.replay b f k.symm (fun i hi _ => d i hi)).2.symm⟩
  let Q (v : V) := m.path v.val ∩ s
  let D (v : V) := (Q v).filter fun i => v.val i ≠ b i
  have sub (v : V) : D v ⊆ Q v := filter_subset _ _
  have used (v : V) : (D v).Nonempty := by
    obtain ⟨i,hi,ne⟩ := m.baseline v.property.1 v.property.2.1 v.property.2.2
    exact ⟨i,mem_filter.mpr ⟨hi,ne⟩⟩
  have cap (v : V) : (Q v).card ≤ t := width _ v.property.1
  have common {v w : V} (a : Clean D Q v w) (i) (hi : i ∈ m.path v.val) (hj : i ∈ m.path w.val) :
      v.val i = w.val i := by
    by_cases h : i ∈ s
    · have x : i ∈ Q v := mem_inter.mpr ⟨hi,h⟩
      have y : i ∈ Q w := mem_inter.mpr ⟨hj,h⟩
      have l : v.val i = b i := by
        by_contra ne; exact disjoint_left.mp a.2 y (mem_filter.mpr ⟨x,ne⟩)
      have r : w.val i = b i := by
        by_contra ne; exact disjoint_left.mp a.1 x (mem_filter.mpr ⟨y,ne⟩)
      exact l.trans r.symm
    · exact (v.property.1 i h).trans (w.property.1 i h).symm
  have diff {v w : V} (a : Clean D Q v w) : m.key v.val ≠ m.key w.val := by
    intro e
    have eq := (m.replay _ _ e (common a)).1
    obtain ⟨i,hi⟩ := used v
    have h := mem_inter.mp (sub v hi)
    exact disjoint_left.mp a.2 (mem_inter.mpr ⟨eq ▸ h.1,h.2⟩) hi
  let lt (v w : V) := m.lt v.val w.val
  have orient (v w : V) (a : Clean D Q v w) : lt v w ↔ ¬ lt w v := by
    let f := fun i => if i ∈ m.path v.val then v.val i else w.val i
    have l (i) (hi : i ∈ m.path v.val) : v.val i = f i := (ite_eq_left hi).symm
    have r (i) (hi : i ∈ m.path w.val) : w.val i = f i := by
      unfold f; split
      · rename_i h; exact (common a i h hi).symm
      · rfl
    have ne := (m.inj f).ne (diff a)
    unfold lt; rw [m.stable _ _ f l r, m.stable _ _ f r l]; omega
  have chain (v w z : V) (a : Clean D Q v w) (d : Clean D Q w z) (e : Clean D Q v z)
      (l : lt v w) (r : lt w z) : lt v z := by
    let f := fun i => if i ∈ m.path v.val then v.val i else if i ∈ m.path w.val then w.val i else z.val i
    have hv' (i) (hi : i ∈ m.path v.val) : v.val i = f i := (ite_eq_left hi).symm
    have hw (i) (hi : i ∈ m.path w.val) : w.val i = f i := by
      unfold f; rw [ite_eq_left hi]; split
      · rename_i h; exact (common a i h hi).symm
      · rfl
    have hz (i) (hi : i ∈ m.path z.val) : z.val i = f i := by
      unfold f; split
      · rename_i h; exact (common e i h hi).symm
      · split
        · rename_i h; exact (common d i h hi).symm
        · rfl
    exact (m.stable _ _ f hv' hz).mpr (lt_trans ((m.stable _ _ f hv' hw).mp l)
      ((m.stable _ _ f hw hz).mp r))
  by_contra fail
  apply packing D Q t lt cap sub used orient chain
  intro v h size
  let H := h ∪ Q v ∪ B
  let c := fun i => if i ∈ m.path v.val then v.val i else b i
  let u := s \ H
  have vc (i) (hi : i ∈ m.path v.val) : v.val i = c i := (ite_eq_left hi).symm
  have bc : Near s b c := by
    intro i hi; unfold c; split
    · exact v.property.1 i hi
    · rfl
  have size' : s.card ≤ u.card + (100*(t+1)*t + 2*t) := by
    have h₁ := card_union_le h (Q v); have h₂ := card_union_le (h ∪ Q v) B
    have h₃ := le_card_sdiff H s
    have h₄ := cap v
    unfold u; unfold H at *; omega
  have no : ¬ ∀ f, Near u c f → (m.path f ∩ u).card < t :=
    fun small => fail ⟨c,u,bc,sdiff_subset,size',Or.inr small⟩
  push Not at no
  obtain ⟨f,hf,wide⟩ := no
  have fixed (i) (hi : i ∈ H) : f i = c i := hf i fun j => (mem_sdiff.mp j).2 hi
  have fs : Near s b f := fun i hi => (hf i fun j => hi (mem_sdiff.mp j).1).trans (bc i hi)
  have vf (i) (hi : i ∈ m.path v.val) : v.val i = f i := by
    by_cases j : i ∈ s
    · exact (vc i hi).trans (fixed i (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hi,j⟩)))).symm
    · exact (v.property.1 i j).trans (fs i j).symm
  have bf (i) (hi : i ∈ m.path b) : b i = f i := by
    by_cases j : i ∈ s
    · rw [fixed i (mem_union_right _ (mem_inter.mpr ⟨hi,j⟩))]; unfold c; split
      · exact v.property.2.1 i hi
      · rfl
    · exact (fs i j).symm
  have vb := (m.stable _ _ v.val (fun _ _ => rfl) v.property.2.1).mpr
    ((m.least v.val (m.key b)).lt_of_ne (fun e => v.property.2.2 (m.inj _ e)))
  have ne : m.key f ≠ m.key b := by
    intro e; have l := (m.least f (m.key v.val)); rw [e] at l
    exact l.not_gt ((m.stable _ _ f vf bf).mp vb)
  let w : V := ⟨f,fs,bf,ne⟩
  have avoid : Disjoint (Q w) H := by
    have eq : m.path f ∩ u = Q w := eq_of_subset_of_card_le
      (inter_subset_inter (Subset.refl _) sdiff_subset) ((cap w).trans wide)
    rw [← eq]; exact disjoint_left.mpr fun _ hi => (mem_sdiff.mp (mem_inter.mp hi).2).2
  have a : Clean D Q w v := ⟨avoid.mono_right (fun i hi =>
    mem_union_left _ (mem_union_right _ (sub v hi))), avoid.symm.mono
      (fun i hi => mem_union_left _ (mem_union_right _ hi)) (sub w)⟩
  exact ⟨w,⟨a,(m.stable _ _ f (fun _ _ => rfl) vf).mpr
    ((m.least f _).lt_of_ne fun e => diff a (m.inj f e))⟩,
    (avoid.mono_left (sub w)).mono_right fun _ hi => mem_union_left _ (mem_union_left _ hi)⟩

/-- Stabilize both key and decoded value in a subcube of bounded codimension. -/
theorem stabilize (t : ℕ) (s : Finset X) (b : X → Y)
    (width : ∀ f, Near s b f → (m.path f ∩ s).card ≤ t) :
    ∃ c u, Near s b c ∧ u ⊆ s ∧ s.card ≤ u.card + budget t ∧ m.Fixed u c := by
  induction t generalizing s b with
  | zero =>
    have empty (f) (hf : Near s b f) : m.path f ∩ s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (width f hf))
    refine ⟨b,s,fun _ _ => rfl,Subset.refl _,by simp [budget],?_⟩
    intro f hf
    have d (i) (hi : i ∈ m.path b) : b i = f i := by
      symm; apply hf; intro j
      have e : i ∈ m.path b ∩ s := mem_inter.mpr ⟨hi,j⟩
      rw [empty b (fun _ _ => rfl)] at e; simp at e
    have k : m.key f = m.key b := by
      by_contra ne; obtain ⟨i,hi,_⟩ := m.baseline hf d ne
      rw [empty f hf] at hi; simp at hi
    exact ⟨k,(m.replay _ _ k.symm (fun i hi _ => d i hi)).2.symm⟩
  | succ t ih =>
    obtain ⟨c,u,hc,us,hu,h⟩ := m.step s b (t+1) width
    rw [show t+1+1 = t+2 from rfl] at hu
    rcases h with done | narrow
    · exact ⟨c,u,hc,us,by rw [budget]; omega,done⟩
    obtain ⟨d,r,hd,ru,hr,fix⟩ := ih u c fun f hf => Nat.le_of_lt_succ (narrow f hf)
    exact ⟨d,r,fun i hi => (hd i fun j => hi (us j)).trans (hc i hi),ru.trans us,
      by rw [budget]; omega,fix⟩

theorem avoidance (b : X → Y) (t : ℕ) (width : ∀ f, (m.path f).card ≤ t)
    (sound : ∀ f, m.out f ∉ Set.range f) : Fintype.card X ≤ budget t := by
  obtain ⟨c,u,_,_,size,fix⟩ := m.stabilize t univ b fun f _ => by simpa using width f
  have empty : u = ∅ := by
    by_contra ne
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
    let f := fun j => if j = i then m.out c else c j
    have a : Near u c f := fun j hj => ite_eq_right (fun e : j = i => hj (e.symm ▸ hi))
    exact sound f ⟨i, (ite_eq_left rfl : f i = m.out c).trans (fix f a).2.symm⟩
  simpa [empty] using size

#print axioms stabilize
#print axioms avoidance
end Model
end

open scoped Classical
noncomputable section
variable {X Q Y K : Type}

/-- At a node only the answer to this query chooses the next private question. -/
inductive Tree (Q Y : Type) where
  | stop
  | ask (q : Q) (next : Y → Tree Q Y)

abbrev Transcript (Q Y : Type) := List (Q × Y)

def Tree.run : Tree Q Y → (Q → Y) → Transcript Q Y
  | .stop, _ => []
  | .ask q next, f => (q, f q) :: (next (f q)).run f

def rows [DecidableEq Q] (a : Transcript Q Y) : Finset Q := (a.map Prod.fst).toFinset

theorem Tree.replay [DecidableEq Q] (T : Tree Q Y) (f g : Q → Y)
    (h : ∀ i ∈ rows (T.run f), i ∈ rows (T.run g) → f i = g i) :
    T.run f = T.run g := by
  induction T with
  | stop => rfl
  | ask q next ih =>
    have eq := h q (by simp [run, rows]) (by simp [run, rows])
    rw [run, run, eq]
    congr 1
    apply ih
    intro i hi hj
    apply h
    · rw [run, eq]; simp only [rows, List.map_cons, List.toFinset_cons]; exact mem_insert_of_mem hi
    · rw [run]; simp only [rows, List.map_cons, List.toFinset_cons]; exact mem_insert_of_mem hj

abbrev Record (Q Y K : Type) := K × Transcript Q Y

/-- The oracle is specified separately, to allow structured input domains.
Only comparisons on the records actually obtained on each input need be ordered. -/
structure Private (view : X → Q → Y) (K : Type) where
  tree : K → Tree Q Y
  beats : Record Q Y K → Record Q Y K → Prop
  strict : ∀ x, IsStrictTotalOrder K fun i j =>
    beats (i, (tree i).run (view x)) (j, (tree j).run (view x))

namespace Private
variable {view : X → Q → Y} (P : Private view K)

def record (x : X) (i : K) : Record Q Y K := (i, (P.tree i).run (view x))
def before (x : X) (i j : K) := P.beats (P.record x i) (P.record x j)

variable [Fintype K]

def rank (x : X) (i : K) : ℕ := (univ.filter fun j => P.before x j i).card

theorem rank_lt (x : X) (i j : K) : P.before x i j ↔ P.rank x i < P.rank x j := by
  let : IsStrictTotalOrder K (P.before x) := P.strict x
  have inc (a b : K) (h : P.before x a b) : P.rank x a < P.rank x b := by
    apply card_lt_card
    refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _, trans_of (P.before x)
      (mem_filter.mp hk).2 h⟩, ?_⟩
    exact fun sub => irrefl_of (P.before x) a
      (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _, h⟩))).2
  refine ⟨inc i j, fun h => ?_⟩
  rcases trichotomous_of (P.before x) i j with l | rfl | r
  · exact l
  · exact (lt_irrefl _ h).elim
  · exact (h.not_ge (inc _ _ r).le).elim

theorem inj (x : X) : Function.Injective (P.rank x) := by
  let : IsStrictTotalOrder K (P.before x) := P.strict x
  intro i j eq
  rcases trichotomous_of (P.before x) i j with l | e | r
  · exact (((P.rank_lt _ _ _).mp l).ne eq).elim
  · exact e
  · exact (((P.rank_lt _ _ _).mp r).ne eq.symm).elim

variable [Nonempty K]

def least (x : X) : K := (univ.exists_min_image (P.rank x) univ_nonempty).choose

theorem first (x : X) (i : K) : P.rank x (P.least x) ≤ P.rank x i :=
  (univ.exists_min_image (P.rank x) univ_nonempty).choose_spec.2 i (mem_univ _)

def winner (x : X) := P.record x (P.least x)

theorem stable [DecidableEq Q] {x z : X}
    (h : ∀ i ∈ rows (P.winner x).2, view x i = view z i) :
    P.winner x = P.record z (P.least x) :=
  Prod.ext rfl ((P.tree (P.least x)).replay _ _ (fun i hi _ => h i hi))

variable [DecidableEq X] (C : Private (id : (X → Y) → X → Y) K)
  (decode : Record X Y K → Y)

def model : Model X Y K where
  key := C.least
  path f := rows (C.winner f).2
  out f := decode (C.winner f)
  rank := C.rank
  inj := C.inj
  least := C.first
  replay := by
    intro f g e h
    have eq : C.winner f = C.winner g := by
      unfold winner at h ⊢
      rw [e] at h ⊢
      exact Prod.ext rfl ((C.tree (C.least g)).replay _ _ h)
    rw [eq]; exact ⟨rfl,rfl⟩
  lt f g := C.beats (C.winner f) (C.winner g)
  stable := by
    intro f g a hf hg
    rw [C.stable (x := f) (z := a) hf, C.stable (x := g) (z := a) hg]
    exact C.rank_lt _ _ _

variable [Fintype X] [Fintype Y]

/-- Theorem 1, with an arbitrary initial set of free rows and no soundness hypothesis. -/
theorem stabilize (t : ℕ) (s : Finset X) (b : X → Y)
    (width : ∀ f, Near s b f → (rows (C.winner f).2 ∩ s).card ≤ t) :
    ∃ c u, Near s b c ∧ u ⊆ s ∧ s.card ≤ u.card + budget t ∧
      ∀ f, Near u c f → C.least f = C.least c ∧ decode (C.winner f) = decode (C.winner c) :=
  (C.model decode).stabilize t s b width

theorem avoidance [Nonempty Y] (t : ℕ) (width : ∀ f, (rows (C.winner f).2).card ≤ t)
    (sound : ∀ f, decode (C.winner f) ∉ Set.range f) : Fintype.card X ≤ budget t :=
  (C.model decode).avoidance (fun _ => Classical.arbitrary Y) t width sound

/-- An explicit worst-case witness for the cube-root lower bound. -/
theorem worst_case [Nonempty Y] (sound : ∀ f, decode (C.winner f) ∉ Set.range f) :
    ∃ f, Fintype.card X ≤ 202 * (rows (C.winner f).2).card ^ 3 := by
  obtain ⟨f,_,hf⟩ := univ.exists_max_image (fun f => (rows (C.winner f).2).card) univ_nonempty
  let t := (rows (C.winner f).2).card
  refine ⟨f, (C.avoidance decode t (fun g => hf g (mem_univ _)) sound).trans ?_⟩
  change budget t ≤ 202 * t ^ 3
  by_cases h : t = 0
  · simp [h, budget]
  have h₂ : t ≤ t^2 := by nlinarith
  have h₃ : t^2 ≤ t^3 := by nlinarith [Nat.mul_le_mul_right t h₂]
  linarith [budget_closed t]

#print axioms stabilize
#print axioms avoidance
#print axioms worst_case
end Private
end
end Separate
