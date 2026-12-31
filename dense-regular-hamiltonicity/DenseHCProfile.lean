module

public import DenseHCDeficit
public import DenseHCRich

@[expose] public section

namespace DenseHC.Factor.Profile
open Finset
open scoped Classical

variable {V I A : Type} [Fintype V] {L : ℕ} {S : Finset V} {f g : V → A}

/-- Truncation leaves a spare singleton after every legal support embedding. -/
def Same (f g : V → A) (L : ℕ) : Prop :=
  ∀ a, min ((univ.filter fun i => f i = a).card) (2 * L + 1) =
       min ((univ.filter fun i => g i = a).card) (2 * L + 1)

theorem Same.symm (h : Same f g L) : Same g f L := fun i => (h i).symm

theorem Same.permute (h : Same f g L) (e : Equiv.Perm V) : Same f (g ∘ e) L := by
  intro a
  apply (h a).trans
  congr 1
  have eq : size (fun i => g (e i) = a) = size (fun i => g i = a) :=
    congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)))
  rw [size_filter,size_filter] at eq
  exact (Nat.cast_injective (R := ℝ) eq).symm

theorem Same.spare (h : Same f g L) (small : S.card ≤ 2 * L)
    (onS : ∀ i ∈ S, g i = f i) (i : V) (hi : i ∉ S) : ∃ j ∉ S, g j = f i := by
  let B := S.filter fun j => f j = f i
  let X := univ.filter fun j => f j = f i
  let Y := univ.filter fun j => g j = f i
  have lt : B.card < X.card := by
    apply card_lt_card
    constructor
    · exact fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · exact fun h' => hi (mem_filter.mp (h' (mem_filter.mpr ⟨mem_univ _,rfl⟩))).1
  have le : B.card ≤ 2 * L := (card_filter_le _ _).trans small
  have eq : min X.card (2 * L + 1) = min Y.card (2 * L + 1) := h _
  by_contra hn
  have sub : Y ⊆ B := by
    intro j hj
    have e := (mem_filter.mp hj).2
    have sj : j ∈ S := Classical.byContradiction fun h' => hn ⟨j,h',e⟩
    exact mem_filter.mpr ⟨sj,(onS j sj).symm.trans e⟩
  have bound := card_le_card sub
  omega

theorem Same.embed (h : Same f g L) (small : S.card ≤ 2 * L) :
    ∃ e : Equiv.Perm V, ∀ i ∈ S, g (e i) = f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert i S hi ih =>
    have le : S.card ≤ 2 * L := (card_le_card (subset_insert i S)).trans small
    obtain ⟨e,he⟩ := ih le
    obtain ⟨j,hj,eq⟩ := (h.permute e).spare le he i hi
    refine ⟨(Equiv.swap i j).trans e,?_⟩
    intro x hx
    rcases mem_insert.mp hx with hxi|old
    · subst x
      simpa using eq
    · have xi : x ≠ i := fun e => hi (e ▸ old)
      have xj : x ≠ j := fun e => hj (e ▸ old)
      simpa [Equiv.swap_apply_of_ne_of_ne xi xj] using he x old

/-- The only untruncated information needed is the bounded signed imbalance
at each label. Positive and negative parts are stored separately. -/
noncomputable def rows (p : Labels V I) (a : I) := (univ.filter (p.X a)).card
noncomputable def cols (p : Labels V I) (a : I) := (univ.filter (p.Y a)).card

def SameDefect (p q : Labels V I) : Prop :=
  ∀ a, size (p.X a) - size (p.Y a) = size (q.X a) - size (q.Y a)

def pull (q : Labels V I) (e : Equiv.Perm V) : Labels V I := ⟨q.row ∘ e,q.col ∘ e⟩

omit [Fintype V] in
theorem SameDefect.pullback {p q : Labels V I} (h : SameDefect p q) (e : Equiv.Perm V) :
    SameDefect p (pull q e) := by
  have eq : ∀ P : V → Prop, size P = size (fun i => P (e i)) := by
    intro P
    symm
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)))
  intro a
  exact (h a).trans (congrArg₂ (· - ·) (eq (q.X a)) (eq (q.Y a)))

variable {p q : Labels V I} {F : DGraph V}

theorem carry_balance (same : SameDefect p q) (hf : Partial F) (bal : Balanced p F)
    (matchS : ∀ i ∈ support F, q.row i = p.row i ∧ q.col i = p.col i) : Balanced q F := by
  have eq : ∀ (P : I → I → Prop), tally F (fun i j => P (q.row i) (q.col j)) =
      tally F (fun i j => P (p.row i) (p.col j)) := by
    intro P
    apply size_eq
    rintro ⟨i,j⟩
    apply and_congr_right
    intro e
    have hi := (matchS i (mem_filter.mpr ⟨mem_univ _,fun h => h.1 _ e⟩)).1
    have hj := (matchS j (mem_filter.mpr ⟨mem_univ _,fun h => h.2 _ e⟩)).2
    change P (q.row i) (q.col j) ↔ P (p.row i) (p.col j)
    rw [hi,hj]
  apply (balanced_iff _ _).mpr
  intro a
  have old := (balanced_iff _ _).mp bal a
  unfold charge at old ⊢
  rw [deficit_cut hf] at old ⊢
  rw [eq (fun i j => i = a ∧ ¬ j = a),eq (fun i j => ¬ i = a ∧ j = a)]
  exact (congrArg (fun z => z - tally F (fun i j => p.row i = a ∧ ¬ p.col j = a) +
    tally F (fun i j => ¬ p.row i = a ∧ p.col j = a)) (same a).symm).trans old

theorem carry_wire (wire : Wired p F) (small : (support F).card ≤ 2 * L)
    (same : Same f g L) (onS : ∀ i ∈ support F, g i = f i)
    (types : ∀ i j, g j = f i → q.row j = p.row i ∧ q.col j = p.col i) : Wired q F := by
  intro P B along ends starts
  let C := fun i => if Isolate F i then B (p.row i) else P i
  have outside : ∀ i, i ∉ support F ↔ Isolate F i := by intro i; simp [support]
  have inside : ∀ i, i ∈ support F → (C i ↔ P i) := by
    intro i hi
    simp [C,(mem_filter.mp hi).2]
  have step : ∀ i j, F i j → (C i ↔ C j) := by
    intro i j e
    have hi := inside i (mem_filter.mpr ⟨mem_univ _,fun h => h.1 _ e⟩)
    have hj := inside j (mem_filter.mpr ⟨mem_univ _,fun h => h.2 _ e⟩)
    exact hi.trans ((along _ _ e).trans hj.symm)
  have er : ∀ i, EndRow F i → (C i ↔ B (p.row i)) := by
    intro i he
    by_cases hi : i ∈ support F
    · rw [← (types i i (onS i hi)).1]
      exact (inside _ hi).trans (ends _ he)
    · simp [C,(outside i).mp hi]
  have sc : ∀ i, StartCol F i → (C i ↔ B (p.col i)) := by
    intro i he
    by_cases hi : i ∈ support F
    · rw [← (types i i (onS i hi)).2]
      exact (inside _ hi).trans (starts _ he)
    obtain ⟨j,hj,eq⟩ := same.spare small onS i hi
    have iso := (outside _).mp hj
    rw [← (types i j eq).2,er _ ((outside _).mp hi).1,← (types i j eq).1]
    exact (ends _ iso.1).symm.trans (starts _ iso.2)
  have lift : ∀ i, ∃ j, P i ↔ C j := by
    intro i
    by_cases hi : i ∈ support F
    · exact ⟨i,(inside i hi).symm⟩
    obtain ⟨j,hj,eq⟩ := same.symm.spare small (fun v hv => (onS v hv).symm) i hi
    refine ⟨j,?_⟩
    rw [er _ ((outside _).mp hj).1,← (types j i eq.symm).1]
    exact ends _ ((outside _).mp hi).1
  intro i j hi
  obtain ⟨x,hx⟩ := lift i
  obtain ⟨y,hy⟩ := lift j
  exact hy.mpr (wire C B step er sc x y (hx.mp hi))

end DenseHC.Factor.Profile
