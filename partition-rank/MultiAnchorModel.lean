module

public import AnchorCompletion
public import RankEnvelope

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {I W F : Type*} {n : I → ℕ} [Field F] {t : ℕ}

abbrev Tuple (n : I → ℕ) := ∀ i, Option (Fin (n i))
abbrev Cell (n : I → ℕ) := Tuple n × Tuple n
abbrev Tensor (n : I → ℕ) (W F : Type*) := Cell n → Matrix W W F
abbrev Cut (n : I → ℕ) := ∀ i, Fin (n i) → Bool
abbrev Factors (n : I → ℕ) (F : Type*) := ∀ i, Option (Fin (n i)) → F

def base (n : I → ℕ) : Cell n := (fun _ => none,fun _ => none)
def clear (p : Cell n) := ∀ i, Spec (p.1 i) (p.2 i)
def insideBox (z : Cut n) (p : Cell n) := ∀ i, Side (z i) true (p.1 i) ∧ Side (z i) false (p.2 i)

theorem inside_clear {z : Cut n} {p : Cell n} (h : insideBox z p) : clear p := by
  intro i
  obtain ⟨a,b⟩ := h i
  cases e : p.1 i <;> cases d : p.2 i <;> try trivial
  rw [e] at a; rw [d] at b
  rintro rfl
  exact (show true ≠ false by decide) (Eq.trans (Eq.symm a) b)

theorem select_cut {p : Cell n} (h : clear p) : ∃ z, insideBox z p := by
  refine ⟨fun i j => decide (p.1 i = some j),fun i => ⟨?_,?_⟩⟩
  · cases e : p.1 i <;> simp [Side,e]
  · have := h i
    cases e : p.1 i <;> cases d : p.2 i <;> simp [Side,e,d,Spec] at *
    exact this

variable [Fintype I]

structure Term (n : I → ℕ) (W F : Type*) where
  a : Factors n F
  b : Factors n F
  c : W → F
  d : W → F

def Term.eval (w : Term n W F) (s : Finset I) (p : Cell n) (u v : W) :=
  (∏ i ∈ s, w.a i (p.1 i) * w.b i (p.2 i)) * w.c u * w.d v

def Presents (T : Tensor n W F) (R : Cell n → Prop) (t : ℕ) :=
  ∃ w : Fin t → Term n W F, ∀ p, R p → ∀ u v, T p u v = ∑ l, (w l).eval univ p u v

/-- Only the ordinary letters of each pair coincide. The two `none` letters
are private, as are both matrix sides. -/
def Boxes (T : Tensor n W F) (t : ℕ) :=
  ∀ X Y : ∀ i, Set (Option (Fin (n i))),
    (∀ i j, some j ∈ X i → some j ∉ Y i) → ∀ U V : Set W,
    ∃ w : Fin t → Term n W F, ∀ p : Cell n, (∀ i, p.1 i ∈ X i ∧ p.2 i ∈ Y i) →
      ∀ u ∈ U, ∀ v ∈ V, T p u v = ∑ l, (w l).eval univ p u v

theorem boxes_iff (T : Tensor n W F) : Boxes T t ↔ ∀ z, Presents T (insideBox z) t := by
  constructor
  · intro h z
    obtain ⟨w,hw⟩ := h (fun i => {x | Side (z i) true x}) (fun i => {y | Side (z i) false y})
      (fun _ _ a b => (show true ≠ false by decide) (Eq.trans (Eq.symm a) b)) Set.univ Set.univ
    exact ⟨w,fun p hp u v => hw p hp u trivial v trivial⟩
  intro h X Y hd U V
  let z : Cut n := fun i j => decide (some j ∈ X i)
  obtain ⟨w,hw⟩ := h z
  refine ⟨w,fun p hp u _ v _ => hw p (fun i => ⟨?_,?_⟩) u v⟩
  · have hx := (hp i).1
    cases e : p.1 i <;> simp [Side,z,e] at hx ⊢
    exact hx
  · have hy := (hp i).2
    cases e : p.2 i <;> simp [Side,z,e] at hy ⊢
    exact fun hx => hd _ _ hx hy

theorem Presents.of_index {T : Tensor n W F} {R : Cell n → Prop} {J : Type*} [Fintype J]
    (w : J → Term n W F) (h : ∀ p, R p → ∀ u v, T p u v = ∑ l, (w l).eval univ p u v) :
    Presents T R (Fintype.card J) := by
  let e := (Fintype.equivFin J).symm
  exact ⟨w ∘ e,fun p hp u v => (h p hp u v).trans (Equiv.sum_comp e
    (fun l => (w l).eval univ p u v)).symm⟩

theorem Presents.boxes {T : Tensor n W F} (h : Presents T clear t) : Boxes T t := by
  obtain ⟨w,hw⟩ := h
  exact (boxes_iff T).mpr fun _ => ⟨w,fun p hp => hw p (inside_clear hp)⟩

abbrev Coord (n : I → ℕ) (W : Type*) := {p : Cell n // clear p} × W × W

def project {K : Type*} [Field K] (φ : F →+* K) (T : Tensor n W F) (x : Coord n W) :=
  φ (T x.1.val x.2.1 x.2.2)

def words (w : Fin t → Term n W F) (x : Coord n W) :=
  ∑ l, (w l).eval univ x.1.val x.2.1 x.2.2

open MvPolynomial in
def BorderAt (T : Tensor n W F) (t : ℕ) :=
  ∀ q : MvPolynomial (Coord n W) (AlgebraicClosure F),
    (∀ w : Fin t → Term n W (AlgebraicClosure F), eval (words w) q = 0) →
    eval (project (algebraMap F (AlgebraicClosure F)) T) q = 0

theorem Presents.border {T : Tensor n W F} (h : Presents T clear t) : BorderAt T t := by
  obtain ⟨w,hw⟩ := h
  let φ := algebraMap F (AlgebraicClosure F)
  let b (l : Fin t) : Term n W (AlgebraicClosure F) :=
    ⟨fun i x => φ ((w l).a i x),fun i y => φ ((w l).b i y),φ ∘ (w l).c,φ ∘ (w l).d⟩
  have e : project φ T = words b := by
    funext x
    simp only [project,hw _ x.1.property,words,b,Term.eval,map_sum,map_mul,map_prod,Function.comp_apply]
  intro q hq
  exact (congrArg (fun f => MvPolynomial.eval f q) e).trans (hq b)

variable [Fintype W]

theorem exists_presentation (T : Tensor n W F) : ∃ t, Presents T clear t := by
  let J := Cell n × W
  let w (l : J) : Term n W F :=
    ⟨fun i x => if x = l.1.1 i then 1 else 0,fun i x => if x = l.1.2 i then 1 else 0,
      fun u => if u = l.2 then 1 else 0,T l.1 l.2⟩
  refine ⟨_,Presents.of_index w ?_⟩
  intro p _ u v
  rw [sum_eq_single (p,u)]
  · simp [w,Term.eval]
  · rintro ⟨⟨x,y⟩,r⟩ _ ne
    by_cases e : u = r
    · subst r
      have bad : ¬ ∀ i, p.1 i = x i ∧ p.2 i = y i := fun h => ne
        (Prod.ext (Prod.ext (funext fun i => (h i).1.symm) (funext fun i => (h i).2.symm)) rfl)
      obtain ⟨i,hi⟩ := not_forall.mp bad
      unfold Term.eval
      rw [prod_eq_zero (mem_univ i) (by simp [w]; tauto),zero_mul,zero_mul]
    · simp [w,Term.eval,e]
  · simp

def essentialRank (T : Tensor n W F) := Nat.find (exists_presentation T)

theorem essential_spec (T : Tensor n W F) : Presents T clear (essentialRank T) :=
  Nat.find_spec (exists_presentation T)

def disjointRank (T : Tensor n W F) := Nat.find (show ∃ t, Boxes T t from ⟨_,(essential_spec T).boxes⟩)

def borderRank (T : Tensor n W F) := Nat.find (show ∃ t, BorderAt T t from ⟨_,(essential_spec T).border⟩)

theorem border_spec (T : Tensor n W F) : BorderAt T (borderRank T) :=
  Nat.find_spec (show ∃ t, BorderAt T t from ⟨_,(essential_spec T).border⟩)

theorem border_le (T : Tensor n W F) : borderRank T ≤ essentialRank T :=
  Nat.find_min' _ (essential_spec T).border

theorem disjoint_spec (T : Tensor n W F) : Boxes T (disjointRank T) :=
  Nat.find_spec (show ∃ t, Boxes T t from ⟨_,(essential_spec T).boxes⟩)

variable [DecidableEq W]

def Full (T : Tensor n W F) := (T (base n)).det ≠ 0 ∧ disjointRank T ≤ Fintype.card W

theorem anchor_bound {T : Tensor n W F} (h : (T (base n)).det ≠ 0) :
    Fintype.card W ≤ disjointRank T := by
  obtain ⟨w,e⟩ := (boxes_iff T).mp (disjoint_spec T) (fun _ _ => false)
  let A : Matrix W (Fin (disjointRank T)) F := of fun u l =>
    (∏ i, (w l).a i none * (w l).b i none) * (w l).c u
  let B : Matrix (Fin (disjointRank T)) W F := of fun l => (w l).d
  have eq : A * B = T (base n) := by
    ext u v
    exact (e _ (show insideBox _ (base n) from fun _ => ⟨trivial,trivial⟩) u v).symm
  have b := (rank_mul_le_left A B).trans (rank_le_card_width A)
  rwa [eq,rank_of_det_ne_zero h,Fintype.card_fin] at b

theorem Full.eq {T : Tensor n W F} (h : Full T) : disjointRank T = Fintype.card W :=
  le_antisymm h.2 (anchor_bound h.1)

end Anchor.Multi
end
