module

public import DenseHCRecoverPairs
public import DenseHCHalve

@[expose] public section

namespace DenseHC.Factor.Pool
open Approx Sample Finset
open scoped Classical

variable {V I J : Type} {c : ℝ}

noncomputable def mismatch (P Q : V → Prop) := size (fun i => ¬ (P i ↔ Q i))

noncomputable def err (B : DGraph V) (p : Labels V I) (i : V) := mismatch (B i) (p.Y (p.row i))

def Sized (p : Labels V I) (c : ℝ) := (∀ a, 4*c*Nat.card V ≤ size (p.X a)) ∧
  (∀ a, 4*c*Nat.card V ≤ size (p.Y a))

theorem mismatch_symm (P Q : V → Prop) : mismatch P Q = mismatch Q P :=
  size_eq fun _ => not_congr Iff.comm

variable [Fintype V] {p : Labels V I} {B : DGraph V}

theorem mismatch_triangle (P Q R : V → Prop) : mismatch P R ≤ mismatch P Q + mismatch Q R := by
  apply size_union_le
  intro i ne
  exact or_iff_not_imp_left.mpr fun h h' => ne ((not_not.mp h).trans h')

theorem error_sum (B : DGraph V) (p : Labels V I) : (∑ i, err B p i) = distance B (Walk.agrees p) := by
  apply sum_congr rfl
  intro i _
  exact size_eq fun j => by simp [Walk.agrees,Labels.Y,eq_comm]

variable [Nonempty V]

theorem similar (cp : 0 < c) (large : Sized p c) {P Q : V → Prop} {a b : I}
    (e : mismatch P (p.Y a) ≤ c / 4 * Nat.card V)
    (d : mismatch Q (p.Y b) ≤ c / 4 * Nat.card V) :
    mismatch P Q < c * Nat.card V ↔ a = b := by
  have positive := mul_pos cp (denominator V)
  constructor
  · intro close
    by_contra ne
    have sep : size (p.Y a) ≤ mismatch (p.Y a) (p.Y b) := by
      apply size_mono; intro v eq ha; exact ne (Eq.trans (Eq.symm eq) (ha.mp eq))
    rw [mismatch_symm] at e
    linarith only [mismatch_triangle (p.Y a) P (p.Y b),mismatch_triangle P Q (p.Y b),
      e,d,close,large.2 a,sep,positive]
  · rintro rfl
    rw [mismatch_symm] at d
    linarith only [mismatch_triangle P (p.Y a) Q,e,d,positive]

noncomputable def near (B : DGraph V) (t : J → V) (c : ℝ) : J × J → Bool :=
  fun z => decide (mismatch (B (t z.1)) (B (t z.2)) < c * Nat.card V)

def Fits (z : J × J → Bool) (f : J → I) := Function.Surjective f ∧
  ∀ i j, z (i,j) = true ↔ f i = f j

variable [Nonempty I]

noncomputable def name (z : J × J → Bool) : J → I :=
  if h : ∃ f : J → I, Fits z f then Classical.choose h else fun _ => Classical.choice inferInstance

noncomputable def pick (P : I → Prop) : I :=
  if h : ∃ a, P a then Classical.choose h else Classical.choice inferInstance

theorem pick_ok {P : I → Prop} {a : I} (h : ∀ i, P i ↔ i = a) : pick P = a := by
  have yes : ∃ i, P i := ⟨a,(h a).mpr rfl⟩
  rw [pick,dite_eq_left yes]
  exact (h _).mp (Classical.choose_spec yes)

noncomputable def decode (z : J × J → Bool) (y : J → Bool) : I :=
  pick (fun a => ∀ i, y i = true ↔ (name z : J → I) i = a)

noncomputable def template (B : DGraph V) (t : J → V) (c : ℝ) : V → I :=
  fun v => decode (near B t c) (fun i => decide (B (t i) v))

variable [Fintype I]

theorem name_perm {z : J × J → Bool} {f : J → I} (h : Fits z f) :
    ∃ π : Equiv.Perm I, ∀ i, name z i = π (f i) := by
  have hit : ∃ g : J → I, Fits z g := ⟨f,h⟩
  have other : Fits z (name z : J → I) := by rw [name,dite_eq_left hit]; exact Classical.choose_spec hit
  choose k hk using h.1
  let g := fun a => (name z : J → I) (k a)
  have inj : Function.Injective g := by
    intro a b eq
    have e := (h.2 _ _).mp ((other.2 (k a) (k b)).mpr eq)
    rwa [hk,hk] at e
  refine ⟨Equiv.ofBijective g ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun i => ?_⟩
  exact (other.2 i (k (f i))).mp ((h.2 _ _).mpr (hk _).symm)

omit [Fintype I] in
theorem decode_ok {f : J → I} (onto : Function.Surjective f) {z : J × J → Bool}
    {π : Equiv.Perm I} (names : ∀ i, name z i = π (f i)) {y : J → Bool} {a : I}
    (h : ∀ i, y i = true ↔ f i = a) : decode z y = π a := by
  apply pick_ok
  intro b
  constructor
  · intro ok
    obtain ⟨i,hi⟩ := onto a
    exact ((ok i).mp ((h i).mpr hi)).symm.trans ((names i).trans (congrArg π hi))
  · rintro rfl i
    rw [h,names,Equiv.apply_eq_iff_eq]

variable [Fintype J]

theorem template_error (cp : 0 < c) (large : Sized p c) {t : J → V}
    (onto : Function.Surjective (p.row ∘ t)) {z : ℝ} (small : z ≤ c / 4)
    (good : ∀ i, err B p (t i) ≤ z * Nat.card V) :
    ∃ π : Equiv.Perm I, errors (template B t c) (π ∘ p.col) ≤ Nat.card J * (z * Nat.card V) := by
  have close (i : J) := (good i).trans (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))
  have fit : Fits (near B t c) (p.row ∘ t) := by
    refine ⟨onto,?_⟩
    intro i j
    exact decide_eq_true_iff.trans (similar cp large (close i) (close j))
  obtain ⟨π,he⟩ := name_perm fit
  let P := fun i v => ¬ (B (t i) v ↔ p.Y (p.row (t i)) v)
  refine ⟨π,le_trans (size_union_family P ?_) ?_⟩
  · intro v err
    by_contra! all
    apply err
    refine decode_ok onto he (fun i => ?_)
    have agree : B (t i) v ↔ p.Y (p.row (t i)) v := Classical.byContradiction (all i)
    exact decide_eq_true_iff.trans (agree.trans eq_comm)
  · have le := sum_le_sum (s := univ) fun i _ => good i
    rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at le
    exact le

/-- Once the column labels have a common orientation, every accurate row
has exactly one close class mask. -/
noncomputable def decodeRows (B : DGraph V) (g : V → I) (c : ℝ) : V → I :=
  fun i => pick (fun a => mismatch (B i) (fun v => g v = a) < c * Nat.card V)

omit [Fintype I] in
theorem decodeRows_ok (cp : 0 < c) (large : Sized p c) {g : V → I} {π : Equiv.Perm I}
    (fit : errors g (π ∘ p.col) ≤ c / 4 * Nat.card V) :
    errors (decodeRows B g c) (π ∘ p.row) ≤ size (fun i => c / 4 * Nat.card V < err B p i) := by
  apply size_mono
  intro i diff
  by_contra h
  apply diff
  apply pick_ok
  intro a
  have close : mismatch (fun v => g v = a) (p.Y (π.symm a)) ≤ c / 4 * Nat.card V := by
    refine (size_mono ?_).trans fit
    intro v ne eq
    apply ne
    change g v = a ↔ p.col v = π.symm a
    rw [eq]
    exact π.eq_symm_apply.symm
  exact (similar cp large (le_of_not_gt h) close).trans (by simp [Function.comp,π.eq_symm_apply,eq_comm])

end DenseHC.Factor.Pool
