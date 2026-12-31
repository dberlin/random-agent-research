module

public import DenseHCRowSampler
public import DenseHCBranch

@[expose] public section

namespace DenseHC.Factor.Pool
open Sample Finset
open scoped Classical

variable {V I J : Type} [Fintype V] [Fintype J]

def Large (f : V → I) (a : ℝ) := ∀ i, 10 * a * Nat.card V ≤ size (fun v => f v = i)

abbrev Core (J I : Type) := (J → Bool) × (J → Equiv.Perm I)
abbrev Check (J I : Type) := (J × Equiv.Perm I) × (J × Equiv.Perm I)

def Compatible (z : Check J I → Bool) (h : Core J I) :=
  size (fun i => h.1 i ≠ true) ≤ Nat.card J / (4 : ℝ) ∧
    ∀ i j, h.1 i = true → h.1 j = true → z ((i,h.2 i),(j,h.2 j)) = true

noncomputable def select (z : Check J I → Bool) : Core J I :=
  if h : ∃ d, Compatible z d then Classical.choose h else (fun _ => false,fun _ => Equiv.refl I)

noncomputable def vote [Nonempty I] (z : Check J I → Bool) (input : J → I) : I :=
  let counts := fun x => size (fun i => (select z).2 i (input i) = x)
  if h : ∃ x, Nat.card J / (2 : ℝ) < counts x then Classical.choose h else Classical.choice inferInstance

omit [Fintype V] in
theorem vote_correct [Nonempty I] (z : Check J I → Bool) (input : J → I) (x : I)
    (h : size (fun i => (select z).2 i (input i) ≠ x) < Nat.card J / (2 : ℝ)) : vote z input = x := by
  have sum := size_partition (fun _ : J => True) (fun i => (select z).2 i (input i) = x)
  simp only [true_and,size_all] at sum
  have hit : ∃ y, Nat.card J / (2 : ℝ) < size (fun i => (select z).2 i (input i) = y) :=
    ⟨x,by linarith⟩
  unfold vote
  dsimp only
  rw [dite_eq_left hit]
  by_contra ne
  have le : size (fun i => (select z).2 i (input i) = Classical.choose hit) ≤
      size (fun i => (select z).2 i (input i) ≠ x) := size_mono fun _ hi e => ne (hi.symm.trans e)
  exact (not_lt_of_ge le) (h.trans (Classical.choose_spec hit))

noncomputable def checks (q : J → V → I) (a : ℝ) : Check J I → Bool := fun z =>
  decide (errors (z.1.2 ∘ q z.1.1) (z.2.2 ∘ q z.2.1) < 5 * a * Nat.card V)

noncomputable def reduce [Nonempty I] (q : J → V → I) (a : ℝ) : V → I :=
  fun v => vote (checks q a) (fun i => q i v)

variable {a : ℝ} {f : V → I} {q : J → V → I} {σ : J → Equiv.Perm I}

omit [Fintype J] in
theorem separate (large : Large f a) (g h : Equiv.Perm I) (ne : g ≠ h) :
    10 * a * Nat.card V ≤ errors (g ∘ f) (h ∘ f) := by
  have diff : ∃ i, g i ≠ h i := by
    by_contra! no; exact ne (Equiv.ext no)
  obtain ⟨i,hi⟩ := diff
  exact (large i).trans (size_mono fun v hv e => hi (by simpa [Function.comp,hv] using e))

omit [Fintype J] [Fintype V] in
theorem orient (g : Equiv.Perm I) (f h : V → I) : errors (g ∘ f) (g ∘ h) = errors f h :=
  size_eq (by intro v; simp)

/-- A constant-size alternative to a pivot: jointly orient any compatible
three-quarters subset. The finite search reads only the pairwise bits. -/
theorem align [Nonempty V] [Nonempty J] [Nonempty I] (ap : 0 < a) (large : Large f a)
    (good : J → Prop) (few : size (fun i => ¬ good i) ≤ Nat.card J / (10 : ℝ))
    (ok : ∀ i, good i → errors (q i) (σ i ∘ f) ≤ 2 * a * Nat.card V) :
    ∃ π : Equiv.Perm I, ∀ v,
      size (fun i => q i v ≠ σ i (f v)) ≤ Nat.card J / (10 : ℝ) → reduce q a v = π (f v) := by
  have np := denominator V
  have jp := denominator J
  let z := checks q a
  have existsC : ∃ h, Compatible z h := by
    refine ⟨(fun i => decide (good i),fun i => (σ i).symm),?_,?_⟩
    · simp only [ne_eq,decide_eq_true_eq]; linarith
    · intro i j hi hj
      have correct (k : J) (hk : good k) : errors ((σ k).symm ∘ q k) f ≤ 2 * a * Nat.card V := by
        refine le_trans (size_mono ?_) (ok k hk)
        intro v ne e; exact ne (by simp [Function.comp,e])
      have a₁ := correct i (of_decide_eq_true hi)
      have a₂ := correct j (of_decide_eq_true hj)
      rw [errors_symm] at a₂
      apply decide_eq_true
      exact (errors_triangle _ f _).trans_lt (by linarith only [a₁,a₂,mul_pos ap np])
  let h := select z
  have qual : Compatible z h := by
    unfold h select; rw [dite_eq_left existsC]; exact Classical.choose_spec existsC
  have witness : ∃ i, h.1 i = true ∧ good i := by
    by_contra no
    have small : size (fun _ : J => True) ≤ size (fun i => h.1 i ≠ true) + size (fun i => ¬ good i) :=
      size_union_le fun i _ => or_iff_not_imp_left.mpr fun t g => no ⟨i,not_not.mp t,g⟩
    rw [size_all] at small
    linarith only [small,qual.1,few,jp]
  obtain ⟨i,sel,gi⟩ := witness
  let π := fun j => (σ j).trans (h.2 j)
  have prox (j : J) (gj : good j) : errors (h.2 j ∘ q j) (π j ∘ f) ≤ 2 * a * Nat.card V :=
    (orient (h.2 j) (q j) (σ j ∘ f)).le.trans (ok j gj)
  have sync (j : J) (sj : h.1 j = true) (gj : good j) : π i = π j := by
    by_contra ne
    have dist : errors (h.2 i ∘ q i) (h.2 j ∘ q j) < 5 * a * Nat.card V :=
      of_decide_eq_true (qual.2 i j sel sj)
    have left := prox i gi
    rw [errors_symm] at left
    have tri := errors_triangle (π i ∘ f) (h.2 i ∘ q i) (π j ∘ f)
    have tri' := errors_triangle (h.2 i ∘ q i) (h.2 j ∘ q j) (π j ∘ f)
    linarith only [separate large _ _ ne,tri,tri',left,prox j gj,dist,mul_pos ap np]
  refine ⟨π i,fun v hv => vote_correct _ _ _ ?_⟩
  let bad := fun j => h.1 j ≠ true ∨ ¬ good j
  have le : size bad ≤ size (fun i => h.1 i ≠ true) + size (fun i => ¬ good i) :=
    size_union_le fun _ e => e
  have cmp : size (fun j => h.2 j (q j v) ≠ π i (f v)) ≤ size bad + size (fun j => q j v ≠ σ j (f v)) := by
    apply size_union_le
    intro j diff
    by_cases e : bad j
    · exact Or.inl e
    unfold bad at e
    have both : h.1 j = true ∧ good j := ⟨not_not.mp fun a => e (Or.inl a),not_not.mp fun b => e (Or.inr b)⟩
    exact Or.inr fun eq => diff (by rw [eq,sync j both.1 both.2]; rfl)
  exact cmp.trans_lt (by linarith only [few,qual.1,hv,le,jp])

end DenseHC.Factor.Pool
