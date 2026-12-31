module

public import DenseHCRegularFlow
public import DenseHCGlue

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V : Type} {k m D : ℕ} {R : DGraph V} {p : Labels V (Fin k)}
  {ρ ν τ α c t : ℝ}

/-- A relabelling by an injection into the old alphabet. This direction also
allows unused labels in the external premise, without assuming any lower bound
on a vacant shore. -/
structure RestrictLabels (p : Labels V (Fin k)) (q : Labels V (Fin m)) (g : Fin m → Fin k) : Prop where
  inj : Function.Injective g
  row : ∀ i, g (q.row i) = p.row i
  col : ∀ i, g (q.col i) = p.col i
  used : ∀ a, ∃ v, p.row v = g a ∨ p.col v = g a

theorem restrict_labels (p : Labels V (Fin k)) :
    ∃ m ≤ k, ∃ q g, RestrictLabels p (m := m) q g := by
  let A := {a : Fin k // ∃ v, p.row v = a ∨ p.col v = a}
  let m := Fintype.card A
  let e : A ≃ Fin m := Fintype.equivFin A
  let g := fun i => (e.symm i).val
  let q : Labels V (Fin m) := ⟨fun i => e ⟨p.row i,i,Or.inl rfl⟩,
    fun i => e ⟨p.col i,i,Or.inr rfl⟩⟩
  have inj : Function.Injective g := fun _ _ h => e.symm.injective (Subtype.ext h)
  have le := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fin,Fintype.card_fin] at le
  refine ⟨m,le,q,g,inj,?_,?_,fun a => (e.symm a).2⟩
  · intro i; simp [g,q]
  · intro i; simp [g,q]

variable {q : Labels V (Fin m)} {g : Fin m → Fin k}

theorem RestrictLabels.X (h : RestrictLabels p q g) (a : Fin m) : q.X a = p.X (g a) := by
  funext i
  unfold Labels.X
  rw [← h.row,h.inj.eq_iff]

theorem RestrictLabels.Y (h : RestrictLabels p q g) (a : Fin m) : q.Y a = p.Y (g a) := by
  funext i
  unfold Labels.Y
  rw [← h.col,h.inj.eq_iff]

variable [Fintype V]

theorem RestrictLabels.crossing (h : RestrictLabels p q g) (W : Flow V) :
    Flow.crossing W q = Flow.crossing W p := by
  apply Flow.total_congr
  intro i j
  rw [← h.row,← h.col,h.inj.ne_iff]

theorem RestrictLabels.light {W : Flow V} {κ : ℝ} (h : RestrictLabels p q g)
    (light : Flow.Light W p κ) : Flow.Light W q κ := by
  have eq : ∀ i j, (q.row i ≠ q.col j) = (p.row i ≠ p.col j) := by
    intro i j
    rw [← h.row,← h.col,h.inj.ne_iff]
  constructor
  · intro i
    refine le_trans (Finset.sum_le_sum ?_) (light.row i)
    intro j _
    split <;> split
    · exact le_rfl
    · rename_i a b; exact (b ((eq i j).mp a)).elim
    · rename_i a b; exact (a ((eq i j).mpr b)).elim
    · exact le_rfl
  · intro j
    refine le_trans (Finset.sum_le_sum ?_) (light.col j)
    intro i _
    split <;> split
    · exact le_rfl
    · rename_i a b; exact (b ((eq i j).mp a)).elim
    · rename_i a b; exact (a ((eq i j).mpr b)).elim
    · exact le_rfl

omit [Fintype V] in
theorem Partition.part_count (part : Partition R D ρ ν τ p) (ha : 0 < α)
    (deg : α * Nat.card V ≤ D) (small : 4 * ρ ≤ α) (hn : 0 < Nat.card V) :
    (k : ℝ) ≤ 2 / α := by
  have pos : (0 : ℝ) < Nat.card V := by exact_mod_cast hn
  have mult := mul_le_mul_of_nonneg_right small pos.le
  have den : α * Nat.card V ≤ 2 * ((D : ℝ) - 2 * ρ * Nat.card V) := by linarith
  have dp : 0 < (D : ℝ) - 2 * ρ * Nat.card V := by linarith [mul_pos ha pos]
  exact part.parts.trans ((div_le_div_iff₀ dp ha).mpr (by linarith))

theorem Partition.active (part : Partition R D ρ ν τ p) (hp : 0 < (D : ℝ) / k)
    (a : Fin k) (used : ∃ v, p.row v = a ∨ p.col v = a) :
    D / (k : ℝ) ≤ size (p.X a) ∧ D / (k : ℝ) ≤ size (p.Y a) := by
  have row : ∀ i, p.row i = a → D / (k : ℝ) ≤ size (p.Y a) := by
    intro i e
    have h := (part.minimum i).1
    rw [e] at h
    exact h.trans (size_mono fun _ he => he.1)
  have col : ∀ i, p.col i = a → D / (k : ℝ) ≤ size (p.X a) := by
    intro i e
    have h := (part.minimum i).2
    rw [e] at h
    exact h.trans (size_mono fun _ he => he.1)
  have ex : ∀ X : V → Prop, D / (k : ℝ) ≤ size X → ∃ i, X i := by
    intro X h
    by_contra! hn
    have z : size X = 0 := by rw [size_sum]; simp [ind,hn]
    linarith
  obtain ⟨i,ri|ci⟩ := used
  · obtain ⟨j,cj⟩ := ex _ (row i ri)
    exact ⟨col j cj,row i ri⟩
  · obtain ⟨j,rj⟩ := ex _ (col i ci)
    exact ⟨col i ci,row j rj⟩

theorem Expansion.reduce {X Y : V → Prop} {u v : ℝ}
    (h : Expansion R X Y u τ) (le : v ≤ u) : Expansion R X Y v τ := by
  intro S sub lo hi
  refine (add_le_add le_rfl le).trans ((h S sub lo hi).trans ?_)
  exact size_mono fun _ e => ⟨e.1,le.trans e.2⟩

theorem RestrictLabels.blocks (h : RestrictLabels p q g) (part : Partition R D ρ ν τ p)
    (hc : 0 < c) (hn : 0 < Nat.card V) (ht : 0 < t) (tv : t ≤ ν)
    (deg : 4 * c * Nat.card V ≤ D / (k : ℝ)) : Blocks R q c (c * t) τ := by
  have hp : 0 < (D : ℝ) / k := lt_of_lt_of_le (by positivity) deg
  have large : ∀ a, 4 * c * Nat.card V ≤ size (p.X (g a)) := fun a =>
    deg.trans (part.active hp _ (h.used a)).1
  constructor
  · intro a; rw [h.X]; exact large a
  · intro a i hi
    have he : p.row i = g a := (h.row i).symm.trans (congrArg g hi)
    rw [h.Y,← he]; exact deg.trans (part.minimum i).1
  · intro a i hi
    have he : p.col i = g a := (h.col i).symm.trans (congrArg g hi)
    rw [h.X,← he]; exact deg.trans (part.minimum i).2
  · intro a
    rw [h.X,h.Y]
    apply (part.expands _).reduce
    have le : c * Nat.card V ≤ size (p.X (g a)) + size (p.Y (g a)) := by
      linarith [large a,size_nonneg (p.Y (g a)),mul_nonneg hc.le (Nat.cast_nonneg (Nat.card V))]
    linarith only [mul_le_mul tv le (mul_nonneg hc.le (Nat.cast_nonneg _)) (ht.trans_le tv).le]

end DenseHC.Factor
