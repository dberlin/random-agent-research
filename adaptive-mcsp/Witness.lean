module

public import ColumnJoin
public import SelectorBudget
public import WindowBias
public import MaskProduct
public import SpliceBound

@[expose] public section
namespace AdaptiveMCSP
open Finset

/-- Numerical requirements on the address split, before charging the circuit.
`r` counts rows per group; the total number of rows is `G*r`. -/
structure Budget (G L r h X Y d Q : ℕ) : Prop where
  positive : 1 ≤ Q
  columns : 0 < L
  marks : 0 < h * d
  bits : G * L + Y ≤ 6 * h * d
  seeds : 16 * L * h * (4 * Q ^ 2) ≤ Y
  windows : 2 * (4 * Q ^ 2) ^ 2 * (G * r + 1) ≤ X

variable {G L r h X Y d Q : ℕ}

abbrev Address (X Y : ℕ) (P : Type) := (Fin X × Fin Y) × P

def payloadTable (P : Type) (b : Fin (X + G * r) → Bool) (s : ColumnSelector G L h Y)
    (A : ColumnPayload G L r h) (x : Address X Y P) : Bool :=
  maskProduct b (columnVector s A) x.1

/-- The population counts distinct truth tables, not descriptions. -/
theorem coherent_inj {I D : Type} [Fintype D] [Nonempty D] (f : I → D → Bool)
    (C : Finset I) (hq : 1 ≤ Q)
    (coh : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      (2 : ℤ) * (Q : ℤ)^2 * |dot univ (f a) (f b)| ≤ Fintype.card D) :
    Set.InjOn f C := by
  intro a ha b hb eq
  by_contra ne
  have bad := coh a ha b hb ne
  have sqSign (z : Bool) : sign z * sign z = 1 := by cases z <;> decide
  have self : dot univ (f b) (f b) = Fintype.card D := by simp [dot, sqSign]
  rw [eq, self, abs_of_nonneg (Int.natCast_nonneg _)] at bad
  have pos : (0 : ℤ) < Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have low : 1 ≤ (Q : ℤ)^2 := one_le_pow₀ (by exact_mod_cast hq)
  exact (not_lt_of_ge bad) (lt_mul_of_one_lt_left pos (by omega))

/-- A common window and selector, with arbitrary unused address bits. -/
theorem exists_witness (P : Type) [Fintype P] [Nonempty P] (H : Budget G L r h X Y d Q) :
    ∃ b : Fin (X + G * r) → Bool, ∃ s : ColumnSelector G L h Y,
      ∃ C : Finset (ColumnPayload G L r h),
        2 ^ (h * r * (G * L)) ≤ C.card * 2 ^ (G * L + h * r * d) ∧
        Set.InjOn (payloadTable P b s) C ∧
        ∀ a ∈ C, ∀ a' ∈ C, a ≠ a' →
          (2 : ℤ) * (Q : ℤ)^2 * |dot univ (payloadTable P b s a) (payloadTable P b s a')| ≤
            Fintype.card (Address X Y P) := by
  have hQ : 0 < Q := H.positive
  have hq : 0 < 4 * Q ^ 2 := by positivity
  have hx : 0 < X := lt_of_lt_of_le (by positivity) H.windows
  have hh : 0 < h := Nat.pos_of_ne_zero fun e => by simpa [e] using H.marks
  have hl := H.columns
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) H.seeds
  let _ : NeZero X := ⟨hx.ne'⟩
  let _ : NeZero Y := ⟨hy.ne'⟩
  obtain ⟨b, bias⟩ := exists_window_bias hq H.windows
  obtain ⟨s, C, count, sep⟩ := exists_columnCode G L r h Y d _ hq hl
    (columnSelector_union_lt_one G L h Y d _ hl hq H.bits H.seeds H.marks)
  have coh (a) (ha : a ∈ C) (a') (ha' : a' ∈ C) (ne : a ≠ a') :
      (2 : ℤ) * (Q : ℤ)^2 * |dot univ (payloadTable P b s a) (payloadTable P b s a')| ≤
        Fintype.card (Address X Y P) :=
    coherence_pad P (maskProduct_coherence b _ _ bias (sep a ha a' ha' ne) rfl)
  exact ⟨b, s, C, count, coherent_inj _ _ hQ coh, coh⟩

#check exists_witness
#print axioms exists_witness
#print axioms coherent_inj
end AdaptiveMCSP
