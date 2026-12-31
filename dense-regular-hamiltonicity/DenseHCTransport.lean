module

public import DenseHCCounts

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V U : Type}

/-- A shore with at most `e` places unavailable. -/
structure Shore (X : V → Prop) (f : U → V) (e : ℝ) : Prop where
  inj : Function.Injective f
  inside : ∀ i, X (f i)
  lost : size X ≤ Nat.card U + e

variable [Fintype V] {X Y : V → Prop} {f g : U → V} {e : ℝ}

theorem Shore.restrict (h : Shore X f e) (P : V → Prop) :
    size (fun i => X i ∧ P i) ≤ size (fun j => P (f j)) + e := by
  let Z := fun i => ∃ j : U, True ∧ f j = i
  have hz : size Z = Nat.card U := (size_image h.inj (fun _ => True)).trans (size_all U)
  have hz' : size (fun i => X i ∧ Z i) = size Z := by
    apply size_eq
    intro i
    refine ⟨And.right, ?_⟩
    rintro ⟨j,_,rfl⟩
    exact ⟨h.inside j,j,trivial,rfl⟩
  have hmiss : size (fun i => X i ∧ ¬ Z i) ≤ e := by
    have he := size_partition X Z
    rw [hz', hz] at he
    linarith [h.lost]
  have hval : size (fun i => Z i ∧ P i) = size (fun j => P (f j)) := by
    exact (size_pull h.inj (fun _ => True) P).trans (size_eq fun _ => ⟨And.right, fun h => ⟨trivial,h⟩⟩)
  rw [← hval]
  refine le_trans ?_ (add_le_add le_rfl hmiss)
  apply size_union_le
  intro i hi
  by_cases hzi : Z i
  · exact Or.inl ⟨hzi, hi.2⟩
  · exact Or.inr ⟨hi.1, hzi⟩

def quotientGraph (R : DGraph V) (f g : U → V) : DGraph U :=
  fun i j => i ≠ j ∧ R (f i) (g j)

variable [Fintype U]
theorem quotient_degrees {R : DGraph V} {a : ℝ} (hx : Shore X f e) (hy : Shore Y g e)
    (ho : ∀ i, X i → a ≤ outTo R i Y) (hi : ∀ j, Y j → a ≤ inFrom R j X) (i : U) :
    a - e - 1 ≤ Nat.card {j // quotientGraph R f g i j} ∧
    a - e - 1 ≤ Nat.card {j // quotientGraph R f g j i} := by
  constructor
  · have he := (ho _ (hx.inside i)).trans (hy.restrict (R (f i)))
    have hd := size_delete (fun j => R (f i) (g j)) i
    have eq : size (fun j => j ≠ i ∧ R (f i) (g j)) =
        (Nat.card {j // quotientGraph R f g i j} : ℝ) :=
      size_eq (Y := quotientGraph R f g i) fun _ => and_congr ne_comm Iff.rfl
    rw [eq] at hd
    linarith
  · have he := (hi _ (hy.inside i)).trans (hx.restrict (fun j => R j (g i)))
    have hd := size_delete (fun j => R (f j) (g i)) i
    exact le_trans (by linarith) hd

/-- The tested set is a set of ends, lifted into the original row shore. The
only loss in its contribution to a surviving column is the forbidden loop. -/
theorem quotient_expands {R : DGraph V} {a b τ τ' : ℝ} (hx : Shore X f e)
    (hy : Shore Y g e) (hex : Expansion R X Y a τ)
    (range : τ * size X ≤ τ' * Nat.card U) (gain : b + e ≤ a) (threshold : b + 1 ≤ a) :
    Expansion (quotientGraph R f g) (fun _ => True) (fun _ => True) b τ' := by
  intro S _ hlo hhi
  rw [size_all] at hlo hhi
  let T := fun v => ∃ i, S i ∧ f i = v
  have ht : size T = size S := size_image hx.inj S
  have adj : ∀ v, T v → X v := by rintro _ ⟨i,_,rfl⟩; exact hx.inside i
  have top : size T ≤ (1 - τ) * size X := by
    have he : (Nat.card U : ℝ) ≤ size X := by
      rw [← size_all U]
      exact size_le_inj f (fun i _ => hx.inside i) hx.inj.injOn
    rw [ht]; linarith
  have haveGrowth := hex T adj (ht.symm ▸ range.trans hlo) top
  have near := haveGrowth.trans (hy.restrict (fun j => a ≤ inFrom R j T))
  rw [ht] at near
  have strong : size S + b ≤ size (fun j => a ≤ inFrom R (g j) T) := by linarith
  apply strong.trans
  apply size_mono
  intro j hj
  refine ⟨trivial, ?_⟩
  have same : inFrom R (g j) T = size (fun i => S i ∧ R (f i) (g j)) :=
    size_pull hx.inj S (fun v => R v (g j))
  rw [same] at hj
  have hd := size_delete (fun i => S i ∧ R (f i) (g j)) j
  refine le_trans (by linarith : b ≤ size (fun i => S i ∧ R (f i) (g j)) - 1) ?_
  exact hd.trans (size_mono fun _ h => ⟨h.2.1, h.1, h.2.2⟩)

theorem quotient_hamiltonian (lp : LPY42) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ τ' : ℝ, 0 < τ' → τ' ≤ t → ∀ ν' : ℝ, 0 < ν' → ν' ≤ τ' →
    ∃ m : ℕ, ∀ {V U : Type} [Fintype V] [Fintype U] {X Y : V → Prop}
      {f g : U → V} {e a d τ : ℝ} {R : DGraph V},
      m ≤ Nat.card U → Shore X f e → Shore Y g e → Expansion R X Y a τ →
      (∀ i, X i → d ≤ outTo R i Y) → (∀ i, Y i → d ≤ inFrom R i X) →
      τ * size X ≤ τ' * Nat.card U → ν' * Nat.card U + e ≤ a → ν' * Nat.card U + 1 ≤ a →
      γ * Nat.card U ≤ d - e - 1 → Hamiltonian (quotientGraph R f g) := by
  obtain ⟨t,ht,h⟩ := lp γ hγ hγ'
  refine ⟨t,ht,?_⟩
  intro τ' hτ ht' ν' hν hν'
  obtain ⟨m,hm⟩ := h τ' hτ ht' ν' hν hν'
  refine ⟨m,?_⟩
  intro V U _ _ X Y f g e a d τ R hn hx hy hex ho hi hr hg hb hd
  apply hm U hn _ ⟨fun _ he => he.1 rfl, by simp⟩ (quotient_expands hx hy hex hr hg hb)
  intro i
  obtain ⟨o,i'⟩ := quotient_degrees hx hy ho hi i
  exact ⟨hd.trans o, hd.trans i'⟩

end DenseHC.Factor
