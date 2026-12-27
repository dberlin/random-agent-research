module

public import ThreeSATStep
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace ThreeSAT
variable {V : Type} {A B : Finset V} {F : Fn V}
namespace Circuit
variable {C : Circuit A F} {g w h : Node V}

/-- A first non-bottom gate is enough. Both its inputs are variables or bottom
nodes, and at least one is a bottom node. No unfolding into a formula is needed. -/
theorem first_high (C : Circuit A F) (m : Mixed A F) :
    ∃ g h, C.Bottom g ∧ C.Edge g h ∧ ∀ w, C.Edge w h → (∃ x, w = .inl x) ∨ C.Bottom w := by
  have start : ∃ j ∈ C.gates, ¬C.Bottom j := by
    rcases C.output.rep with ⟨b, hb⟩ | ⟨j, hj, o, he⟩
    · obtain ⟨t, u, _, n⟩ := m.vary (Finset.empty_subset _) (by simp) (fun _ => false)
      exact (n ((congrFun hb t).trans (congrFun hb u).symm)).elim
    · rcases hj with ⟨x, hx, rfl⟩ | hj
      · exact (C.notOut_input m hx o (congrFun he)).elim
      · exact ⟨j, hj, fun h => h.notOut m o (congrFun he)⟩
  obtain ⟨h, hh, nh⟩ := start
  induction h using (measure level).wf.induction with
  | h h ih =>
    by_cases low : ∀ w, C.Edge w h → (∃ x, w = .inl x) ∨ C.Bottom w
    · have a := at_cell hh
      rcases low _ a.left with ⟨x, ex⟩ | l
      · rcases low _ a.right with ⟨y, ey⟩ | r
        · exact (nh ⟨x, y, (C.cell h).op, by rw [← ex, ← ey]; exact a⟩).elim
        · exact ⟨_, h, r, a.right, low⟩
      · exact ⟨_, h, l, a.left, low⟩
    · push Not at low
      obtain ⟨w, e, n, nb⟩ := low
      rcases e.prior.1 with ⟨x, _, ex⟩ | hw
      · exact (n x ex).elim
      · exact ih w e.lt hw nb

/-- The weight-four step, with no combinatorial assumptions about the DAG. -/
theorem step_lemma (mi : C.Minimal) (m : Mixed A F) : C.Drop 1 ∨ C.Drop 2 := by
  by_contra stuck
  have H : C.Hard := ⟨m, mi, stuck⟩
  obtain ⟨g, h, bg, edge, low⟩ := C.first_high m
  obtain ⟨x, y, a, b, c, p⟩ := H.bottom bg
  have p' : C.At g (.inl y) (.inl x) (.mul b a c) := p.symm
  obtain ⟨i, l⟩ := H.arm p
  obtain ⟨j, r⟩ := H.arm p'
  obtain ⟨w, d, e, s⟩ := H.child_form p l.edge l.ne edge
  rcases low w s.right with ⟨z, rfl⟩ | bw
  · exact H.var_sibling p l r s
  by_cases iw : i = w
  · subst i; exact H.mux p l r bw s
  by_cases jw : j = w
  · subst j; exact H.mux p' r l bw s
  obtain ⟨v, z, t, f, k, q⟩ := H.bottom bw
  obtain ⟨_, arm⟩ := H.arm q
  obtain ⟨u, t', f', s'⟩ := H.child_form q arm.edge arm.ne s.right
  have hd : d = !k := by
    have gw := mi.separate s
    rcases s.2 with h₁ | h₁ <;> rcases s'.2 with h₂ | h₂ <;>
      have he := h₁.symm.trans h₂ <;> simp [Gate.flip] at he <;> grind
  subst d
  exact H.fork p q l r s iw jw

theorem minimize (C : Circuit A F) : ∃ D : Circuit A F, D.Minimal ∧ D.phi ≤ C.phi := by
  classical
  have ex : ∃ k, ∃ D : Circuit A F, D.phi = k := ⟨_, C, rfl⟩
  obtain ⟨D, hd⟩ := Nat.find_spec ex
  have mi : D.Minimal := fun E => hd.le.trans (Nat.find_min' ex ⟨E, rfl⟩)
  exact ⟨D, mi, mi C⟩

theorem restrict_phi (C : Circuit A F) {ρ : (V → Bool) → V → Bool} (r : Fix A B ρ) :
    ∃ E : Circuit B (F ∘ ρ), E.phi ≤ C.phi := by
  obtain ⟨E, he⟩ := (C.restrict r).cut (S := ∅) (by simp)
  exact ⟨E, by simpa using he⟩

end Circuit

/-- A freezing strategy. `reserve` counts the number of blocks still allowed to
freeze. After any one- or two-bit restriction, recursively freeze zero or more
blocks, each with at most `threshold` remaining bits. -/
def Freezable (threshold : ℕ) (A : Finset V) (F : Fn V) (b : ℕ) : Prop :=
  ∃ inv : Finset V → Fn V → ℕ → Prop, inv A F b ∧
    ∀ A F b, inv A F b → A.Nonempty → Mixed A F ∧
      ∀ (B : Finset V) (ρ : (V → Bool) → V → Bool), Fix A B ρ →
        (B.card + 1 = A.card ∨ B.card + 2 = A.card) →
        ∃ D σ b', Fix B D σ ∧ B.card + b' * threshold ≤ D.card + b * threshold ∧
          inv D ((F ∘ ρ) ∘ σ) b'

/-- Theorem 1, weighted half. The invariant charges only genuine elimination
steps and amortizes all simultaneous freezes without rounding. -/
theorem weighted {threshold b : ℕ} (strat : Freezable threshold A F b) (C : Circuit A F) :
    4 * A.card ≤ C.phi + 4 * (b * threshold) := by
  obtain ⟨inv, start, advance⟩ := strat
  induction A using (measure Finset.card).wf.induction generalizing F b with
  | h A ih =>
    rcases A.eq_empty_or_nonempty with empty | live
    · simp [empty]
    obtain ⟨mix, go⟩ := advance A F b start live
    obtain ⟨D, mi, le⟩ := C.minimize
    have run : ∀ k, k = 1 ∨ k = 2 → D.Drop k → 4 * A.card ≤ C.phi + 4 * (b * threshold) := by
      rintro k hk ⟨B, ρ, fix, count, E, cut⟩
      have size : B.card + 1 = A.card ∨ B.card + 2 = A.card := by omega
      obtain ⟨R, σ, b', freeze, loss, cont⟩ := go B ρ fix size
      obtain ⟨J, cheap⟩ := E.restrict_phi freeze
      have smaller : R.card < A.card := by have := Finset.card_le_card freeze.sub; omega
      have lower := ih R smaller J cont
      omega
    exact (Circuit.step_lemma mi mix).elim (run 1 (.inl rfl)) (run 2 (.inr rfl))

end ThreeSAT
