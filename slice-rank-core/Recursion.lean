module

public import MenuCost
public import MenuFrame
public import MenuSeed
public import MenuOrder
public import MenuPad

@[expose] public section
noncomputable section
namespace SliceCore.Menu
open Finset Classical

variable {r b : ℕ} {J V : Type} [Fintype J] [Fintype V]

/-- A marked cover family can itself serve as the guard at the same order. -/
theorem grow (M : Menu r b J V) (hr : 2 ≤ r) :
    Nonempty (Menu r (r * (Fintype.card J + b)) (Fin r → J) (Outer r J V)) := by
  obtain ⟨G, ord, last, covers, pay⟩ := frame_exists M (edge_order M hr)
  have lower (C) (hc : G.Covers C) : r * (Fintype.card J + b) + 1 ≤ C.card := by
    obtain ⟨_, hd, le, _⟩ := pay C hc
    exact hd.price.1.trans le
  have base (C) (hc : G.Covers C) : ∃ B : Finset (Outer r J V), B ⊆ C ∧
      r * (Fintype.card J + b) ≤ B.card ∧ ∀ e : Fin r → J, w e ∉ B := by
    obtain ⟨D, hd, _, f, eq, fix⟩ := pay C hc
    let B := C.filter fun v => v ∉ Set.range w
    refine ⟨B, filter_subset _ _, ?_, fun e he => (mem_filter.mp he).2 ⟨e, rfl⟩⟩
    have sub : (D.filter fun v => v ∉ Set.range w) ⊆ B.image f := by
      intro v hv
      obtain ⟨hv, out⟩ := mem_filter.mp hv
      rw [eq] at hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      apply mem_image_of_mem
      refine mem_filter.mpr ⟨hu, ?_⟩
      rintro ⟨e, rfl⟩
      exact out ⟨e, (fix e).symm⟩
    exact hd.price.2.trans ((card_le_card sub).trans card_image_le)
  have opt (e : Fin r → J) : ∃ C, G.Covers C ∧ w e ∈ C ∧
      C.card ≤ r * (Fintype.card J + b) + 1 := by
    obtain ⟨C, paid, hw, size, _⟩ := plan M e
    exact ⟨C, covers C paid, hw, size⟩
  exact ⟨⟨G, ord, w, last, w_injective, base, lower, opt⟩⟩

/-- The new marks are simultaneously compulsory positions and independent
factors of optimal decompositions, over an arbitrary field. -/
theorem amplify (F : Type) [Field F] [Nonempty J] (M : Menu r b J V) (hr : 2 ≤ r)
    (k : ℕ) (hk : r * (Fintype.card J + b) + 1 ≤ k) :
    Hard F r k (Fintype.card J ^ r) := by
  obtain ⟨N⟩ := grow M hr
  obtain ⟨U, inst, ⟨P⟩⟩ := N.padded hr (k - 1 - r * (Fintype.card J + b))
  have eq : r * (Fintype.card J + b) + (k - 1 - r * (Fintype.card J + b)) + 1 = k := by omega
  simpa only [eq, Fintype.card_fun, Fintype.card_fin] using P.hard F

/-- We may use any `n` of the `t^r` inner marks, and pad to any greater rank. -/
theorem recursive_lower (F : Type) [Field F] (r t n k : ℕ) (hr : 2 ≤ r) (ht : 1 ≤ t)
    (hn : 1 ≤ n) (le : n ≤ t^r) (hk : r * (n + r * (2*t-1)) + 1 ≤ k) :
    Hard F r k (n^r) := by
  let _ : NeZero n := ⟨by omega⟩
  have count : Fintype.card (Fin n) ≤ Fintype.card (Guard.Tuple r t) := by
    simpa [Guard.Tuple] using le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le count
  simpa using amplify F ((seed r t hr ht).select f) hr k (by simpa using hk)

#print axioms grow
#print axioms amplify
#print axioms recursive_lower
end SliceCore.Menu
