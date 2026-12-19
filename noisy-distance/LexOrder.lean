module

public import Headline
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace Noise
noncomputable section
open Finset
open scoped Classical

variable {t q a d : ℕ}

/-- The first four fields are selector, padding, switch, hard input. -/
def high (u : Point t q a d) : Lex (Bits t) ×ₗ Lex (Bits (2*q+3)) ×ₗ Bool ×ₗ Lex (Bits q) :=
  toLex (toLex (fun i => u (.inl i)), toLex (toLex (fun i => u (.inr (.inl i))),
    toLex (u (.inr (.inr (.inl ()))), toLex (fun i => u (.inr (.inr (.inr (.inl i))))))))

/-- Ordinary lexicographic comparison of all seven bit fields, false before true. -/
def lexKey (u : Point t q a d) :=
  toLex (high u, toLex (flag u, toLex (toLex (cell u).1, toLex (cell u).2)))

private theorem key_inj : Function.Injective (lexKey (t := t) (q := q) (a := a) (d := d)) := by
  intro x y h
  simp only [lexKey, high, toLex_inj, Prod.mk.injEq] at h
  rcases h with ⟨⟨hu,hz,hb,hy⟩,he,hx,hv⟩
  funext i
  rcases i with i | i | _ | i | _ | i | i
  · exact congrFun hu i
  · exact congrFun hz i
  · exact hb
  · exact congrFun hy i
  · exact he
  · exact congrFun hx i
  · exact congrFun hv i

theorem mem_front_iff (x : Point t q a d) : x ∈ front t q a d ↔ high x = ⊥ := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;> obtain ⟨z,_,rfl⟩ := mem_image.mp h <;> rfl
  · intro hx
    have eq : x = row t q (flag x) (cell x) := by
      apply key_inj
      unfold lexKey
      rw [flag_row, cell_row, hx]
      rfl
    exact eq.symm ▸ row_front (flag x) (cell x)

private theorem sortedPart {X Y : Type} [DecidableEq X] [LinearOrder Y] (f : X → Y)
    (hf : Function.Injective f) (A : Finset X) :
    ∃ l : List X, l.Nodup ∧ l.toFinset = A ∧ l.Pairwise (fun x y => f x ≤ f y) := by
  let _ := LinearOrder.lift' f hf
  exact ⟨A.sort (· ≤ ·), A.sort_nodup _, A.sort_toFinset _, A.pairwise_sort (· ≤ ·)⟩

theorem lex_cut (t q a d : ℕ) : ∃ l r : List (Point t q a d),
    CutOrder l r ∧ (l ++ r).Pairwise (fun x y => lexKey x ≤ lexKey y) := by
  let A := front t q a d
  obtain ⟨l,dl,hl,sl⟩ := sortedPart lexKey key_inj A
  obtain ⟨r,dr,hr,sr⟩ := sortedPart lexKey key_inj Aᶜ
  have left (x) (hx : x ∈ l) : x ∈ A := hl ▸ List.mem_toFinset.mpr hx
  have right (y) (hy : y ∈ r) : y ∉ A := mem_compl.mp (hr ▸ List.mem_toFinset.mpr hy)
  refine ⟨l,r,⟨?_,?_,hl,right⟩,List.pairwise_append.mpr ⟨sl,sr,?_⟩⟩
  · rw [List.nodup_append]
    refine ⟨dl,dr,?_⟩
    rintro x h _ k rfl
    exact right x k (left x h)
  · simp [hl,hr]
  · intro x hx y hy
    apply Prod.Lex.toLex_le_toLex.mpr
    left
    change high x < high y
    rw [(mem_front_iff x).mp (left x hx)]
    exact bot_lt_iff_ne_bot.mpr (fun h => right y hy ((mem_front_iff y).mpr h))

end
end Noise
