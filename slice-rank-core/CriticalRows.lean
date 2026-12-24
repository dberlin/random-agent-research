module

public import AxisSystem

@[expose] public section
noncomputable section
namespace SliceCore.Block.System
open Classical
variable {I V F : Type} [Field F] {A : Finset I} {t : ℕ}
variable (G : System A V F t) (s : I) (T : Table I V F) (h : On A T)

def equations : Submodule F (V → Table I V F) :=
  (G.pencil T h).space.map (rows s)

theorem local_equations (f : V → Table I V F) (hf : ∀ v, f v ∈ (G.localPart s).space) :
    f ∈ G.equations s T h := by
  apply (G.pencil T h).glue s f
  rwa [pencil_local]

def Safe (a : V → F) : Prop := ∀ w : Table I V F,
  (fun v => a v • w) ∈ G.equations s T h → w ∈ (G.localPart s).space

/-- If every letter is essential then the shared unknowns realize a diagonal
array modulo a *single* local space. The extra term is the homogenizing scalar. -/
theorem critical_rows (X : Finset V)
    (bad : ∀ z ∈ X, ∃ w : Table I V F,
      (fun v => if v = z then w else 0) ∈ G.equations s T h ∧ w ∉ (G.localPart s).space) :
    ∃ (D : Fin (t+1) → Finset I) (C U : Fin (t+1) → ↥X → Table I V F),
      (∀ i, D i ⊆ A.erase s) ∧ (∀ i z, On (A.erase s \ D i) (C i z)) ∧
      (∀ i z, On (D i) (U i z)) ∧
      ∀ z w, (∑ i, C i z * U i w) ∈ (G.localPart s).space ↔ z ≠ w := by
  let B := G.pencil T h
  choose W hw nw using fun z : ↥X => bad z z.property
  have rep (z : ↥X) : ∃ H ∈ B.space, rows s H = fun v => if v = z.val then W z else 0 := hw z
  choose H mem eq using rep
  choose u dep modL using fun z => B.split_rows s (mem z)
  refine ⟨fun i => (B.D i).erase s, fun i z => B.shared s i z, fun i z => u z i,
    fun i => Finset.erase_subset_erase _ (B.sub i), fun i z => B.shared_on s i z,
    fun i z => dep z i, ?_⟩
  intro z w
  have diff := modL w z
  rw [eq w, show (B.localPart s).space = (G.localPart s).space from G.pencil_local s T h] at diff
  dsimp only at diff ⊢
  constructor
  · intro he e
    subst z
    rw [ite_eq_left rfl] at diff
    exact nw w (by simpa only [sub_add_cancel] using (G.localPart s).space.add_mem diff he)
  · intro ne
    rw [ite_eq_right (show z.val ≠ w.val from fun e => ne (Subtype.ext e)), zero_sub] at diff
    exact (Submodule.neg_mem_iff _).mp diff

/-- A failed projection would realize a forbidden direction in the equation space. -/
theorem safe_project (outside : T ∉ G.space) (hs : s ∈ A) (a : V → F)
    (safe : G.Safe s T h a) (u : V) (Q : Sketch A V F)
    (action : ∀ D (f : Table I V F) x, Q.act D f x =
      if s ∈ D then f x - a (x s) * f (Function.update x s u) else f x) :
    Q.act A T ∉ (Q.image G).space := by
  intro inside
  obtain ⟨v, dep, eq⟩ := ((Q.image G).mem _).mp inside
  let H := ∑ j, G.g j * v j
  have hh : H ∈ G.space := (G.mem _).mpr ⟨v, dep, rfl⟩
  let W := ∑ j, (if s ∈ G.D j then 0 else rows s (G.g j) u * v j)
  have difference : rows s (T - H) = fun z => a z • (rows s T u - W) := by
    funext z x
    let y := Function.update x s z
    have e := congrFun eq y
    rw [action, ite_eq_left hs, Finset.sum_apply] at e
    have right : (∑ j, ((Q.image G).g j * v j) y) = H y - a z * W x := by
      simp only [H, W, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : s ∈ G.D j
      · simp [Sketch.image, action, hj]
      · have vfix := congrFun ((show On (G.D j) (v j) from dep j).fixed hj z) x
        change v j y = v j x at vfix
        simp only [Pi.mul_apply, vfix]
        simp [Sketch.image, action, hs, hj, y, rows, sub_mul, mul_assoc]
    rw [right] at e
    change T y - H y = a z * (T (Function.update x s u) - W x)
    rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm (a z * _)]
    rw [sub_eq_sub_iff_add_eq_add] at e
    simpa only [y, Function.update_self, Function.update_idem] using e
  have localW := safe (rows s T u - W) ⟨T - H, G.pencil_mem T h H hh, difference⟩
  obtain ⟨H', mem, r⟩ := G.glue s _ (fun z => (G.localPart s).space.smul_mem (a z) localW)
  have he : T - H = H' := rows_injective s (difference.trans r.symm)
  exact outside (by rw [← sub_add_cancel T H, he]; exact G.space.add_mem mem hh)

#print axioms critical_rows
#print axioms safe_project
end SliceCore.Block.System
