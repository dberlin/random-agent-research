module

public import SeparateBlocks
public import FieldLift
public import RowCapacity
public import Patterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- Cost per tensor with r input axes and one output axis. -/
def cost (q r : ℕ) : ℕ := q ^ (degree r * r)

variable {I J V F : Type} [Field F] [Fintype I] [Fintype J] [Fintype V] [Nonempty V]

/-- A different field, linear combination and system can witness each indispensable row. -/
theorem universal_row (T : J → Table I V F) (s : I) (X : Finset V) (t : ℕ)
    (large : Fintype.card J * cost (t+1) (Fintype.card I - 1) < X.card) :
    ∃ u ∈ X, ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E),
      Complete (fun x => ∑ j, c j * g (T j x)) s u t := by
  let A := Finset.univ.erase s
  have card : A.card = Fintype.card I - 1 := by
    simp [A, Finset.card_erase_of_mem]
  by_contra! bad
  choose E inst g c fail using fun z : ↥X => bad z z.property
  let _ : ∀ z, Field (E z) := inst
  obtain ⟨K, kf, inf, h, e, comm⟩ := amalgam E g
  let U (j : J) (z : ↥X) : Table I V K := fun x => h (rows s (T j) z x)
  let d (z : ↥X) (j : J) := e z (c z j)
  have dep (j : J) (z : ↥X) : On A (U j z) := by
    have all : On Finset.univ (T j) := fun x y he => congrArg (T j)
      (funext fun i => he i (Finset.mem_univ i))
    exact fun x y he => congrArg h (all.row s z x y he)
  have witness (z : ↥X) : ∃ H : System A V K t, ∀ w : ↥X,
      (∑ j, d z j • U j w) ∈ H.space ↔ z ≠ w := by
    have hz := fail z
    unfold Complete at hz
    push Not at hz
    obtain ⟨l, hl, G, other, out⟩ := hz
    obtain ⟨H, reflect⟩ := transfer_failure (e z) hl G
    refine ⟨H, fun w => ?_⟩
    let R := rows s (fun x => ∑ j, c z j * g z (T j x)) w
    have eq : (∑ j, d z j • U j w) = fun x => e z (R x) := by
      funext x
      have he (a : F) : e z (g z a) = h a := DFunLike.congr_fun (comm z) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d, U, R, rows,
        LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, he]
    rw [eq, reflect]
    exact ⟨fun hw e' => by subst w; exact out hw, fun ne => other w
      (fun hw => ne (Subtype.ext hw.symm))⟩
  choose G diag using witness
  have cap := row_capacity (simultaneous A t) U dep d G diag
  rw [Fintype.card_coe, card, ← pow_mul] at cap
  exact large.not_ge cap

#check universal_row
#print axioms universal_row
end SliceCore.Block
