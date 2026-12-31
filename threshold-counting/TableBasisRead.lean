module
public import Close45Clock
public import BinaryBasisDegree
public import MixedPivot

@[expose] public section
namespace ThresholdCounting.Close45.Basis
open ProductPanel Counted Sketch Mixed.LabelTape Finset

private lemma read_price {X n v j : ℕ} (big : 2 ≤ X) (hn : n ≤ X) (hv : v ≤ X^2)
    (hj : j ≤ X) : n*((n+1)*(2*n+4)+1) + cmpB n 2 v j ≤ X^40 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 v 2 0 := ⟨by simpa using hv⟩
  have : Pw X 1 j 1 0 := ⟨by simpa using hj⟩
  have cmp : cmpB n 2 v j ≤ X^30 := Pw.bound1 X _ big (by decide)
  refine (Nat.add_le_add_left cmp _).trans ?_
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  exact Pw.bound1 X _ big (by decide)

variable {n d : ℕ} {J : Type}
    (T : J → RationalTable (fun _ : Fin n => Bool) d) (θ : ℚ) (jo : Order J)

/-- Read just the original tables on the reconstructed pivot word. -/
def answer (rows : List Record) (bits : List Bool) : Counted Bool := do
  let x ← readWord n rows bits
  ccompare (fun _ => bools) (ordFin n) (fun _ : Unit => jo) (fun _ => T) (fun _ => θ) x ()

variable [Fintype J]

private lemma payload : tableBits (fun _ : Unit => T) (fun _ => θ) ≤ rL T θ jo ^ 2 := by
  have b : (∑ j, (T j).bits) ≤ rA0 T jo := by
    rw [← Order.sum_eq jo (fun j => (T j).bits),rA0]
    exact List.sum_map_mono _ _ _ fun j _ => by omega
  have big : 2 ≤ rL T θ jo := by unfold rL; omega
  have le : tableBits (fun _ : Unit => T) (fun _ => θ) ≤ 2 * rL T θ jo := by
    simp only [tableBits,Fintype.sum_unique,tableV,← Finset.mul_sum]
    unfold rL
    omega
  exact le.trans ((Nat.mul_le_mul_right _ big).trans_eq (sq _).symm)

theorem answer_cost (rows : List Record) (bits : List Bool) (short : rows.length ≤ n) :
    (answer T θ jo rows bits).cost ≤ rL T θ jo ^ 40 := by
  have big : 2 ≤ rL T θ jo := by unfold rL; omega
  have hn : n ≤ rL T θ jo := by unfold rL; omega
  have hj : jo.items.length ≤ rL T θ jo := by
    have len : jo.items.length ≤ rA0 T jo := List.length_le_sum_map jo.items
      (fun j => (T j).scope.card + (T j).bits)
    unfold rL; omega
  have cmp := ccompare_cost (letters := fun _ : Fin n => bools) (alpha := 2)
    (fun _ => le_rfl) (ordFin n) (fun _ : Unit => jo) (lj := jo.items.length)
    (fun _ => le_rfl) (fun _ => T) (fun _ => θ) (readWord n rows bits).val ()
  rw [Fintype.card_fin] at cmp
  rw [answer,bind_cost]
  exact (Nat.add_le_add (readWord_cost rows bits short) cmp).trans
    (read_price big hn (payload T θ jo) hj)

theorem answer_val (B : List (Row n))
    (ok : ∀ x, rsignOf T θ (place B fun v => dotZ v x) = rsignOf T θ x) (x : Fin n → Bool) :
    (answer T θ jo (B.map encode) (replies (B.map encode) x)).val = decide (θ ≤ rscore T x) := by
  rw [answer,bind_val,readWord_val,restore_replies,ccompare_val]
  change decide (θ ≤ rscore T (place B fun v => dotZ v x)) = decide (θ ≤ rscore T x)
  apply decide_eq_decide.mpr
  have same := ok x
  unfold rsignOf at same
  split_ifs at same
  · exact iff_of_true (by assumption) (by assumption)
  · norm_num at same
  · norm_num at same
  · exact iff_of_false (by assumption) (by assumption)

/-- The decoder only restricts the original tables; it never tabulates a
comparison on all answer vectors. This holds on every vector of replies. -/
theorem restricted (B : List (Row n)) (red : Reduced B) :
    let Q := fun j => Mixed.Pivot.table B red (T j)
    (∀ j, (Q j).scope.card ≤ (T j).scope.card) ∧
    ∀ a : Fin B.length → Bool,
      (answer T θ jo (B.map encode) (List.ofFn a)).val = decide (θ ≤ rscore Q a) := by
  intro Q
  refine ⟨fun j => Coordinates.scope_bound B red (T j).scope,fun a => ?_⟩
  rw [answer,bind_val,BinaryPowers.Basis.read_insert B red,ccompare_val]
  simp only [comparisons,rscore,Q,Mixed.Pivot.table_value]

end ThresholdCounting.Close45.Basis
