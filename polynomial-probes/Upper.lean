module

public import Model
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

variable {X : Type} {q d : ℕ}

/-- A uniform tuple of linear forms samples the rows independently. -/
abbrev Row (X : Type) :=
  {P : Table X → Bool // ∀ x y, P (bx x y) = (P x ^^ P y)}

abbrev Rows (X : Type) (q : ℕ) := Fin q → Row X

def same (r : Rows X q) (x y : Table X) : Prop :=
  ∀ j, (r j).1 x = (r j).1 y

/-- Choose all `q` parity rows uniformly before seeing any answers. Accept exactly
    when the answer vector is attained by a size-`s` circuit. Every YES table passes
    (use itself); on each table at least three quarters of tuples are correct. -/
def ParityDecides {n : ℕ} (s q : ℕ) : Prop :=
  ∀ x : Table (Addr n), 3 * Fintype.card (Rows (Addr n) q) ≤
    4 * (univ.filter fun r : Rows (Addr n) q =>
      ((∃ y, Small s y ∧ same r x y) ↔ Small s x)).card

private theorem const_degree (d : ℕ) (c : Bool) : Degree (X := X) d (fun _ => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ _ ih => exact fun _ => ih (c ^^ c)

private theorem row_degree (hd : 1 ≤ d) (P : Row X) : Degree d P.1 := by
  cases d with
  | zero => omega
  | succ d =>
    rw [Degree]
    intro a
    have h : (fun x => P.1 (bx x a) ^^ P.1 x) = fun _ => P.1 a := by
      funext x
      rw [P.2]
      cases P.1 x <;> cases P.1 a <;> rfl
    rw [h]
    exact const_degree _ _

/-- At a leaf the surviving candidates are exactly those with the observed syndrome. -/
private theorem query_tree (hd : 1 ≤ d) (C : Finset (Table X)) (r : Rows X q) :
    ∃ T : Tree X, T.Valid d q ∧ ∀ x, T.eval x = true ↔ ∃ y ∈ C, same r x y := by
  induction q generalizing C with
  | zero =>
    refine ⟨.leaf (decide C.Nonempty), trivial, fun x => ?_⟩
    rw [Tree.eval, decide_eq_true_eq]
    simp [same, Finset.Nonempty]
  | succ q ih =>
    obtain ⟨l, vl, hl⟩ := ih (C.filter fun y => (r 0).1 y = false) (fun j => r j.succ)
    obtain ⟨u, vu, hu⟩ := ih (C.filter fun y => (r 0).1 y = true) (fun j => r j.succ)
    refine ⟨.ask (r 0).1 l u, ⟨row_degree hd _, vl, vu⟩, fun x => ?_⟩
    cases h : (r 0).1 x <;>
      simp [Tree.eval, h, hl, hu, same, Fin.forall_fin_succ, and_assoc]

/-- Adding a selected coordinate to any subset of rows translates the syndrome
    difference by an arbitrary bit vector when the inputs differ there. -/
private def shift (i : X) (r : Rows X q) (v : Fin q → Bool) : Rows X q :=
  fun j => ⟨fun x => (r j).1 x ^^ (v j && x i), by
    intro x y
    simp only [(r j).2]
    unfold bx
    cases (r j).1 x <;> cases (r j).1 y <;> cases v j <;> cases x i <;> cases y i <;> rfl⟩

private theorem shift_twice (i : X) (r : Rows X q) (v : Fin q → Bool) :
    shift i (shift i r v) v = r := by
  funext j
  apply Subtype.ext
  funext x
  simp [shift]

private def diff (x y : Table X) (r : Rows X q) : Fin q → Bool :=
  fun j => (r j).1 x ^^ (r j).1 y

private theorem shift_same {x y : Table X} {i : X} (hi : x i ≠ y i) (r : Rows X q) :
    same (shift i r (diff x y r)) x y := by
  intro j
  simp only [shift, diff]
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi <;>
    cases (r j).1 x <;> cases (r j).1 y <;> rfl

private theorem diff_shift {x y : Table X} {i : X} (hi : x i ≠ y i) {r : Rows X q}
    (hr : same r x y) (v : Fin q → Bool) : diff x y (shift i r v) = v := by
  funext j
  simp only [diff, shift, hr j]
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi <;>
    cases (r j).1 y <;> cases v j <;> rfl

variable [Fintype X] [DecidableEq X]

/-- Each syndrome difference has exactly the same number of preimages as zero. -/
private theorem same_card {x y : Table X} (h : x ≠ y) (q : ℕ) :
    (univ.filter fun r : Rows X q => same r x y).card * 2^q = Fintype.card (Rows X q) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let e : ({r : Rows X q // same r x y} × (Fin q → Bool)) ≃ Rows X q :=
    { toFun := fun p => shift i p.1.val p.2
      invFun := fun r => (⟨_, shift_same hi r⟩, diff x y r)
      left_inv := by
        rintro ⟨⟨r, hr⟩, v⟩
        apply Prod.ext
        · apply Subtype.ext
          exact (congrArg (shift i (shift i r v)) (diff_shift hi hr v)).trans (shift_twice i r v)
        · exact diff_shift hi hr v
      right_inv := fun r => shift_twice i r (diff x y r) }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private theorem few_errors {b : ℕ} (C : Finset (Table X)) (hb : C.card ≤ 2^b)
    (x : Table X) (p : Rows X (b+2) → Prop) [DecidablePred p]
    (hp : ∀ r, ¬p r → ∃ y ∈ C, x ≠ y ∧ same r x y) :
    3 * Fintype.card (Rows X (b+2)) ≤ 4 * (univ.filter p).card := by
  let E (y : Table X) := univ.filter fun r : Rows X (b+2) => same r x y
  have hs : (univ.filter fun r => ¬p r) ⊆ (C.erase x).biUnion E := by
    intro r hr
    obtain ⟨y, hy, hxy, he⟩ := hp r (mem_filter.mp hr).2
    exact mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, hy⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  have he : (univ.filter fun r => ¬p r).card * 2^(b+2) ≤
      2^b * Fintype.card (Rows X (b+2)) := by
    calc
      _ ≤ (∑ y ∈ C.erase x, (E y).card) * 2^(b+2) :=
        Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)
      _ = (C.erase x).card * Fintype.card (Rows X (b+2)) := by
        rw [sum_mul, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun y hy => same_card (mem_erase.mp hy).1.symm _
      _ ≤ _ := Nat.mul_le_mul_right _ (card_erase_le.trans hb)
  rw [pow_add, mul_left_comm] at he
  have hbad := Nat.le_of_mul_le_mul_left he (by positivity)
  have hcard := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at hcard
  omega

private theorem uniform_success {R : Type} [Fintype R] [Nonempty R]
    (p : R → Prop) [DecidablePred p]
    (h : 2 * Fintype.card R ≤ 3 * (univ.filter p).card) :
    (2 : ℝ)/3 ≤ ∑ r, if p r then 1 / (Fintype.card R : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by norm_num)
    (by positivity), mul_comm _ (3 : ℝ)]
  exact_mod_cast h

theorem decision_upper {n s b : ℕ}
    (hb : (univ.filter (fun x : Table (Addr n) => Small s x)).card ≤ 2^b) :
    ParityDecides (n := n) s (b+2) := by
  intro x
  refine few_errors _ hb x _ ?_
  intro r hr
  by_cases hx : Small s x
  · exact (hr ⟨fun _ => hx, fun _ => ⟨x, hx, fun _ => rfl⟩⟩).elim
  · have he : ∃ y, Small s y ∧ same r x y := by
      by_contra hn
      exact hr ⟨fun h => (hn h).elim, fun h => (hx h).elim⟩
    obtain ⟨y, hy, he⟩ := he
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, fun e => hx (e.symm ▸ hy), he⟩

theorem ParityDecides.decides {n s : ℕ} (h : ParityDecides (n := n) s q) (hd : 1 ≤ d) :
    Decides (n := n) s d q := by
  let C := univ.filter (fun x : Table (Addr n) => Small s x)
  let R := Rows (Addr n) q
  have : Nonempty R := ⟨fun _ => ⟨fun _ => false, fun _ _ => rfl⟩⟩
  have hpos : (0 : ℝ) < Fintype.card R := by positivity
  choose T hT ht using fun r : R => query_tree hd C r
  refine ⟨R, inferInstance, fun _ => 1 / (Fintype.card R : ℝ), T, fun _ => by positivity,
    ?_, hT, fun x => ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hpos.ne']
  · refine uniform_success (fun r : R => (T r).eval x = true ↔ Small s x) ?_
    have weaker : ∀ u v : ℕ, 3*u ≤ 4*v → 2*u ≤ 3*v := by intros; omega
    refine (weaker _ _ (h x)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro r hr
    simpa only [mem_filter, ht, C, mem_univ, true_and] using hr

end
end Probes
