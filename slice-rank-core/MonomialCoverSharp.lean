module

public import MonomialCoverCritical
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Example
open Classical Finset Guard

variable {r t p : ℕ} {J F : Type} [Field F] [Fintype J] [NeZero r]

/-- A common space for the output factors of minimum decompositions of
the individual tables. The remaining summands are unrestricted. -/
def ContainsMinima (hr : 3 ≤ r) (W : Submodule F (J × Label r t p → F)) : Prop :=
  ∀ (j : J) (a : J × Label r t p → F) (b T : Point J r t p → F),
    (∀ x y, (∀ i, i ≠ none → x i = y i) → b x = b y) →
    (∀ x, data F hr t p j x = T x + a (output x) * b x) →
    rank available T + 1 = rank available (data F hr t p j) → a ∈ W

theorem critical_dimension (hr : 3 ≤ r) (ht : 1 ≤ t)
    (W : Submodule F (J × Label r t p → F)) (h : ContainsMinima hr W) :
    Fintype.card J * t ^ r ≤ Module.finrank F W := by
  let label := fun z : J × Tuple r t => mark p z.1 z.2
  have inj : Function.Injective label := by
    rintro ⟨j,e⟩ ⟨k,d⟩ eq
    simpa [label,mark] using eq
  let a (z : J × Tuple r t) (u : J × Label r t p) : F := if u = label z then 1 else 0
  have mem (z) : a z ∈ W := by
    obtain ⟨len,b,dep,eq⟩ := critical_output F hr ht p z.1 z.2
    exact h _ _ b _ dep eq len
  let v := fun z => (⟨a z, mem z⟩ : W)
  have li : LinearIndependent F v := by
    apply linearIndependent_iff'.mpr
    intro S c eq z hz
    have ev := congrArg (fun u : W => (u : J × Label r t p → F) (label z)) eq
    simpa [v,a,sum_apply,inj.eq_iff,hz] using ev
  simpa [Tuple] using li.fintype_card_le_finrank

/-- Theorem 25, first lower bound with explicit constant. Choose `k = q`
for truncated ranks or `k = q - 1` for minima strictly below the threshold.
The same tables witness both lower bounds and work over every extension. -/
theorem sharp (F J : Type) [Field F] [Fintype J] (hr : 3 ≤ r) {k : ℕ} (hk : r+1 ≤ k) :
    ∃ t p : ℕ, 1 ≤ t ∧ r * (2*t-1) + 1 + p = k ∧
      (∀ (E : Type) [Field E] (g : F →+* E) (c : J → E), c ≠ 0 →
        rank available (fun x => ∑ j, c j * g (data F hr t p j x)) = k) ∧
      (∀ q ≥ k, ∀ S : ∀ i, Finset (Alphabet J r t p i),
        (∀ j, min q (rank available (Rect.keep S (data F hr t p j))) =
          min q (rank available (data F hr t p j))) →
        Fintype.card J * k ^ r ≤ (4*r)^r * (S none).card) ∧
      (∀ W : Submodule F (J × Label r t p → F), ContainsMinima hr W →
        Fintype.card J * k ^ r ≤ (4*r)^r * Module.finrank F W) := by
  let t := (k+r-1)/(2*r)
  have pos : 0 < 2*r := by omega
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have fit : r * (2*t-1) + 1 ≤ k := by
    have mul : t * (2*r) ≤ k+r-1 := (Nat.le_div_iff_mul_le pos).mp le_rfl
    have eq : r * (2*t-1) + r = t * (2*r) := by
      calc
        _ = r * (2*t-1+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = r * (2*t) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*t)]
        _ = _ := by ring
    omega
  let p := k - (r * (2*t-1) + 1)
  have cost : r * (2*t-1) + 1 + p = k := Nat.add_sub_of_le fit
  have scale : k ≤ 4*r*t := by
    have lt : k+r-1 < (t+1)*(2*r) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self t)
    calc
      k ≤ (t+1)*(2*r) := by omega
      _ ≤ (2*t)*(2*r) := Nat.mul_le_mul_right _ (by omega)
      _ = 4*r*t := by ring
  have lower (b : ℕ) (hb : Fintype.card J * t ^ r ≤ b) :
      Fintype.card J * k ^ r ≤ (4*r)^r * b := by
    calc
      _ ≤ Fintype.card J * (4*r*t)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale r)
      _ = (4*r)^r * (Fintype.card J * t ^ r) := by rw [mul_pow, mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  refine ⟨t,p,ht,cost,?_,?_,?_⟩
  · intro E _ g c hc
    exact (combination_rank hr ht p g c hc).trans cost
  · intro q hq S keep
    exact lower _ (output_count F hr ht (cost.le.trans hq) S keep)
  · intro W h
    exact lower _ (critical_dimension hr ht W h)
#check critical_dimension
#print axioms critical_dimension
#check sharp
#print axioms sharp
end SliceCore.Block.Rectangular.MonomialCover.Example
