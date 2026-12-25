module
public import JointLow
public import JointGround

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Submodule JointKernel
namespace JointKernel

/-- The least integral upper bound on twice the square root of `e+1`. -/
def balanced (e : ℕ) := Nat.sqrt (4*e+3) + 1

theorem balanced_iff (e n : ℕ) : balanced e ≤ n ↔ 4*(e+1) ≤ n^2 := by
  unfold balanced
  rw [Nat.succ_le_iff, Nat.sqrt_lt]
  rw [pow_two]
  omega

theorem balanced_split (e : ℕ) : ∃ a b : ℕ, a+1 + (b+1) = balanced e ∧
    a ≤ b ∧ b ≤ a+1 ∧ e < (a+1)*(b+1) := by
  let n := balanced e
  have h : 4*(e+1) ≤ n^2 := (balanced_iff e n).mp le_rfl
  have hn : 2 ≤ n := by
    by_contra! lt
    have := Nat.pow_le_pow_left (show n ≤ 1 by omega) 2
    omega
  let u := n/2
  have hu : 0 < u := by unfold u; omega
  have hv : u < n := by unfold u; omega
  refine ⟨u-1,n-u-1,?_,?_,?_,?_⟩
  · change _ = n; omega
  · unfold u; omega
  · unfold u; omega
  rw [Nat.sub_add_cancel hu, Nat.sub_add_cancel (show 1 ≤ n-u by omega)]
  have h' : n = u+u ∨ n = u+u+1 := by unfold u; omega
  rcases h' with h' | h'
  · rw [h'] at h ⊢
    rw [Nat.add_sub_cancel]
    nlinarith
  · rw [h'] at h ⊢
    rw [show u+u+1-u = u+1 by omega]
    nlinarith

private theorem capped_count (d e : ℕ) :
    groundCount d e ≤ min d (Nat.clog 2 (1+(d-e)) + e) := by
  unfold groundCount
  split
  · exact le_min le_rfl (by omega)
  rename_i h
  let x := d-e
  let r := Nat.clog 2 (1+x)
  have hx : 1+x ≤ 2^r := Nat.le_pow_clog (by decide) _
  have bound (k : ℕ) (hk : 1+x ≤ 2^k) : Nat.log 2 (2^(e+1) + (d-e) - 1) ≤ k+e := by
    apply Nat.le_of_lt_succ
    have pos : 0 < (2:ℕ)^(e+1) := by positivity
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [show (k+e).succ = e+1+k by omega, pow_add _ (e+1) k]
    change 2^(e+1) + x - 1 < _
    have := Nat.mul_le_mul_left (2^(e+1)) hk
    have := Nat.mul_le_mul_right x pos
    have bigger : 2^(e+1) + x ≤ 2^(e+1) * 2^k := by nlinarith
    omega
  have step : 1+x ≤ 2^x := by
    rw [add_comm]; exact Nat.lt_two_pow_self
  exact le_min ((bound x step).trans (by unfold x; omega)) (bound r hx)

/-- Exact zero-excess, space-dimension and physical-axis caps. Works already
on the ground field, including a finite field and either empty axis. -/
theorem capped_columns {F X Y : Type} [Field F] [Fintype X] [Fintype Y]
    (W : Submodule F (X → Y → F)) (e : ℕ)
    (price : ∀ U : Submodule F (X → F),
      finrank F (W ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e) :
    let d := finrank F W
    ∃ n ≤ min (Fintype.card Y) (min d (Nat.clog 2 (1+(d-e)) + e)), HasTests W 0 n := by
  intro d
  by_cases h : groundCount d e ≤ Fintype.card Y
  · exact ⟨_,le_min h (capped_count d e),sharp_ground_columns W e price⟩
  refine ⟨_,le_min le_rfl ((le_of_not_ge h).trans (capped_count d e)),
    Fin.elim0,(fun i => LinearMap.proj ((Fintype.equivFin Y).symm i)),?_⟩
  intro M _ _ vanish
  funext x y
  obtain ⟨i,rfl⟩ := (Fintype.equivFin Y).symm.surjective y
  exact congrFun (vanish i) x

#check balanced_iff
#print axioms balanced_iff
#check capped_columns
#print axioms capped_columns
end JointKernel

namespace Rectangular.PairBounds
/-- Both positive budgets, the exact optimized correction rank, and the
faithful rectangle with its spanning family of corrected evaluations. -/
theorem low_balanced {A F I : Type} [Field F] [Fintype A] {X : A → Type} [∀ i, Fintype (X i)]
    {R : Set (Pattern A)} {p q : A} {G : I → X p → X q → F} [Fintype I] {e m : ℕ}
    (H : PairBounds R p q G e) (left : Allowed R p) (right : Allowed R q)
    (size : Fintype.card I ≤ m) :
    let K := JointField F (X p) (X q)
    ∃ a b, a ≤ b ∧ b ≤ a+1 ∧ 1+a+b = 1+balanced e ∧
      Low (span K (Set.range (liftGenerators K G))) m a b := by
  intro K
  obtain ⟨a,b,eq,lo,hi,prod⟩ := balanced_split e
  exact ⟨a+1,b+1,by omega,by omega,by omega,H.low_both left right a b m prod size⟩

#check low_balanced
#print axioms low_balanced
end Rectangular.PairBounds
end SliceCore.Block
