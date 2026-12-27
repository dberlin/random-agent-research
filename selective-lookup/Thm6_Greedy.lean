module

public import Thm6_GreedyGates
public import Thm6_GreedyFiber

/-!
# Theorem 6: why actual probes cost dimension

The greedy path uses only actual AND outputs, not tests on linear
combinations. Each successful probe cuts out a full-rank address fiber and
a full-rank table fiber. The common direction of the latter gives exactly
the table differences to which the lower-degree count applies.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.AffineXor.AndLayer

open Finset Module Real Thm6S
open scoped Classical

noncomputable section

variable {a M k z m h : ℕ} {τ : ℝ} (C : AndLayer a M k)

/-- Answers to the actual AND probes on a fixed input. -/
def Ones (p : List (Fin C.size)) (x : Vec a) (y : Vec M) : Prop :=
  ∀ i ∈ p, (C.network.gate i).bit x y = 1

/-- Only the all-one paths of the separation hypothesis are needed. Each
injective chart covers exactly the path domain for one realizing table;
`Separated` compares all tables, not only ones following the path. -/
def PathSeparated (h : ℕ) (τ : ℝ) : Prop :=
  ∀ p : List (Fin C.size), p.length ≤ h → ∀ (y : Vec M) {z : ℕ}
    (D : Vec z →ᵃ[ZMod 2] Vec a), Function.Injective D →
    (∀ x, x ∈ Set.range D ↔ C.Ones p x y) → C.network.Separated D τ

/-- Exact joint domain of a branch, including the tables realizing it. -/
structure Rectangle (p : List (Fin C.size)) (D : Vec z →ᵃ[ZMod 2] Vec a)
    (T : Vec m →ᵃ[ZMod 2] Vec M) : Prop where
  address : Function.Injective D
  table : Function.Injective T
  exact_domain : ∀ x y, C.Ones p x y ↔ x ∈ Set.range D ∧ y ∈ Set.range T

variable {C} {p : List (Fin C.size)} {D : Vec z →ᵃ[ZMod 2] Vec a}
  {T : Vec m →ᵃ[ZMod 2] Vec M}

theorem Rectangle.domain (R : C.Rectangle p D T) (x : Vec a) :
    x ∈ Set.range D ↔ C.Ones p x (T 0) := by
  rw [R.exact_domain, and_iff_left (show T 0 ∈ Set.range T from ⟨0, rfl⟩)]

/-- Differences of realizing tables annihilate all previously probed rows. -/
theorem Rectangle.annihilate (R : C.Rectangle p D T) (i : Fin C.size) (hi : i ∈ p)
    (v : Vec m) : C.row i (T.linear v) = 0 := by
  have hone (u : Vec m) : C.row i (T u) = 1 :=
    ((C.gate_one i _ _).mp (((R.exact_domain (D 0) (T u)).mpr
      ⟨⟨0, rfl⟩, ⟨u, rfl⟩⟩) i hi)).2
  have hv : T v = T.linear v + T 0 := by
    simpa only [vadd_eq_add, add_zero] using T.map_vadd 0 v
  have he := hone v
  rw [hv, map_add, hone 0] at he
  exact add_right_cancel (he.trans (zero_add 1).symm)

private theorem L_mono {d : ℕ} (hz : z ≤ a) : L d z ≤ L d a :=
  sum_le_sum fun j _ => Nat.choose_le_choose j hz

/-- After `h` probes, both dimensions are exact. In particular, the result
also proves `k * h ≤ a` rather than relying on truncated subtraction. -/
theorem greedy (hs : C.PathSeparated h τ) (ht : τ < 1) (hm : L (k - 1) a < M - h) :
    k * h ≤ a ∧ ∃ (p : List (Fin C.size)) (D : Vec (a - k * h) →ᵃ[ZMod 2] Vec a)
      (T : Vec (M - h) →ᵃ[ZMod 2] Vec M), p.length = h ∧ p.Nodup ∧ C.Rectangle p D T := by
  induction h with
  | zero =>
    simp only [Nat.mul_zero, Nat.sub_zero]
    refine ⟨Nat.zero_le _, [], (LinearMap.id (R := ZMod 2)).toAffineMap,
      (LinearMap.id (R := ZMod 2)).toAffineMap, rfl, List.nodup_nil,
      Function.injective_id, Function.injective_id, fun x y => ?_⟩
    exact ⟨fun _ => ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, fun _ i hi => False.elim (List.not_mem_nil hi)⟩
  | succ t ih =>
    obtain ⟨hkt, p, D, T, hp, hnd, R⟩ := ih
      (fun q hq => hs q (Nat.le_succ_of_le hq)) (by omega)
    have hsep := hs p (by omega) (T 0) D R.address R.domain
    have hcount : L (k - 1) (a - k * t) < M - t :=
      lt_of_le_of_lt (L_mono (Nat.sub_le _ _)) (by omega)
    obtain ⟨i, hrow, haddr⟩ := C.fresh_gate D T.linear (linear_injective T R.table)
      hsep ht hcount
    have hnew : i ∉ p := by
      intro hi
      obtain ⟨v, hv⟩ := hrow 1
      exact zero_ne_one ((R.annihilate i hi v).symm.trans hv)
    obtain ⟨hk, D', hd, ed⟩ := restrict_chart (n := a - k * (t + 1)) D R.address
      (C.addr i) haddr 1 (by rw [Module.finrank_fin_fun, Nat.mul_succ, Nat.sub_sub])
    obtain ⟨-, T', ht', et⟩ := restrict_chart (n := M - (t + 1)) T R.table
      (C.row i).toAffineMap hrow 1 (by rw [Module.finrank_self, Nat.sub_sub])
    rw [Module.finrank_fin_fun] at hk
    refine ⟨by rw [Nat.mul_succ]; omega, i :: p, D', T', by simp [hp],
      List.nodup_cons.mpr ⟨hnew, hnd⟩, hd, ht', fun x y => ?_⟩
    have hcons : C.Ones (i :: p) x y ↔ (C.network.gate i).bit x y = 1 ∧ C.Ones p x y := by
      simp [Ones]
    rw [hcons, R.exact_domain, C.gate_one, ed, et]
    change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ C.row i y = 1)
    tauto

/-- The all-one path for a single realizing table, with the necessary
minimum dimension and all the refined bias bounds on this very domain. -/
theorem greedy_obstruction (hs : C.PathSeparated h τ) (ht : τ < 1)
    (hm : L (k - 1) a < M - h) :
    let z := a - k * h
    k * h ≤ a ∧ ∃ (p : List (Fin C.size)) (y : Vec M) (D : Vec z →ᵃ[ZMod 2] Vec a),
      p.length = h ∧ p.Nodup ∧ Function.Injective D ∧
      (∀ x, x ∈ Set.range D ↔ C.Ones p x y) ∧ C.network.Separated D τ ∧
      M ≤ L k z ∧ a₀ k M ≤ z ∧
      (∀ s ≤ z, τ < 1 / (2 : ℝ) ^ s →
        (M : ℝ) ≤ L k (z - s) + logb 2 ((1 - τ) / (1 / (2 : ℝ) ^ s - τ))) ∧
      (∀ s ≤ z, 0 ≤ τ → L k (z - s) + (s + 1) < M →
        1 / (2 : ℝ) ^ (s + 1) < τ ∧ logb 2 (1 / τ) < (s : ℝ) + 1) := by
  obtain ⟨hk, p, D, T, hp, hnd, R⟩ := greedy hs ht hm
  have sep := hs p hp.le (T 0) D R.address R.domain
  obtain ⟨hd, ha⟩ := C.network.dimension D sep ht
  exact ⟨hk, p, T 0, D, hp, hnd, R.address, R.domain, sep, hd, ha,
    fun _ => C.network.bias D sep, fun _ => C.network.bias_exponent D sep⟩

#print axioms Rectangle.annihilate
#print axioms greedy
#print axioms greedy_obstruction

end

end SelectiveLookup.Thm6.AffineXor.AndLayer
