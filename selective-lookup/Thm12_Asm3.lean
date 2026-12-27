module

public import Thm12_Asm2

/-!
# Theorem 12: wires and active entries of the assembled net

* `Data.wireCount_eq`: the exact number of wires of `D.net sel`.
* `Data.act y`: the entries whose coefficient gate is `1` at the table `y`;
  `Data.card_act` (a count over the coefficient list), `Data.card_act_eq`
  (`R · (wt y + ∑_j Ct j · #odd rows of map j)`), `Data.E_eq`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (var zOf Xa Yt wt countP_flatten_replicate length_flatten_replicate)

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- Sum over the linear layers by regions. -/
theorem sum_W12 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ g ∈ range D.W12, f g = (∑ i : Fin D.J, ∑ q ∈ range D.V, f (i * D.V + q)) +
      (∑ k : Fin (2 ^ b), f (D.J * D.V + k)) +
        ∑ j : Fin D.JT, ∑ q ∈ range D.Vt, f (D.offT j + q) := by
  rw [W12_eq, sum_range_add, sum_range_add, sum_blocks, sum_blocks,
    ← Fin.sum_univ_eq_sum_range (fun i => ∑ q ∈ range D.V, f (i * D.V + q)),
    ← Fin.sum_univ_eq_sum_range (fun k => f (D.J * D.V + k)),
    ← Fin.sum_univ_eq_sum_range (fun j => ∑ q ∈ range D.Vt, f (D.J * D.V + 2 ^ b + (j * D.Vt + q)))]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
  congr 1
  unfold offT
  ring

theorem sum_src1 : ∑ g ∈ range D.W12, (D.src1L g).length =
    D.J * (16 * (B * b)) + 2 ^ b + D.JT * (16 * 2 ^ b) := by
  rw [sum_W12]
  have h1 : ∀ i : Fin D.J, ∑ q ∈ range D.V, (D.src1L (i * D.V + q)).length = 16 * (B * b) := by
    intro i
    rw [sum_congr rfl fun q hq => by rw [D.src1L_addr i q (mem_range.mp hq)]]
    exact length_src1_sum _ 0 _ (D.hV i)
  have h3 : ∀ j : Fin D.JT, ∑ q ∈ range D.Vt, (D.src1L (D.offT j + q)).length = 16 * 2 ^ b := by
    intro j
    rw [sum_congr rfl fun q hq => by rw [D.src1L_tab j q (mem_range.mp hq)]]
    exact length_src1_sum _ (B * b) _ (D.hVt j)
  rw [sum_congr rfl fun i _ => h1 i, sum_congr rfl fun j _ => h3 j]
  simp [D.src1L_id]

theorem sum_src2 : ∑ g ∈ range D.W12, (D.src2L g).length =
    (∑ i : Fin D.J, (D.am i).v * (D.am i).K) + 2 ^ b + ∑ j : Fin D.JT, (D.tm j).v * (D.tm j).K := by
  rw [sum_W12]
  have h1 : ∀ i : Fin D.J, ∑ q ∈ range D.V, (D.src2L (i * D.V + q)).length =
      (D.am i).v * (D.am i).K := by
    intro i
    rw [sum_congr rfl fun q hq => by rw [D.src2L_addr i q (mem_range.mp hq)]]
    exact length_src2_sum _ _ _ (D.hV i)
  have h3 : ∀ j : Fin D.JT, ∑ q ∈ range D.Vt, (D.src2L (D.offT j + q)).length =
      (D.tm j).v * (D.tm j).K := by
    intro j
    rw [sum_congr rfl fun q hq => by rw [D.src2L_tab j q (mem_range.mp hq)]]
    exact length_src2_sum _ _ _ (D.hVt j)
  rw [sum_congr rfl fun i _ => h1 i, sum_congr rfl fun j _ => h3 j]
  simp [D.src2L_id]

theorem sum_and (sel : D.Sel) : ∑ g ∈ range (D.J * D.E), (D.andSrc sel g).length =
    3 * (D.J * D.E) := by
  have h : ∀ g ∈ range (D.J * D.E), (D.andSrc sel g).length = 3 := by
    intro g hg
    unfold andSrc
    simp [mem_range.mp hg]
  rw [sum_congr rfl h, sum_const, card_range, smul_eq_mul, Nat.mul_comm]

/-- **The number of wires.** -/
theorem wireCount_eq (sel : D.Sel) : (D.net sel).wireCount =
    (B * b + 2 ^ b) + (D.J * (16 * (B * b)) + 2 ^ b + D.JT * (16 * 2 ^ b)) +
      ((∑ i : Fin D.J, (D.am i).v * (D.am i).K) + 2 ^ b +
        ∑ j : Fin D.JT, (D.tm j).v * (D.tm j).K) + 4 * (D.J * D.E) := by
  unfold Net5.wireCount
  have hI : Icc 1 3 = {1, 2, 3} := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have w0 : (D.net sel).width 0 = B * b + 2 ^ b := rfl
  have w1 : (D.net sel).width 1 = D.W12 := rfl
  have w2 : (D.net sel).width 2 = D.W12 := rfl
  have w3 : (D.net sel).width 3 = D.J * D.E := rfl
  rw [w0, w1, w2, w3]
  have s1 : ∀ g, (D.net sel).src 1 g = D.src1L g := fun g => rfl
  have s2 : ∀ g, (D.net sel).src 2 g = D.src2L g := fun g => rfl
  have s3 : ∀ g, (D.net sel).src 3 g = D.andSrc sel g := fun g => rfl
  simp only [s1, s2, s3]
  rw [sum_src1, sum_src2, sum_and]
  ring

/-! ### Active entries -/

/-- The entries active at the table `y`. -/
def act (y : Word b → Bool) : Finset (Fin D.E) :=
  univ.filter fun e => D.base.val (y, fun _ _ => false) 2 (D.coefs.getD e 0) = true

theorem card_act (y : Word b → Bool) :
    (D.act y).card = D.coefs.countP fun s => D.base.val (y, fun _ _ => false) 2 s := by
  unfold act
  rw [← countP_finRange]
  conv_rhs => rw [← List.map_get_finRange D.coefs]
  rw [List.countP_map]
  congr 1
  funext e
  rw [List.getD_eq_getElem _ _ e.2]
  rfl

theorem countP_coefBase (y : Word b → Bool) :
    D.coefBase.countP (fun s => D.base.val (y, fun _ _ => false) 2 s) =
      wt (Yt y) + ∑ j : Fin D.JT, D.Ct j * wt (fun q : Fin (D.tm j).v =>
        mapVal (D.tm j).f (D.tm j).h (Yt y) q) := by
  unfold coefBase
  rw [List.countP_append, List.countP_flatMap]
  congr 1
  · rw [List.countP_map, ← List.map_coe_finRange_eq_range, List.countP_map, countP_finRange]
    unfold wt
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    rw [D.val2_id]
  · rw [← Fin.sum_univ_def]
    refine sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [countP_flatten_replicate, List.countP_map, ← List.map_coe_finRange_eq_range,
      List.countP_map, countP_finRange]
    unfold wt
    congr 2
    ext q
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    rw [D.val2_tab _ j q (lt_of_lt_of_le q.2 (D.hVt j))]
    simp [mapN, q.2]

theorem card_act_eq (y : Word b → Bool) :
    (D.act y).card = D.R * (wt (Yt y) + ∑ j : Fin D.JT, D.Ct j * wt (fun q : Fin (D.tm j).v =>
        mapVal (D.tm j).f (D.tm j).h (Yt y) q)) := by
  rw [card_act, coefs, countP_flatten_replicate, countP_coefBase]

theorem E_eq : D.E = D.R * (2 ^ b + ∑ j : Fin D.JT, D.Ct j * (D.tm j).v) := by
  unfold E coefs
  rw [length_flatten_replicate]
  congr 1
  unfold coefBase
  rw [List.length_append, List.length_map, List.length_range, List.length_flatMap,
    ← Fin.sum_univ_def]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [length_flatten_replicate, List.length_map, List.length_range]

end Data

end Thm12

end

end SelectiveLookup
