module

public import MargulisExpander
public import Lemma3aCorrelation
public import Lemma3aGates
public import WindowShift
public import SelectorLookup
public import WindowBias
public import BlockCode
public import Theorem1FixedGap
public import ComponentCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical Filter
noncomputable section

/-!
# Theorem 1 for Growing Gaps: Charged Lemma 3a Witness and End-to-End Lower Bounds

This file completes the formalization of Theorem 1 of `Paper.typ` for growing promise gaps
`1 ≤ lam n ≤ (s n) ^ C` with `s n * log₂(s n) * (lam n) ^ (2 + ε_gap) = o(2^n)`:
1. `lemma3a_charged_witness`: finite charged Lemma 3a witness existence on `Fin (2 ^ n)` with
   respect to `Cost (bitBank n)`, combining `MargulisExpander`, `ExpanderWalk`,
   `ScheduleExistence`, `Lemma3aCorrelation`, `Lemma3aGates`, `WindowShift`, `SelectorLookup`,
   `WindowBias`, and `BlockCode`.
2. `nbp_lower_bound_sep`: separator-based finite lower bound for `ReadOnceNBP` using
   `component_count` so that `U ^ 2` scales linearly in `lam n`.
3. `theorem1_nbp_growing_gap_lower` and `theorem1_dnnf_growing_gap_lower`: full asymptotic
   Theorem 1 for both syntactic `ReadOnceNBP` and arbitrary-fan-in `DNNF`.
-/

/-! ## Section 1: Bit-Packing Equivalences and Zero-Gate Bit Extraction -/

private theorem testBit_add_two_pow_mul_lt {a b k i : ℕ} (hi : i < k) :
    (a + 2 ^ k * b).testBit i = a.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hk : k = i + (k - i) := (Nat.add_sub_cancel' hi.le).symm
  have hsub : 1 ≤ k - i := by omega
  have h2k : 2 ^ k * b = 2 ^ i * (2 ^ (k - i) * b) := by
    conv_lhs => rw [hk, pow_add]
    ring
  rw [h2k, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  have heven : 2 ∣ 2 ^ (k - i) * b := by
    have : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsub, pow_succ']
    rw [this]
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) b
  rcases heven with ⟨m, hm⟩
  rw [hm, Nat.add_mul_mod_self_left]

private theorem testBit_add_two_pow_mul_ge {a b k j : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).testBit (k + j) = b.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt ha, zero_add]

/-- Bit-packing equivalence `Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b))`. -/
def bitSplitEquiv (a b : ℕ) : Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b)) where
  toFun p :=
    ⟨p.1.val + 2 ^ a * p.2.val, by
      have h1 : p.1.val < 2 ^ a := p.1.isLt
      have h2 : p.2.val < 2 ^ b := p.2.isLt
      rw [pow_add]
      calc
        p.1.val + 2 ^ a * p.2.val < 2 ^ a + 2 ^ a * p.2.val := Nat.add_lt_add_right h1 _
        _ = 2 ^ a * (p.2.val + 1) := by ring
        _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ h2⟩
  invFun x :=
    (⟨x.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩,
     ⟨x.val / 2 ^ a, by
       rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), mul_comm, ← pow_add]
       exact x.isLt⟩)
  left_inv p := by
    rcases p with ⟨x, y⟩
    have hx : x.val < 2 ^ a := x.isLt
    apply Prod.ext <;> apply Fin.ext
    · dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    · dsimp only
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.div_eq_of_lt hx, zero_add]
  right_inv x := by
    apply Fin.ext
    dsimp only
    exact Nat.mod_add_div x.val (2 ^ a)

private theorem bitSplitEquiv_testBit_lt {a b : ℕ} (p : Fin (2 ^ a) × Fin (2 ^ b))
    {i : ℕ} (hi : i < a) :
    (bitSplitEquiv a b p).val.testBit i = p.1.val.testBit i :=
  testBit_add_two_pow_mul_lt hi

private theorem bitSplitEquiv_testBit_ge {a b : ℕ} (p : Fin (2 ^ a) × Fin (2 ^ b)) (j : ℕ) :
    (bitSplitEquiv a b p).val.testBit (a + j) = p.2.val.testBit j :=
  testBit_add_two_pow_mul_ge p.1.isLt

/-- Bit-packing equivalence `(Fin k → Fin (2 ^ b)) ≃ Fin (2 ^ (k * b))`. -/
def finFunEquiv : (k b : ℕ) → (Fin k → Fin (2 ^ b)) ≃ Fin (2 ^ (k * b))
  | 0, b =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun f => funext (fun i => Fin.elim0 i)
      right_inv := fun x => Fin.ext (by
        have := x.isLt
        simp only [zero_mul, pow_zero] at this
        change 0 = x.val
        omega) }
  | k + 1, b =>
    (Fin.consEquiv (fun _ : Fin (k + 1) => Fin (2 ^ b))).symm.trans
      (((Equiv.refl (Fin (2 ^ b))).prodCongr (finFunEquiv k b)).trans
        ((bitSplitEquiv b (k * b)).trans
          (finCongr (by ring_nf))))

private theorem finFunEquiv_testBit :
    ∀ (k b : ℕ) (f : Fin k → Fin (2 ^ b)) (i : Fin k) (j : Fin b),
      (finFunEquiv k b f).val.testBit (i.val * b + j.val) = (f i).val.testBit j.val
  | 0, _, _, i, _ => Fin.elim0 i
  | k + 1, b, f, i, j => by
    refine Fin.cases ?_ ?_ i
    · simp only [finFunEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        finCongr_apply, Fin.val_cast, Fin.val_zero, zero_mul, zero_add]
      rw [bitSplitEquiv_testBit_lt _ j.isLt]
      rfl
    · intro i'
      simp only [finFunEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        finCongr_apply, Fin.val_cast, Fin.val_succ]
      have hidx : (i'.val + 1) * b + j.val = b + (i'.val * b + j.val) := by ring
      rw [hidx, bitSplitEquiv_testBit_ge]
      exact finFunEquiv_testBit k b (fun r => f r.succ) i' j

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Equivalence `ZMod 2 ≃ Fin (2 ^ 1)` sending `z ↦ (decide (z = 1)).toNat`. -/
def zmod2Fin2Equiv : ZMod 2 ≃ Fin (2 ^ 1) where
  toFun z := ⟨if z = 1 then 1 else 0, by split_ifs <;> decide⟩
  invFun x := if x.val = 1 then 1 else 0
  left_inv z := by
    rcases zmod2_cases z with rfl | rfl
    · simp [show (0 : ZMod 2) ≠ 1 from zero_ne_one]
    · simp
  right_inv x := by
    have hlt : x.val < 2 := by simpa using x.isLt
    have hcases : x.val = 0 ∨ x.val = 1 := by omega
    rcases hcases with hx | hx
    · apply Fin.ext
      simp [hx, show (0 : ZMod 2) ≠ 1 from zero_ne_one]
    · apply Fin.ext
      simp [hx]

private theorem zmod2Fin2Equiv_testBit (z : ZMod 2) :
    (zmod2Fin2Equiv z).val.testBit 0 = decide (z = 1) := by
  rcases zmod2_cases z with rfl | rfl
  · simp [zmod2Fin2Equiv, show (0 : ZMod 2) ≠ 1 from zero_ne_one]
  · simp [zmod2Fin2Equiv]

/-- Bit-packing equivalence `(Fin k → ZMod 2) ≃ Fin (2 ^ k)`. -/
def zmod2FunEquiv (k : ℕ) : (Fin k → ZMod 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k)) zmod2Fin2Equiv).trans
    ((finFunEquiv k 1).trans (finCongr (by simp)))

private theorem zmod2FunEquiv_testBit {k : ℕ} (f : Fin k → ZMod 2) (i : Fin k) :
    (zmod2FunEquiv k f).val.testBit i.val = decide (f i = 1) := by
  have h := finFunEquiv_testBit k 1 (fun j => zmod2Fin2Equiv (f j)) i ⟨0, by decide⟩
  simp only [mul_one, add_zero] at h
  rw [zmod2Fin2Equiv_testBit] at h
  exact h

/-- Explicit `val`-preserving equivalence `ZMod n ≃ Fin n` for `[NeZero n]`. -/
def zmodFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun x := (x.val : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

/-- Bit-packing equivalence `Torus m ≃ Fin (2 ^ (2 * m))`. -/
def torusBitEquiv (m : ℕ) : Torus m ≃ Fin (2 ^ (2 * m)) :=
  ((zmodFinEquiv (2 ^ m)).prodCongr (zmodFinEquiv (2 ^ m))).trans
    ((bitSplitEquiv m m).trans (finCongr (by ring_nf)))

private theorem torusBitEquiv_testBit_fst {m : ℕ} (v : Torus m) (i : Fin m) :
    (torusBitEquiv m v).val.testBit i.val = v.1.val.testBit i.val := by
  simp only [torusBitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    finCongr_apply, Fin.val_cast]
  rw [bitSplitEquiv_testBit_lt _ i.isLt]
  rfl

private theorem torusBitEquiv_testBit_snd {m : ℕ} (v : Torus m) (i : Fin m) :
    (torusBitEquiv m v).val.testBit (m + i.val) = v.2.val.testBit i.val := by
  simp only [torusBitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    finCongr_apply, Fin.val_cast]
  rw [bitSplitEquiv_testBit_ge]
  rfl

private theorem testBit_torusBitEquiv_mem_torusBank {D : Type} {m : ℕ} (v : D → Torus m)
    (k : ℕ) (hk : k < 2 * m) :
    (fun d => (torusBitEquiv m (v d)).val.testBit k) ∈ torusBank v := by
  by_cases hlt : k < m
  · left
    refine ⟨⟨k, hlt⟩, ?_⟩
    funext d
    exact (torusBitEquiv_testBit_fst (v d) ⟨k, hlt⟩).symm
  · right
    refine ⟨⟨k - m, by omega⟩, ?_⟩
    funext d
    have heq : m + (k - m) = k := by omega
    have h := torusBitEquiv_testBit_snd (v d) ⟨k - m, by omega⟩
    simpa [heq] using h.symm

/-- Bit-packing equivalence from `OuterSpace (2^bx) (2^bz) (2^by) (Fin (2^bp))`
to `Fin (2 ^ (bx + bz + by + bp))`. -/
def outerBitEquiv (bx bz by_ bp : ℕ) :
    OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)) ≃ Fin (2 ^ (bx + bz + by_ + bp)) :=
  let e1 : (Fin (2 ^ bx) × Fin (2 ^ bz) × Fin (2 ^ by_)) ≃ Fin (2 ^ (bx + (bz + by_))) :=
    ((Equiv.refl (Fin (2 ^ bx))).prodCongr (bitSplitEquiv bz by_)).trans
      (bitSplitEquiv bx (bz + by_))
  (e1.prodCongr (Equiv.refl (Fin (2 ^ bp)))).trans
    ((bitSplitEquiv (bx + (bz + by_)) bp).trans (finCongr (by ring_nf)))

/-- Bit-packing equivalence `OuterSpace (2^bx) (2^bz) (2^by) (Fin (2^bp)) ≃ Torus m_tor`
when `bx + bz + by + bp = 2 * m_tor`. -/
def outerTorusEquiv (bx bz by_ bp m_tor : ℕ) (h : bx + bz + by_ + bp = 2 * m_tor) :
    OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)) ≃ Torus m_tor :=
  (outerBitEquiv bx bz by_ bp).trans ((finCongr (by rw [h])).trans (torusBitEquiv m_tor).symm)

private theorem outerTorusEquiv_x_mem_torusBank {D : Type} {bx bz by_ bp m_tor : ℕ}
    (h : bx + bz + by_ + bp = 2 * m_tor)
    (u : D → OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
    (i : ℕ) (hi : i < bx) :
    (fun d => (u d).1.1.val.testBit i) ∈ torusBank (fun d => outerTorusEquiv bx bz by_ bp m_tor h (u d)) := by
  have heq : (fun d => (u d).1.1.val.testBit i) =
      fun d => (torusBitEquiv m_tor (outerTorusEquiv bx bz by_ bp m_tor h (u d))).val.testBit i := by
    funext d
    simp only [outerTorusEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply,
      Fin.val_cast, outerBitEquiv, Equiv.prodCongr_apply]
    rw [bitSplitEquiv_testBit_lt _ (by omega)]
    simp only [Prod.map_fst, Equiv.trans_apply, Equiv.prodCongr_apply]
    rw [bitSplitEquiv_testBit_lt _ hi]
    rfl
  rw [heq]
  exact testBit_torusBitEquiv_mem_torusBank _ i (by omega)

private theorem outerTorusEquiv_z_mem_torusBank {D : Type} {bx bz by_ bp m_tor : ℕ}
    (h : bx + bz + by_ + bp = 2 * m_tor)
    (u : D → OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
    (i : ℕ) (hi : i < bz) :
    (fun d => (u d).1.2.1.val.testBit i) ∈ torusBank (fun d => outerTorusEquiv bx bz by_ bp m_tor h (u d)) := by
  have heq : (fun d => (u d).1.2.1.val.testBit i) =
      fun d => (torusBitEquiv m_tor (outerTorusEquiv bx bz by_ bp m_tor h (u d))).val.testBit (bx + i) := by
    funext d
    simp only [outerTorusEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply,
      Fin.val_cast, outerBitEquiv, Equiv.prodCongr_apply]
    rw [bitSplitEquiv_testBit_lt _ (by omega)]
    simp only [Prod.map_fst, Equiv.trans_apply, Equiv.prodCongr_apply]
    rw [bitSplitEquiv_testBit_ge, Prod.map_snd, bitSplitEquiv_testBit_lt _ hi]
  rw [heq]
  exact testBit_torusBitEquiv_mem_torusBank _ (bx + i) (by omega)

private theorem outerTorusEquiv_y_mem_torusBank {D : Type} {bx bz by_ bp m_tor : ℕ}
    (h : bx + bz + by_ + bp = 2 * m_tor)
    (u : D → OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
    (i : ℕ) (hi : i < by_) :
    (fun d => (u d).1.2.2.val.testBit i) ∈ torusBank (fun d => outerTorusEquiv bx bz by_ bp m_tor h (u d)) := by
  have heq : (fun d => (u d).1.2.2.val.testBit i) =
      fun d => (torusBitEquiv m_tor (outerTorusEquiv bx bz by_ bp m_tor h (u d))).val.testBit (bx + bz + i) := by
    funext d
    simp only [outerTorusEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply,
      Fin.val_cast, outerBitEquiv, Equiv.prodCongr_apply]
    rw [bitSplitEquiv_testBit_lt _ (by omega)]
    simp only [Prod.map_fst, Equiv.trans_apply, Equiv.prodCongr_apply]
    rw [Nat.add_assoc, bitSplitEquiv_testBit_ge, Prod.map_snd, bitSplitEquiv_testBit_ge]
  rw [heq]
  exact testBit_torusBitEquiv_mem_torusBank _ (bx + bz + i) (by omega)

/-- Full walk address type with outer unused padding `Fin (2 ^ (n - n_addr))`. -/
abbrev FullWalkAddr (bx bz by_ bp r t_step bd' w n n_addr : ℕ) :=
  WalkAddr (OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
    (Fin (t_step * 4) → ZMod 2) r (Fin (2 ^ bd')) w × Fin (2 ^ (n - n_addr))

/-- Bit-packing equivalence `FullWalkAddr ... ≃ Fin (2 ^ n)`. -/
def fullWalkEquiv (bx bz by_ bp m_tor r t_step bd' w n : ℕ)
    (hm : bx + bz + by_ + bp = 2 * m_tor)
    (hn : 2 * m_tor + r * (t_step * 4) + w * bd' ≤ n) :
    FullWalkAddr bx bz by_ bp r t_step bd' w n (2 * m_tor + r * (t_step * 4) + w * bd') ≃
      Fin (2 ^ n) :=
  let e_out : OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)) ≃ Fin (2 ^ (2 * m_tor)) :=
    (outerTorusEquiv bx bz by_ bp m_tor hm).trans (torusBitEquiv m_tor)
  let e_aux : (Fin r → Fin (t_step * 4) → ZMod 2) ≃ Fin (2 ^ (r * (t_step * 4))) :=
    (Equiv.arrowCongr (Equiv.refl (Fin r)) (zmod2FunEquiv (t_step * 4))).trans
      (finFunEquiv r (t_step * 4))
  let e_sh : (Fin w → Fin (2 ^ bd')) ≃ Fin (2 ^ (w * bd')) := finFunEquiv w bd'
  let e_walk : WalkAddr (OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
      (Fin (t_step * 4) → ZMod 2) r (Fin (2 ^ bd')) w ≃
      Fin (2 ^ (2 * m_tor + r * (t_step * 4) + w * bd')) :=
    (e_out.prodCongr (e_aux.prodCongr e_sh)).trans
      (((Equiv.refl _).prodCongr (bitSplitEquiv (r * (t_step * 4)) (w * bd'))).trans
        ((bitSplitEquiv (2 * m_tor) (r * (t_step * 4) + w * bd')).trans
          (finCongr (by ring_nf))))
  (e_walk.prodCongr (Equiv.refl _)).trans
    ((bitSplitEquiv (2 * m_tor + r * (t_step * 4) + w * bd')
      (n - (2 * m_tor + r * (t_step * 4) + w * bd'))).trans
      (finCongr (by rw [Nat.add_sub_cancel' hn])))

private theorem fullWalkEquiv_init_torus_mem {bx bz by_ bp m_tor r t_step bd' w n : ℕ}
    (hm : bx + bz + by_ + bp = 2 * m_tor)
    (hn : 2 * m_tor + r * (t_step * 4) + w * bd' ≤ n) :
    torusBank (fun d : Fin (2 ^ n) =>
      outerTorusEquiv bx bz by_ bp m_tor hm ((fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n hm hn).symm d).1.1) ⊆
      bitBank n := by
  let e := fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n hm hn
  rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · have hEq : (fun d : Fin (2 ^ n) => (outerTorusEquiv bx bz by_ bp m_tor hm (e.symm d).1.1).1.val.testBit i.val) =
        (fun d : Fin (2 ^ n) => d.val.testBit i.val) := by
      funext d
      have hd : d = e (e.symm d) := (e.apply_symm_apply d).symm
      conv_rhs => rw [hd]
      simp only [e, fullWalkEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        finCongr_apply, Fin.val_cast]
      rw [bitSplitEquiv_testBit_lt _ (by omega)]
      simp only [Prod.map_fst, Equiv.trans_apply, Equiv.prodCongr_apply,
        finCongr_apply, Fin.val_cast]
      rw [bitSplitEquiv_testBit_lt _ (by omega)]
      simp only [Prod.map_fst, Equiv.refl_apply, Equiv.trans_apply, torusBitEquiv_testBit_fst]
    change (fun d : Fin (2 ^ n) => (outerTorusEquiv bx bz by_ bp m_tor hm (e.symm d).1.1).1.val.testBit i.val) ∈ bitBank n
    rw [hEq]
    exact testBit_mem_bitBank n ⟨i.val, by omega⟩
  · have hEq : (fun d : Fin (2 ^ n) => (outerTorusEquiv bx bz by_ bp m_tor hm (e.symm d).1.1).2.val.testBit i.val) =
        (fun d : Fin (2 ^ n) => d.val.testBit (m_tor + i.val)) := by
      funext d
      have hd : d = e (e.symm d) := (e.apply_symm_apply d).symm
      conv_rhs => rw [hd]
      simp only [e, fullWalkEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
        finCongr_apply, Fin.val_cast]
      rw [bitSplitEquiv_testBit_lt _ (by omega)]
      simp only [Prod.map_fst, Equiv.trans_apply, Equiv.prodCongr_apply,
        finCongr_apply, Fin.val_cast]
      rw [bitSplitEquiv_testBit_lt _ (by omega)]
      simp only [Prod.map_fst, Equiv.refl_apply, Equiv.trans_apply, torusBitEquiv_testBit_snd]
    change (fun d : Fin (2 ^ n) => (outerTorusEquiv bx bz by_ bp m_tor hm (e.symm d).1.1).2.val.testBit i.val) ∈ bitBank n
    rw [hEq]
    exact testBit_mem_bitBank n ⟨m_tor + i.val, by omega⟩

private theorem fullWalkEquiv_init_aux_mem {bx bz by_ bp m_tor r t_step bd' w n : ℕ}
    (hm : bx + bz + by_ + bp = 2 * m_tor)
    (hn : 2 * m_tor + r * (t_step * 4) + w * bd' ≤ n)
    (i : Fin r) (j : Fin (t_step * 4)) :
    (fun d : Fin (2 ^ n) =>
      decide (((fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n hm hn).symm d).1.2.1 i j = 1)) ∈
      bitBank n := by
  let e := fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n hm hn
  let bitIdx : ℕ := 2 * m_tor + (i.val * (t_step * 4) + j.val)
  have hlt : bitIdx < n := by
    have hi : i.val + 1 ≤ r := i.isLt
    have hj : j.val < t_step * 4 := j.isLt
    have h1 : i.val * (t_step * 4) + j.val < r * (t_step * 4) := by
      calc
        i.val * (t_step * 4) + j.val < i.val * (t_step * 4) + t_step * 4 := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * (t_step * 4) := by ring
        _ ≤ r * (t_step * 4) := Nat.mul_le_mul_right _ hi
    omega
  have hEq : (fun d : Fin (2 ^ n) => decide ((e.symm d).1.2.1 i j = 1)) =
      (fun d : Fin (2 ^ n) => d.val.testBit bitIdx) := by
    funext d
    have hd : d = e (e.symm d) := (e.apply_symm_apply d).symm
    conv_rhs => rw [hd]
    simp only [e, fullWalkEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      finCongr_apply, Fin.val_cast, bitIdx]
    have h1 : i.val * (t_step * 4) + j.val < r * (t_step * 4) := by
      have hi : i.val + 1 ≤ r := i.isLt
      have hj : j.val < t_step * 4 := j.isLt
      calc
        i.val * (t_step * 4) + j.val < i.val * (t_step * 4) + t_step * 4 := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * (t_step * 4) := by ring
        _ ≤ r * (t_step * 4) := Nat.mul_le_mul_right _ hi
    rw [bitSplitEquiv_testBit_lt _ (by omega)]
    simp only [Prod.map_fst, Equiv.trans_apply, Equiv.prodCongr_apply, finCongr_apply, Fin.val_cast]
    rw [bitSplitEquiv_testBit_ge, Prod.map_snd, bitSplitEquiv_testBit_lt _ h1,
      Prod.map_snd, Prod.map_fst, Equiv.trans_apply, finFunEquiv_testBit]
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply,
      zmod2FunEquiv_testBit]
  rw [hEq]
  exact testBit_mem_bitBank n ⟨bitIdx, hlt⟩

private theorem fullWalkEquiv_shiftIdx_mem {bx bz by_ bp m_tor r t_step bd' w n : ℕ}
    (hm : bx + bz + by_ + bp = 2 * m_tor)
    (hn : 2 * m_tor + r * (t_step * 4) + w * bd' ≤ n)
    (t : Fin w) (j : Fin bd') :
    (fun d : Fin (2 ^ n) =>
      ((fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n hm hn).symm d).1.2.2 t |>.val.testBit j.val) ∈
      bitBank n := by
  let e := fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n hm hn
  let bitIdx : ℕ := 2 * m_tor + (r * (t_step * 4) + (t.val * bd' + j.val))
  have h1 : t.val * bd' + j.val < w * bd' := by
    have ht : t.val + 1 ≤ w := t.isLt
    have hj : j.val < bd' := j.isLt
    calc
      t.val * bd' + j.val < t.val * bd' + bd' := Nat.add_lt_add_left hj _
      _ = (t.val + 1) * bd' := by ring
      _ ≤ w * bd' := Nat.mul_le_mul_right _ ht
  have hlt : bitIdx < n := by omega
  have hEq : (fun d : Fin (2 ^ n) => ((e.symm d).1.2.2 t).val.testBit j.val) =
      (fun d : Fin (2 ^ n) => d.val.testBit bitIdx) := by
    funext d
    have hd : d = e (e.symm d) := (e.apply_symm_apply d).symm
    conv_rhs => rw [hd]
    simp only [e, fullWalkEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      finCongr_apply, Fin.val_cast, bitIdx]
    rw [bitSplitEquiv_testBit_lt _ (by omega)]
    simp only [Prod.map_fst, Equiv.trans_apply, Equiv.prodCongr_apply, finCongr_apply, Fin.val_cast]
    rw [bitSplitEquiv_testBit_ge, Prod.map_snd, bitSplitEquiv_testBit_ge,
      Prod.map_snd, Prod.map_snd, finFunEquiv_testBit]
  rw [hEq]
  exact testBit_mem_bitBank n ⟨bitIdx, hlt⟩

/-! ## Section 2: Expander Conjugation, Walk Trajectory Cost, and `walkTable` Circuit Cost -/

/-- Conjugate a permutation family along a bijection `e : X₁ ≃ X₂`. -/
def conjPerm {X₁ X₂ G : Type*} (e : X₁ ≃ X₂) (π : G → Equiv.Perm X₂) (g : G) : Equiv.Perm X₁ :=
  (e.trans ((π g).trans e.symm))

/-- Conjugating a permutation family preserves the operator norm of `avgPermOp _ - unifOp`. -/
theorem opNormLe_avgPermOp_conj {X₁ X₂ G : Type*} [Fintype X₁] [Fintype X₂] [Fintype G]
    (e : X₁ ≃ X₂) (π : G → Equiv.Perm X₂) {ρ : ℝ}
    (hρ : OpNormLe (avgPermOp π - unifOp) ρ) :
    OpNormLe (avgPermOp (conjPerm e π) - unifOp) ρ := by
  refine ⟨hρ.1, fun v => ?_⟩
  let v₂ : X₂ → ℝ := v ∘ e.symm
  have hcard : (Fintype.card X₁ : ℝ) = (Fintype.card X₂ : ℝ) := by
    exact_mod_cast Fintype.card_congr e
  have hnorm_v : uNorm v₂ = uNorm v := by
    unfold uNorm uInner
    congr 1
    rw [hcard]
    congr 1
    exact (Equiv.sum_comp e.symm fun x => v x * v x).trans (by rfl)
  have hmean : mean v₂ = mean v := by
    unfold mean
    rw [hcard]
    congr 1
    exact Equiv.sum_comp e.symm v
  have hnorm_op : uNorm ((avgPermOp (conjPerm e π) - unifOp (X := X₁)) v) =
      uNorm ((avgPermOp π - unifOp (X := X₂)) v₂) := by
    unfold uNorm uInner
    congr 1
    rw [hcard]
    congr 1
    refine (sum_congr rfl fun x _ => ?_).trans
      (Equiv.sum_comp e (fun y : X₂ =>
        (avgPermOp π - unifOp (X := X₂)) v₂ y * (avgPermOp π - unifOp (X := X₂)) v₂ y))
    have heval : (avgPermOp π - unifOp (X := X₂)) v₂ (e x) =
        (avgPermOp (conjPerm e π) - unifOp (X := X₁)) v x := by
      simp only [LinearMap.sub_apply, Pi.sub_apply, avgPermOp_apply, unifOp, LinearMap.coe_mk,
        AddHom.coe_mk, hmean, conjPerm, v₂, Function.comp_apply, Equiv.trans_apply]
    rw [heval]
  rw [hnorm_op, ← hnorm_v]
  exact hρ.2 v₂

private lemma corr_proj_fst {A P : Type*} [Fintype A] [Fintype P] [Nonempty P]
    (f g : A → Bool) :
    corr (fun x : A × P => f x.1) (fun x : A × P => g x.1) = corr f g := by
  unfold corr
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]
  have hP : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hP]

private lemma corr_comp_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : B ≃ A) (f g : A → Bool) :
    corr (f ∘ e) (g ∘ e) = corr f g := by
  unfold corr
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e fun x => (sign (f x) : ℝ) * (sign (g x) : ℝ)

private lemma cost_xor_wire {D : Type} {S : Bank D} {a b : Wire D}
    (ha : a ∈ S) (hb : b ∈ S) :
    Cost S 4 {fun d => xor (a d) (b d)} := by
  let w1 : Wire D := fun d => a d || b d
  let w2 : Wire D := fun d => a d && b d
  let w3 : Wire D := fun d => !(w2 d)
  let w4 : Wire D := fun d => w1 d && w3 d
  have h1 : Cost S 2 ({w1} ∪ {w2}) := (Step.disj ha hb).cost.join (Step.conj ha hb).cost
  have h2 : Cost ({w1} ∪ {w2}) 1 (({w1} ∪ {w2}) ∪ {w3}) :=
    (Step.neg (S := {w1} ∪ {w2}) (a := w2) (by simp)).cost.keep
  have h3 : Cost (({w1} ∪ {w2}) ∪ {w3}) 1 {w4} :=
    (Step.conj (by simp) (by simp)).cost
  have htot : Cost S (2 + 1 + 1) {w4} := (h1.trans h2).trans h3
  have heq : w4 = fun d => xor (a d) (b d) := by
    funext d; dsimp only [w4, w3, w2, w1]; cases a d <;> cases b d <;> rfl
  rw [heq] at htot
  exact htot.mono Set.Subset.rfl (by omega) Set.Subset.rfl

private lemma zmod2_add_decide (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma walkVertexAux_succ_val {X G_aux : Type*} [AddCommGroup G_aux] {r : ℕ}
    (walkPerm : G_aux → Equiv.Perm X) (hr : 0 < r) :
    ∀ (len start : ℕ) (x : X) (h : Fin r → G_aux) (shifts : Fin len → (Fin r → G_aux))
      (k : ℕ) (hk : k < len),
      walkVertexAux walkPerm hr len start x h shifts ⟨k, hk⟩ =
        (Nat.rec (motive := fun _ => X × (Fin r → G_aux)) (x, h)
          (fun t st =>
            (walkPerm (st.2 ⟨(start + t) % r, Nat.mod_lt _ hr⟩) st.1,
             if ht : t < len then st.2 + shifts ⟨t, ht⟩ else st.2))
          k).1
  | 0, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | len + 1, start, x, h, shifts, 0, _ => by
    simp [walkVertexAux]
  | len + 1, start, x, h, shifts, k + 1, hk => by
    rw [show (⟨k + 1, hk⟩ : Fin (len + 1)) = Fin.succ ⟨k, by omega⟩ from rfl,
      walkVertexAux, Fin.cons_succ]
    have ih := walkVertexAux_succ_val walkPerm hr len (start + 1)
      (walkPerm (h ⟨start % r, Nat.mod_lt _ hr⟩) x)
      (h + shifts 0) (fun i => shifts i.succ) k (by omega)
    rw [ih]
    congr 1
    -- Show the `Nat.rec` starting from `(x', h')` for `k` steps equals `Nat.rec` from `(x, h)` for `k + 1` steps.
    have hshift : ∀ t ≤ k,
        (Nat.rec (motive := fun _ => X × (Fin r → G_aux))
          (walkPerm (h ⟨start % r, Nat.mod_lt _ hr⟩) x, h + shifts 0)
          (fun j st =>
            (walkPerm (st.2 ⟨(start + 1 + j) % r, Nat.mod_lt _ hr⟩) st.1,
             if hj : j < len then st.2 + shifts (Fin.succ ⟨j, hj⟩) else st.2))
          t) =
        (Nat.rec (motive := fun _ => X × (Fin r → G_aux)) (x, h)
          (fun j st =>
            (walkPerm (st.2 ⟨(start + j) % r, Nat.mod_lt _ hr⟩) st.1,
             if hj : j < len + 1 then st.2 + shifts ⟨j, hj⟩ else st.2))
          (t + 1)) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.add_zero, Nat.zero_lt_succ, ↓reduceDIte]
        rfl
      | succ t iht =>
        intro ht
        have hprev := iht (by omega)
        simp only [] at hprev ⊢
        rw [hprev]
        have h1 : start + 1 + t = start + (t + 1) := by omega
        simp only [h1]
        congr 1
        by_cases hlt : t < len
        · have hlt' : t + 1 < len + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ t + 1 < len + 1 := by omega
          simp [hlt, hlt']
    exact hshift k le_rfl

/-- Iterative walk state `(vertex, auxState)` at step `k : ℕ` (for `k ≤ w`). -/
private def walkState {X G_aux : Type*} [AddCommGroup G_aux] {r w : ℕ}
    (walkPerm : G_aux → Equiv.Perm X) (hr : 0 < r)
    (x₀ : X) (h₀ : Fin r → G_aux) (shifts : Fin w → (Fin r → G_aux)) :
    ℕ → X × (Fin r → G_aux)
  | 0 => (x₀, h₀)
  | k + 1 =>
    let st := walkState walkPerm hr x₀ h₀ shifts k
    (walkPerm (st.2 ⟨k % r, Nat.mod_lt _ hr⟩) st.1,
     if hk : k < w then st.2 + shifts ⟨k, hk⟩ else st.2)

private lemma walkVertex_eq_walkState {X G_aux : Type*} [AddCommGroup G_aux] {r w : ℕ}
    (walkPerm : G_aux → Equiv.Perm X) (hr : 0 < r)
    (x₀ : X) (h₀ : Fin r → G_aux) (shifts : Fin w → (Fin r → G_aux)) (t : Fin w) :
    walkVertex walkPerm hr x₀ h₀ shifts t = (walkState walkPerm hr x₀ h₀ shifts t.val).1 := by
  have h := walkVertexAux_succ_val walkPerm hr w 0 x₀ h₀ shifts t.val t.isLt
  have hrec : ∀ k, walkState walkPerm hr x₀ h₀ shifts k =
      Nat.rec (motive := fun _ => X × (Fin r → G_aux)) (x₀, h₀)
        (fun j st =>
          (walkPerm (st.2 ⟨(0 + j) % r, Nat.mod_lt _ hr⟩) st.1,
           if hj : j < w then st.2 + shifts ⟨j, hj⟩ else st.2))
        k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [walkState, ih, zero_add]
  simpa [walkVertex, hrec] using h

/-- Gate budget formula for the charged Lemma 3a circuit on `Fin (2 ^ n)`. -/
def lemma3aCost (w r t_step m_tor bx bz by_ bd' b G L ρ h u_G u_L : ℕ) : ℕ :=
  -- Shift-table lookups across `w` steps
  w * (2 ^ bd' * (2 * bd') + (r * (t_step * 4)) * (2 ^ bd' - 1)) +
  -- Walk trajectory updates (`w` MGG steps + `w` auxiliary XOR updates)
  w * (t_step * (34 * m_tor) + 4 * (r * (t_step * 4))) +
  -- `w` window shifts
  w * (bx * (1 + (2 ^ bx + G * ρ) * 3)) +
  -- `w` group-schedule lookups
  w * (2 ^ bz * (2 * bz) + (b * u_G) * (2 ^ bz - 1)) +
  -- `w` slot-schedule lookups
  w * (2 ^ (bz + by_) * (2 * (bz + by_)) + (b * (u_L + h)) * (2 ^ (bz + by_) - 1)) +
  -- First-occurrence routing + single-OR-bank payload evaluation
  (G * (w * b) * (2 * u_G + 2 * u_L + 2 * h + 3) + 2 * (G * ρ * (w * b)) +
    (G * ((2 ^ h - 1) * 4) + G * L * (2 * u_L) + G * (L * 2 ^ h) +
      G * ρ * (L - 1) + 6 * (G * ρ)))

private theorem Cost.iUnion_fin {D : Type} {S : Bank D} {m n : ℕ} (F : Fin m → Bank D)
    (h : ∀ i, Cost S n (F i)) :
    Cost S (m * n) (⋃ i, F i) := by
  have aux (u : Finset (Fin m)) : Cost S (u.card * n) (⋃ i ∈ u, F i) := by
    induction u using Finset.induction_on with
    | empty => exact .free (by simp)
    | @insert i u hi ih =>
      rw [card_insert_of_notMem hi, Nat.succ_mul]
      exact (ih.join (h i)).mono Set.Subset.rfl le_rfl (by simp [Set.union_comm])
  simpa using aux univ

/-- Semantic equality between `walkTable` (pulled back to `Fin (2 ^ n)`) and
`firstOccWalkEval` on the `w * b` walk slots. -/
private theorem walkTable_eq_firstOccWalkEval
    {w r M₀ M₁ b G L ρ h X₀ : ℕ} {P G_aux K : Type} [AddCommGroup G_aux]
    (hbG : b ≤ G) (hr : 0 < r)
    (win : Fin (X₀ + G * ρ) → Bool)
    (grp : GroupSchedule w M₀ b G) (slot : SlotSchedule w M₀ M₁ b L h)
    (walkPerm : G_aux → Equiv.Perm (OuterSpace X₀ M₀ M₁ P))
    (shiftTbl : K → (Fin r → G_aux))
    (A : ColumnPayload G L ρ h)
    {D : Type} (toAddr : D → WalkAddr (OuterSpace X₀ M₀ M₁ P) G_aux r K w) :
    let verts (d : D) (t : Fin w) :=
      walkVertex walkPerm hr (toAddr d).1 (toAddr d).2.1 (shiftTbl ∘ (toAddr d).2.2) t
    let grpSlot : Fin (w * b) → D → Fin G := fun i d =>
      let p := finProdFinEquiv.symm i; grp p.1 (verts d p.1).1.2.1 p.2
    let colSlot : Fin (w * b) → D → Fin L := fun i d =>
      let p := finProdFinEquiv.symm i; (slot p.1 (verts d p.1).1.2.1 (verts d p.1).1.2.2 p.2).1
    let maskSlot : Fin (w * b) → D → ColumnWord h := fun i d =>
      let p := finProdFinEquiv.symm i; (slot p.1 (verts d p.1).1.2.1 (verts d p.1).1.2.2 p.2).2
    let winSlot : Fin (w * b) → Fin ρ → Wire D := fun i j d =>
      let p := finProdFinEquiv.symm i
      win (windowIndex (verts d p.1).1.1 (finProdFinEquiv (⟨p.2.val, lt_of_lt_of_le p.2.isLt hbG⟩, j)))
    (fun d => walkTable win grp slot walkPerm hr shiftTbl A (toAddr d)) =
      firstOccWalkEval grpSlot colSlot maskSlot winSlot A := by
  intro verts grpSlot colSlot maskSlot winSlot
  funext d
  -- Compare signs (since `sign a = sign b ↔ a = b` on `Bool`).
  suffices hsign :
      (sign (walkTable win grp slot walkPerm hr shiftTbl A (toAddr d)) : ℝ) =
        (sign (firstOccWalkEval grpSlot colSlot maskSlot winSlot A d) : ℝ) by
    cases h1 : walkTable win grp slot walkPerm hr shiftTbl A (toAddr d) <;>
      cases h2 : firstOccWalkEval grpSlot colSlot maskSlot winSlot A d <;>
      simp [h1, h2, sign] at hsign ⊢ <;> norm_num at hsign
  let zs := walkZ walkPerm hr shiftTbl (toAddr d)
  let gseq := walkGroups grp zs
  let π := kerPartition gseq
  -- Show `isFirstSlot π t s = isFirstOcc grpSlot (grpSlot (t,s) d) (t,s) d`.
  have hfirst_eq : ∀ (t : Fin w) (s : Fin b),
      isFirstSlot π t s =
        isFirstOcc grpSlot (grpSlot (finProdFinEquiv (t, s)) d) (finProdFinEquiv (t, s)) d := by
    intro t s
    let idx := finProdFinEquiv (t, s)
    have hg_eq : ∀ i : Fin (w * b), grpSlot i d = gseq i := by
      intro i
      rfl
    apply Bool.eq_iff_iff.mpr
    simp only [isFirstSlot, isFirstOcc, slotMatch, seenBefore, hg_eq, decide_true, Bool.true_and,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and]
    change blockRep π idx = idx ↔ ∀ i : Fin (w * b), i.val < idx.val → gseq i ≠ gseq idx
    unfold blockRep
    have hpart : π.part idx = univ.filter fun i : Fin (w * b) => gseq i = gseq idx := by
      ext i
      dsimp only [π]
      rw [kerPartition, Finpartition.mem_part_ofSetoid_iff_rel]
      simp [eq_comm]
    have hidx_mem : idx ∈ π.part idx := π.mem_part_self.mpr (mem_univ idx)
    have hne : (π.part idx).Nonempty := ⟨idx, hidx_mem⟩
    constructor
    · intro hmin i hi hgi
      have himem : i ∈ π.part idx := by rw [hpart]; exact mem_filter.mpr ⟨mem_univ _, hgi⟩
      have hle : (π.part idx).min' hne ≤ i := Finset.min'_le _ _ himem
      rw [hmin] at hle
      exact absurd hle (not_le_of_gt hi)
    · intro hall
      have hmem : (π.part idx).min' hne ∈ π.part idx := Finset.min'_mem _ _
      have hle : (π.part idx).min' hne ≤ idx := Finset.min'_le _ _ hidx_mem
      have hmem' : (π.part idx).min' hne ∈ univ.filter (fun i : Fin (w * b) => gseq i = gseq idx) :=
        hpart ▸ hmem
      have hgi : gseq ((π.part idx).min' hne) = gseq idx := (mem_filter.mp hmem').2
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact absurd hgi (hall _ hlt)
      · exact heq
  -- Expand LHS sign via `sign_fixedWalkTable` and `prod_sign_windowParity`.
  rw [walkTable, sign_fixedWalkTable]
  have hlhs :
      (∏ t : Fin w, (sign (timeBit win grp slot π A t (verts d t).1) : ℝ)) =
        ∏ t : Fin w, ∏ s : Fin b, ∏ j : Fin ρ,
          (sign (isFirstSlot π t s &&
            winSlot (finProdFinEquiv (t, s)) j d &&
            columnParity (A (grp t (verts d t).1.2.1 s,
              (slot t (verts d t).1.2.1 (verts d t).1.2.2 s).1) j)
              (slot t (verts d t).1.2.1 (verts d t).1.2.2 s).2) : ℝ) := by
    refine prod_congr rfl fun t _ => ?_
    unfold timeBit
    have hw_int := prod_sign_windowParity win (timeRowVec grp slot π A t (verts d t).1.2.1 (verts d t).1.2.2) (verts d t).1.1
    have hw_r : (sign (windowParity win (timeRowVec grp slot π A t (verts d t).1.2.1 (verts d t).1.2.2) (verts d t).1.1) : ℝ) =
        ∏ idx : Fin (G * ρ),
          (if timeRowVec grp slot π A t (verts d t).1.2.1 (verts d t).1.2.2 idx then
            (sign (win (windowIndex (verts d t).1.1 idx)) : ℝ) else 1) := by
      have h1 : (∏ idx ∈ univ.filter (fun idx => timeRowVec grp slot π A t (verts d t).1.2.1 (verts d t).1.2.2 idx),
          (sign (win (windowIndex (verts d t).1.1 idx)) : ℝ)) =
        (sign (windowParity win (timeRowVec grp slot π A t (verts d t).1.2.1 (verts d t).1.2.2) (verts d t).1.1) : ℝ) := by
        exact_mod_cast hw_int
      rw [← h1, Finset.prod_filter]
    rw [hw_r]
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    have hsplit_g :
        (∏ gIdx : Fin G, ∏ j : Fin ρ,
            if timeRowVec grp slot π A t (verts d t).1.2.1 (verts d t).1.2.2 (finProdFinEquiv (gIdx, j)) then
              (sign (win (windowIndex (verts d t).1.1 (finProdFinEquiv (gIdx, j)))) : ℝ) else 1) =
        ∏ s : Fin b, ∏ j : Fin ρ,
          (sign (isFirstSlot π t s &&
            winSlot (finProdFinEquiv (t, s)) j d &&
            columnParity (A (grp t (verts d t).1.2.1 s,
              (slot t (verts d t).1.2.1 (verts d t).1.2.2 s).1) j)
              (slot t (verts d t).1.2.1 (verts d t).1.2.2 s).2) : ℝ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin G))) (p := fun gIdx => gIdx.val < b)]
      have hhi_one :
          (∏ gIdx ∈ univ.filter (fun gIdx : Fin G => ¬ gIdx.val < b), ∏ j : Fin ρ,
              if timeRowVec grp slot π A t (verts d t).1.2.1 (verts d t).1.2.2 (finProdFinEquiv (gIdx, j)) then
                (sign (win (windowIndex (verts d t).1.1 (finProdFinEquiv (gIdx, j)))) : ℝ) else 1) = 1 := by
        refine prod_eq_one fun gIdx hgIdx => prod_eq_one fun j _ => ?_
        have hnot : ¬ gIdx.val < b := (mem_filter.mp hgIdx).2
        simp [timeRowVec, hnot]
      rw [hhi_one, mul_one]
      refine Finset.prod_bij (fun gIdx hgIdx => (⟨gIdx.val, (mem_filter.mp hgIdx).2⟩ : Fin b))
        (fun _ _ => mem_univ _)
        (fun a₁ _ a₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
        (fun s _ => ⟨⟨s.val, lt_of_lt_of_le s.isLt hbG⟩, mem_filter.mpr ⟨mem_univ _, s.isLt⟩, Fin.ext rfl⟩)
        (fun gIdx hgIdx => ?_)
      have hlt : gIdx.val < b := (mem_filter.mp hgIdx).2
      refine prod_congr rfl fun j _ => ?_
      simp only [timeRowVec, Equiv.symm_apply_apply, hlt, ↓reduceDIte, winSlot]
      have hfin_eq : (⟨gIdx.val, lt_of_lt_of_le hlt hbG⟩ : Fin G) = gIdx := Fin.ext rfl
      rw [hfin_eq]
      cases isFirstSlot π t ⟨gIdx.val, hlt⟩ <;>
        cases columnParity (A (grp t (verts d t).1.2.1 ⟨gIdx.val, hlt⟩,
          (slot t (verts d t).1.2.1 (verts d t).1.2.2 ⟨gIdx.val, hlt⟩).1) j)
          (slot t (verts d t).1.2.1 (verts d t).1.2.2 ⟨gIdx.val, hlt⟩).2 <;>
        cases win (windowIndex (verts d t).1.1 (finProdFinEquiv (gIdx, j))) <;>
        simp [sign]
    exact hsplit_g
  rw [hlhs]
  -- Expand RHS sign via `wireParity` definition.
  have hrhs :
      (sign (firstOccWalkEval grpSlot colSlot maskSlot winSlot A d) : ℝ) =
        ∏ p : Fin (w * b) × Fin ρ,
          (sign (isFirstOcc grpSlot (grpSlot p.1 d) p.1 d && winSlot p.1 p.2 d &&
            columnParity (A (grpSlot p.1 d, colSlot p.1 d) p.2) (maskSlot p.1 d)) : ℝ) := by
    unfold firstOccWalkEval wireParity
    have hprod_pm : ∀ (S : Finset (Fin (w * b) × Fin ρ)) (f : Fin (w * b) × Fin ρ → Bool),
        (∏ p ∈ S, sign (f p)) = 1 ∨ (∏ p ∈ S, sign (f p)) = -1 := by
      intro S f
      induction S using Finset.induction_on with
      | empty => left; simp
      | insert a S ha ih =>
        rw [prod_insert ha]
        rcases ih with h | h
        · rw [h]; cases f a <;> simp [sign]
        · rw [h]; cases f a <;> simp [sign]
    have hsign_dec : ∀ x : ℤ, (x = 1 ∨ x = -1) → sign (decide (x ≠ 1)) = x := by
      intro x hx; rcases hx with rfl | rfl <;> decide
    have hint : sign (decide ((∏ p : Fin (w * b) × Fin ρ,
        sign (isFirstOcc grpSlot (grpSlot p.1 d) p.1 d && winSlot p.1 p.2 d &&
          columnParity (A (grpSlot p.1 d, colSlot p.1 d) p.2) (maskSlot p.1 d))) ≠ 1)) =
      ∏ p : Fin (w * b) × Fin ρ,
        sign (isFirstOcc grpSlot (grpSlot p.1 d) p.1 d && winSlot p.1 p.2 d &&
          columnParity (A (grpSlot p.1 d, colSlot p.1 d) p.2) (maskSlot p.1 d)) :=
      hsign_dec _ (hprod_pm univ _)
    exact_mod_cast hint
  rw [hrhs, Fintype.prod_prod_type, ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => prod_congr rfl fun s _ => prod_congr rfl fun j _ => ?_
  rw [hfirst_eq t s]
  simp only [grpSlot, colSlot, maskSlot, Equiv.symm_apply_apply]

/-- Full circuit cost of `walkTable` on `Fin (2 ^ n)` with respect to `bitBank n`. -/
theorem walkTable_cost
    {w r t_step m_tor bx bz by_ bp bd' b G L ρ h u_G u_L n : ℕ}
    (hr : 0 < r) (hl : 0 < L) (hbG : b ≤ G)
    (hm : bx + bz + by_ + bp = 2 * m_tor)
    (hn : 2 * m_tor + r * (t_step * 4) + w * bd' ≤ n)
    (hGcode : G ≤ 2 ^ u_G) (hLcode : L ≤ 2 ^ u_L)
    (win : Fin (2 ^ bx + G * ρ) → Bool)
    (grp : GroupSchedule w (2 ^ bz) b G)
    (slot : SlotSchedule w (2 ^ bz) (2 ^ by_) b L h)
    (shiftTbl : Fin (2 ^ bd') → (Fin r → Fin (t_step * 4) → ZMod 2))
    (A : ColumnPayload G L ρ h) :
    let e_out := outerTorusEquiv bx bz by_ bp m_tor hm
    let walkPerm := conjPerm e_out (permPowBits (mggMoves m_tor) t_step)
    let e_full := fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n hm hn
    Cost (bitBank n) (lemma3aCost w r t_step m_tor bx bz by_ bd' b G L ρ h u_G u_L)
      {fun d : Fin (2 ^ n) =>
        walkTable win grp slot walkPerm hr shiftTbl A (e_full.symm d).1} := by
  intro e_out walkPerm e_full
  let toAddr : Fin (2 ^ n) →
      WalkAddr (OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
        (Fin (t_step * 4) → ZMod 2) r (Fin (2 ^ bd')) w :=
    fun d => (e_full.symm d).1
  let st (k : ℕ) (d : Fin (2 ^ n)) :=
    walkState walkPerm hr (toAddr d).1 (toAddr d).2.1 (shiftTbl ∘ (toAddr d).2.2) k
  let verts (t : Fin w) (d : Fin (2 ^ n)) :=
    walkVertex walkPerm hr (toAddr d).1 (toAddr d).2.1 (shiftTbl ∘ (toAddr d).2.2) t
  have hverts_eq : ∀ (t : Fin w) (d : Fin (2 ^ n)), verts t d = (st t.val d).1 :=
    fun t d => walkVertex_eq_walkState walkPerm hr _ _ _ t
  -- Stage 1: Shift-table lookups across all `w` steps.
  let shiftWire (t : Fin w) (p : Fin r × Fin (t_step * 4)) : Wire (Fin (2 ^ n)) :=
    fun d => decide (shiftTbl ((toAddr d).2.2 t) p.1 p.2 = 1)
  have hS1 : Cost (bitBank n)
      (w * (2 ^ bd' * (2 * bd') + (r * (t_step * 4)) * (2 ^ bd' - 1)))
      (⋃ t : Fin w, Set.range (shiftWire t)) := by
    refine Cost.iUnion_fin (fun t => Set.range (shiftWire t)) fun t => ?_
    simpa [Fintype.card_prod, Fintype.card_fin] using
      binaryLookup_cost (selectorBinaryCode (le_refl (2 ^ bd')))
        (fun d => (toAddr d).2.2 t)
        (fun (p : Fin r × Fin (t_step * 4)) (k : Fin (2 ^ bd')) => decide (shiftTbl k p.1 p.2 = 1))
        (false_mem_bitBank n) (true_mem_bitBank n)
        (fun j => fullWalkEquiv_shiftIdx_mem hm hn t j)
  let B1 : Bank (Fin (2 ^ n)) := bitBank n ∪ ⋃ t : Fin w, Set.range (shiftWire t)
  -- Stage 2: Walk trajectory states `st 0, st 1, ..., st w`.
  let auxBank (k : ℕ) : Bank (Fin (2 ^ n)) :=
    Set.range (fun p : Fin r × Fin (t_step * 4) => fun d => decide ((st k d).2 p.1 p.2 = 1))
  let stateBank (k : ℕ) : Bank (Fin (2 ^ n)) :=
    torusBank (fun d => e_out (st k d).1) ∪ auxBank k
  have hstep_walk : ∀ k : ℕ, k < w →
      Cost (B1 ∪ stateBank k) (t_step * (34 * m_tor) + 4 * (r * (t_step * 4)))
        (stateBank (k + 1)) := by
    intro k hk
    -- MGG vertex update
    have hmgg : Cost (B1 ∪ stateBank k) (t_step * (34 * m_tor))
        (torusBank (fun d => e_out (st (k + 1) d).1)) := by
      let v : Fin (2 ^ n) → Torus m_tor := fun d => e_out (st k d).1
      let bs : Fin (2 ^ n) → Fin (t_step * 4) → ZMod 2 :=
        fun d => (st k d).2 ⟨k % r, Nat.mod_lt _ hr⟩
      have hcost := mggWalkBits_cost m_tor t_step v bs
      have hsub : torusBank v ∪ movesBitsBank bs ⊆ B1 ∪ stateBank k := by
        refine Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) ?_
        rintro _ ⟨j, rfl⟩
        exact Or.inr (Or.inr ⟨(⟨k % r, Nat.mod_lt _ hr⟩, j), rfl⟩)
      have hnext_eq : (fun d => permPowBits (mggMoves m_tor) t_step (bs d) (v d)) =
          (fun d => e_out (st (k + 1) d).1) := by
        funext d
        simp only [st, walkState, walkPerm, conjPerm, Equiv.trans_apply, Equiv.apply_symm_apply,
          v, bs]
      rw [hnext_eq] at hcost
      exact hcost.mono hsub le_rfl Set.Subset.rfl
    -- Auxiliary XOR update
    have haux : Cost (B1 ∪ stateBank k) (4 * (r * (t_step * 4))) (auxBank (k + 1)) := by
      have hall := Cost.all
        (fun p : Fin r × Fin (t_step * 4) => fun d => decide ((st (k + 1) d).2 p.1 p.2 = 1))
        fun p => by
          have ha : (fun d => decide ((st k d).2 p.1 p.2 = 1)) ∈ B1 ∪ stateBank k :=
            Or.inr (Or.inr ⟨p, rfl⟩)
          have hb : shiftWire ⟨k, hk⟩ p ∈ B1 ∪ stateBank k :=
            Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ⟨p, rfl⟩⟩))
          have hxor := cost_xor_wire ha hb
          have heq : (fun d => xor (decide ((st k d).2 p.1 p.2 = 1)) (shiftWire ⟨k, hk⟩ p d)) =
              (fun d => decide ((st (k + 1) d).2 p.1 p.2 = 1)) := by
            funext d
            simp only [st, walkState, hk, ↓reduceDIte, Pi.add_apply, shiftWire,
              Function.comp_apply, zmod2_add_decide]
          rwa [heq] at hxor
      refine hall.mono Set.Subset.rfl ?_ Set.Subset.rfl
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring_nf; exact le_rfl
    exact hmgg.join haux
  have hS2_aux : ∀ k ≤ w,
      Cost B1 (k * (t_step * (34 * m_tor) + 4 * (r * (t_step * 4))))
        (⋃ j : Fin (k + 1), stateBank j.val) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine Cost.free ?_
      refine Set.iUnion_subset fun j => ?_
      have hj0 : j.val = 0 := by omega
      rw [hj0]
      refine Set.union_subset ?_ ?_
      · exact (fullWalkEquiv_init_torus_mem hm hn).trans Set.subset_union_left
      · rintro _ ⟨⟨i, l⟩, rfl⟩
        exact Or.inl (fullWalkEquiv_init_aux_mem hm hn i l)
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul]
      apply (ih (by omega)).keep.trans
      have hst := hstep_walk k (by omega)
      have hsub : B1 ∪ stateBank k ⊆ B1 ∪ ⋃ j : Fin (k + 1), stateBank j.val :=
        Set.union_subset Set.subset_union_left
          ((Set.subset_iUnion (fun j : Fin (k + 1) => stateBank j.val) ⟨k, Nat.lt_succ_self k⟩).trans
            Set.subset_union_right)
      apply (hst.mono hsub le_rfl Set.Subset.rfl).keep.mono Set.Subset.rfl le_rfl
      refine Set.iUnion_subset fun j => ?_
      by_cases hj : j.val < k + 1
      · exact (Set.subset_iUnion (fun i : Fin (k + 1) => stateBank i.val) ⟨j.val, hj⟩).trans
          (Set.subset_union_right.trans Set.subset_union_left)
      · have hjeq : j.val = k + 1 := by omega
        rw [hjeq]
        exact Set.subset_union_right
  let B2 : Bank (Fin (2 ^ n)) := B1 ∪ ⋃ j : Fin (w + 1), stateBank j.val
  have htor_mem : ∀ (t : Fin w), torusBank (fun d => e_out (verts t d)) ⊆ B2 := by
    intro t
    have hEq : (fun d => e_out (verts t d)) = (fun d => e_out (st t.val d).1) :=
      funext fun d => congrArg e_out (hverts_eq t d)
    rw [hEq]
    exact Set.subset_union_left.trans
      ((Set.subset_iUnion (fun j : Fin (w + 1) => stateBank j.val) ⟨t.val, by omega⟩).trans
        Set.subset_union_right)
  have hzB2 : (fun _ : Fin (2 ^ n) => false) ∈ B2 := Or.inl (Or.inl (false_mem_bitBank n))
  have hoB2 : (fun _ : Fin (2 ^ n) => true) ∈ B2 := Or.inl (Or.inl (true_mem_bitBank n))
  -- Stage 3: `w` window shifts.
  let winAt (t : Fin w) (idx : Fin (G * ρ)) : Wire (Fin (2 ^ n)) :=
    fun d => win (windowIndex (verts t d).1.1 idx)
  have hS3 : Cost B2 (w * (bx * (1 + (2 ^ bx + G * ρ) * 3)))
      (⋃ t : Fin w, Set.range (winAt t)) := by
    refine Cost.iUnion_fin (fun t => Set.range (winAt t)) fun t => ?_
    exact windowShift_cost win (fun d => (verts t d).1.1) bx le_rfl hzB2 hoB2
      fun j hj => htor_mem t (outerTorusEquiv_x_mem_torusBank hm (verts t) j hj)
  -- Stage 4: `w` group-schedule lookups.
  let gCode : Fin G ↪ (Fin u_G → Bool) := selectorBinaryCode hGcode
  let colCode : Fin L ↪ (Fin u_L → Bool) := selectorBinaryCode hLcode
  let grpAt (t : Fin w) (p : Fin b × Fin u_G) : Wire (Fin (2 ^ n)) :=
    fun d => gCode (grp t (verts t d).1.2.1 p.1) p.2
  have hS4 : Cost B2 (w * (2 ^ bz * (2 * bz) + (b * u_G) * (2 ^ bz - 1)))
      (⋃ t : Fin w, Set.range (grpAt t)) := by
    refine Cost.iUnion_fin (fun t => Set.range (grpAt t)) fun t => ?_
    simpa [Fintype.card_prod, Fintype.card_fin] using
      binaryLookup_cost (selectorBinaryCode (le_refl (2 ^ bz)))
        (fun d => (verts t d).1.2.1)
        (fun (p : Fin b × Fin u_G) (z : Fin (2 ^ bz)) => gCode (grp t z p.1) p.2)
        hzB2 hoB2
        (fun j => htor_mem t (outerTorusEquiv_z_mem_torusBank hm (verts t) j.val j.isLt))
  -- Stage 5: `w` slot-schedule lookups.
  let slotAt (t : Fin w) (p : (Fin b × Fin u_L) ⊕ (Fin b × Fin h)) : Wire (Fin (2 ^ n)) :=
    match p with
    | Sum.inl (s, j) => fun d => colCode (slot t (verts t d).1.2.1 (verts t d).1.2.2 s).1 j
    | Sum.inr (s, k) => fun d => (slot t (verts t d).1.2.1 (verts t d).1.2.2 s).2 k
  have hS5 : Cost B2 (w * (2 ^ (bz + by_) * (2 * (bz + by_)) + (b * (u_L + h)) * (2 ^ (bz + by_) - 1)))
      (⋃ t : Fin w, Set.range (slotAt t)) := by
    refine Cost.iUnion_fin (fun t => Set.range (slotAt t)) fun t => ?_
    let zy : Fin (2 ^ n) → Fin (2 ^ (bz + by_)) :=
      fun d => bitSplitEquiv bz by_ ((verts t d).1.2.1, (verts t d).1.2.2)
    let tbl : (Fin b × Fin u_L) ⊕ (Fin b × Fin h) → Fin (2 ^ (bz + by_)) → Bool :=
      fun p k =>
        let z := (bitSplitEquiv bz by_ |>.symm k).1
        let y := (bitSplitEquiv bz by_ |>.symm k).2
        match p with
        | Sum.inl (s, j) => colCode (slot t z y s).1 j
        | Sum.inr (s, q) => (slot t z y s).2 q
    have hlk := binaryLookup_cost (selectorBinaryCode (le_refl (2 ^ (bz + by_))))
      zy tbl hzB2 hoB2 fun j => by
        change (fun d => (zy d).val.testBit j.val) ∈ B2
        by_cases hj : j.val < bz
        · have heq : (fun d => (zy d).val.testBit j.val) =
              (fun d => (verts t d).1.2.1.val.testBit j.val) := by
            funext d; exact bitSplitEquiv_testBit_lt _ hj
          rw [heq]
          exact htor_mem t (outerTorusEquiv_z_mem_torusBank hm (verts t) j.val hj)
        · have heq : (fun d => (zy d).val.testBit j.val) =
              (fun d => (verts t d).1.2.2.val.testBit (j.val - bz)) := by
            funext d
            have hadd : bz + (j.val - bz) = j.val := by omega
            have hb := bitSplitEquiv_testBit_ge ((verts t d).1.2.1, (verts t d).1.2.2) (j.val - bz)
            simpa [zy, hadd] using hb
          rw [heq]
          exact htor_mem t (outerTorusEquiv_y_mem_torusBank hm (verts t) (j.val - bz) (by omega))
    have hrange_eq : Set.range (fun p d => tbl p (zy d)) = Set.range (slotAt t) := by
      ext f
      simp only [Set.mem_range]
      refine exists_congr fun p => ?_
      have hfun : (fun d => tbl p (zy d)) = slotAt t p := by
        funext d
        cases p with
        | inl q => simp [tbl, zy, slotAt]
        | inr q => simp [tbl, zy, slotAt]
      rw [hfun]
    rw [hrange_eq] at hlk
    refine hlk.mono Set.Subset.rfl ?_ Set.Subset.rfl
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : b * u_L + b * h = b * (u_L + h) := by ring
    rw [this]
  -- Stage 6: Combine Stages 1-5 and apply `lemma3a_walk_payload_cost`.
  let B3 : Bank (Fin (2 ^ n)) :=
    B2 ∪ ((⋃ t : Fin w, Set.range (winAt t)) ∪
          (⋃ t : Fin w, Set.range (grpAt t)) ∪
          (⋃ t : Fin w, Set.range (slotAt t)))
  let grpSlot : Fin (w * b) → Fin (2 ^ n) → Fin G := fun i d =>
    let p := finProdFinEquiv.symm i; grp p.1 (verts p.1 d).1.2.1 p.2
  let colSlot : Fin (w * b) → Fin (2 ^ n) → Fin L := fun i d =>
    let p := finProdFinEquiv.symm i; (slot p.1 (verts p.1 d).1.2.1 (verts p.1 d).1.2.2 p.2).1
  let maskSlot : Fin (w * b) → Fin (2 ^ n) → ColumnWord h := fun i d =>
    let p := finProdFinEquiv.symm i; (slot p.1 (verts p.1 d).1.2.1 (verts p.1 d).1.2.2 p.2).2
  let winSlot : Fin (w * b) → Fin ρ → Wire (Fin (2 ^ n)) := fun i j d =>
    let p := finProdFinEquiv.symm i
    win (windowIndex (verts p.1 d).1.1 (finProdFinEquiv (⟨p.2.val, lt_of_lt_of_le p.2.isLt hbG⟩, j)))
  have hS6 := lemma3a_walk_payload_cost (U := B3) gCode colCode hl grpSlot colSlot maskSlot winSlot A
    (Or.inl hzB2) (Or.inl hoB2)
    (fun i j => Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm i).1,
      ⟨((finProdFinEquiv.symm i).2, j), rfl⟩⟩))))
    (fun i j => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm i).1,
      ⟨Sum.inl ((finProdFinEquiv.symm i).2, j), rfl⟩⟩)))
    (fun i k => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm i).1,
      ⟨Sum.inr ((finProdFinEquiv.symm i).2, k), rfl⟩⟩)))
    (fun i j => Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(finProdFinEquiv.symm i).1,
      ⟨finProdFinEquiv (⟨(finProdFinEquiv.symm i).2.val,
        lt_of_lt_of_le (finProdFinEquiv.symm i).2.isLt hbG⟩, j), rfl⟩⟩))))
  have hEq_eval := walkTable_eq_firstOccWalkEval hbG hr win grp slot walkPerm shiftTbl A toAddr
  rw [← hEq_eval] at hS6
  have hcomb := (hS1.keep.trans (hS2_aux w le_rfl).keep).trans (((hS3.join hS4).join hS5).keep.trans hS6)
  refine hcomb.mono Set.Subset.rfl ?_ Set.Subset.rfl
  unfold lemma3aCost
  omega

/-! ## Section 3: Finite Charged Lemma 3a Witness (`lemma3a_charged_witness`) -/

/-- Numerical hypotheses for the finite charged Lemma 3a witness construction on `Fin (2 ^ n)`. -/
structure Lemma3aBudget
    (w r t_step m_tor bx bz by_ bp bd' b G L ρ h d u_G u_L U n q_win a_sched : ℕ) (δ : ℝ) : Prop where
  hr : 0 < r
  hdvd : r ∣ w
  hL : 0 < L
  hG : 0 < G
  hbG : b ≤ G
  hU : 1 ≤ U
  hm : bx + bz + by_ + bp = 2 * m_tor
  hn : 2 * m_tor + r * (t_step * 4) + w * bd' ≤ n
  hGcode : G ≤ 2 ^ u_G
  hLcode : L ≤ 2 ^ u_L
  hδ0 : 0 ≤ δ
  hδ1 : δ ≤ 1
  -- Window bias at rate `q_win` with `q_win⁻¹ ≤ δ`
  hq_win : 1 ≤ q_win
  hq_win_δ : (q_win : ℝ)⁻¹ ≤ δ
  hwin_X : 2 * q_win ^ 2 * (G * ρ + 1) ≤ 2 ^ bx
  -- Group & slot schedule parameter `a_sched`
  ha_sched : 0 < a_sched
  hd_cell : G * L ≤ a_sched * d
  hgrp_union :
    let m₀ := ⌊δ * (2 ^ bz : ℕ) / 2⌋₊ + 1
    (w : ℝ) * 2 ^ G * ((2 ^ bz).choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a_sched)) +
      ((2 ^ bz : ℕ) : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) < 1
  hslot_union :
    let m₁ := ⌊δ * (2 ^ bz : ℕ) * (2 ^ by_ : ℕ) / 2⌋₊ + 1
    (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d) *
      (((2 ^ bz * 2 ^ by_).choose m₁ : ℕ) : ℝ) *
      Real.exp ((m₁ : ℝ) * ((a_sched : ℝ) - 3 * (b : ℝ) / (80 * (a_sched : ℝ) ^ 2))) < 1
  -- Expander power amplification & auxiliary shift multiset
  ht_exp : ((49 / 50 : ℝ) ^ t_step) ≤ δ ^ 2
  hshift_union :
    2 * ((2 : ℝ) ^ (r * (t_step * 4)) - 1) * Real.exp (-((2 ^ bd' : ℕ) : ℝ) * δ ^ 2 / 2) < 1
  -- Correlation bound dominates `1 / (2 * U ^ 2)`
  hcorr :
    (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) * ((2 * w).factorial : ℝ) *
      (8 : ℝ) ^ w * δ ^ (w - 3 * (w / r) - 2 * w / a_sched) ≤ (2 * (U : ℝ) ^ 2)⁻¹

/-- **Finite Charged Lemma 3a Witness on `Fin (2 ^ n)`.**
Under the numerical hypotheses `Lemma3aBudget`, there exists a family
`Z : Finset (Fin (2 ^ n) → Bool)` of Boolean truth tables such that:
1. Population: `2 ^ (h * ρ * (G * L)) ≤ Z.card * 2 ^ (G * L + h * ρ * d)`.
2. Charged circuit cost: every `f ∈ Z` satisfies `Cost (bitBank n) (lemma3aCost ...) {f}`.
3. Coherence: distinct `f, g ∈ Z` satisfy `(2 : ℤ) * (U : ℤ) ^ 2 * |dot univ f g| ≤ 2 ^ n`. -/
theorem lemma3a_charged_witness
    {w r t_step m_tor bx bz by_ bp bd' b G L ρ h d u_G u_L U n q_win a_sched : ℕ} {δ : ℝ}
    (B : Lemma3aBudget w r t_step m_tor bx bz by_ bp bd' b G L ρ h d u_G u_L U n q_win a_sched δ) :
    ∃ Z : Finset (Fin (2 ^ n) → Bool),
      2 ^ (h * ρ * (G * L)) ≤ Z.card * 2 ^ (G * L + h * ρ * d) ∧
      (∀ f ∈ Z, Cost (bitBank n) (lemma3aCost w r t_step m_tor bx bz by_ bd' b G L ρ h u_G u_L) {f}) ∧
      (∀ f ∈ Z, ∀ g ∈ Z, f ≠ g → (2 : ℤ) * (U : ℤ) ^ 2 * |dot univ f g| ≤ 2 ^ n) := by
  -- 1. Window with `δ`-bias
  obtain ⟨win, hwin_int⟩ := exists_window_bias B.hq_win B.hwin_X
  have hwin : ∀ v : Fin (G * ρ) → Bool, (∃ i, v i = true) →
      |((2 ^ bx : ℕ) : ℝ)⁻¹ * ∑ x : Fin (2 ^ bx), (sign (windowParity win v x) : ℝ)| ≤ δ :=
    window_bias_of_int (Nat.two_pow_pos bx) B.hq_win B.hq_win_δ win hwin_int
  -- 2. Good group schedule and good slot schedule
  obtain ⟨grp, hgrp_hits, hgrp_rank⟩ :=
    exists_good_group_schedule w (2 ^ bz) b G a_sched δ B.hG B.ha_sched B.hδ0 B.hgrp_union
  obtain ⟨slot, hslot⟩ :=
    exists_good_slot_schedule w (2 ^ bz) (2 ^ by_) b G L h d a_sched δ grp
      B.hL B.ha_sched B.hδ0 B.hd_cell hgrp_hits B.hslot_union
  -- 3. Amplified lazy MGG outer expander conjugated onto `OuterSpace`
  let e_out := outerTorusEquiv bx bz by_ bp m_tor B.hm
  let walkPerm := conjPerm e_out (permPowBits (mggMoves m_tor) t_step)
  have hA : OpNormLe (avgPermOp walkPerm - unifOp) (δ ^ 2) := by
    refine opNormLe_avgPermOp_conj e_out (permPowBits (mggMoves m_tor) t_step) ?_
    rw [avgPermOp_permPowBits]
    exact (opNormLe_avgPermOp_pow (mggMoves m_tor) (opNormLe_mggMoves_rational m_tor) t_step).mono
      B.ht_exp
  -- 4. Auxiliary shift multiset
  obtain ⟨shiftTbl, _, _, hB_emp⟩ :=
    exists_shift_multiset (X := OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
      (r := r) (d := t_step * 4) (D' := 2 ^ bd') (Nat.two_pow_pos bd') B.hδ0 B.hshift_union
  have hshift_eq : shiftDist shiftTbl = empiricalDist shiftTbl := by
    funext s
    unfold shiftDist empiricalDist
    simp only [Fintype.card_fin]
    congr 2
    exact congrArg Finset.card (by ext k; simp)
  have hB : OpNormLe (shiftOp (X := OuterSpace (2 ^ bx) (2 ^ bz) (2 ^ by_) (Fin (2 ^ bp)))
      (shiftDist shiftTbl) - projH) δ := by
    rwa [hshift_eq]
  -- 5. Grouped block code at distance `d`
  obtain ⟨C, hC_sep, hC_card⟩ := existsGroupedBlockCode G L ρ h d
  -- 6. Map each payload `A ∈ C` to its `Fin (2 ^ n)` truth table
  let e_full := fullWalkEquiv bx bz by_ bp m_tor r t_step bd' w n B.hm B.hn
  let eval (A : ColumnPayload G L ρ h) : Fin (2 ^ n) → Bool :=
    fun d_idx => walkTable win grp slot walkPerm B.hr shiftTbl A (e_full.symm d_idx).1
  have hcorr_AB : ∀ A ∈ C, ∀ A' ∈ C, A ≠ A' →
      |corr (eval A) (eval A')| ≤ (2 * (U : ℝ) ^ 2)⁻¹ := by
    intro A hA_mem A' hA'_mem hne
    have hsep : d ≤ (blockDiff A A').card := hC_sep A hA_mem A' hA'_mem hne
    have hcorr_eq : corr (eval A) (eval A') =
        corr (walkTable win grp slot walkPerm B.hr shiftTbl A)
             (walkTable win grp slot walkPerm B.hr shiftTbl A') := by
      have h1 : eval A = (fun x => walkTable win grp slot walkPerm B.hr shiftTbl A x.1) ∘ e_full.symm := rfl
      have h2 : eval A' = (fun x => walkTable win grp slot walkPerm B.hr shiftTbl A' x.1) ∘ e_full.symm := rfl
      rw [h1, h2, corr_comp_equiv e_full.symm, corr_proj_fst]
    rw [hcorr_eq]
    have hle := lemma3a_correlation_bound (P := Fin (2 ^ bp)) (K := Fin (2 ^ bd'))
      B.hr B.hdvd B.ha_sched B.hbG (Nat.two_pow_pos bx) (Nat.two_pow_pos bz) (Nat.two_pow_pos by_)
      B.hδ0 B.hδ1 grp hgrp_rank slot hslot win hwin walkPerm shiftTbl hA hB A A' hsep
    exact hle.trans B.hcorr
  have hinj : Set.InjOn eval (C : Set (ColumnPayload G L ρ h)) := by
    intro A hA_mem A' hA'_mem hEq
    by_contra hne
    have hle := hcorr_AB A hA_mem A' hA'_mem hne
    have hself : corr (eval A) (eval A) = 1 := by
      unfold corr
      have h1 : ∀ ω : Fin (2 ^ n), (sign (eval A ω) : ℝ) * (sign (eval A ω) : ℝ) = 1 := by
        intro ω; cases eval A ω <;> simp [sign]
      simp_rw [h1]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀]
      exact Nat.cast_ne_zero.mpr (by simp)
    rw [← hEq, hself, abs_one] at hle
    have hU2 : (1 : ℝ) ≤ (U : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr B.hU
      nlinarith
    have hlt : (2 * (U : ℝ) ^ 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right; linarith
    linarith
  refine ⟨C.image eval, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact hC_card
  · intro f hf
    obtain ⟨A, _, rfl⟩ := mem_image.mp hf
    exact walkTable_cost B.hr B.hL B.hbG B.hm B.hn B.hGcode B.hLcode win grp slot shiftTbl A
  · intro f hf g hg hne
    obtain ⟨A, hA_mem, rfl⟩ := mem_image.mp hf
    obtain ⟨A', hA'_mem, rfl⟩ := mem_image.mp hg
    have hneA : A ≠ A' := fun h => hne (congrArg eval h)
    have hle := hcorr_AB A hA_mem A' hA'_mem hneA
    have hN_pos : (0 : ℝ) < (2 ^ n : ℕ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
    have hU_ne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := B.hU; omega)
    have hU_pos : (0 : ℝ) < 2 * (U : ℝ) ^ 2 := by positivity
    have hcorr_dot : |corr (eval A) (eval A')| =
        ((2 ^ n : ℕ) : ℝ)⁻¹ * ((|dot univ (eval A) (eval A')| : ℤ) : ℝ) := by
      unfold corr dot
      rw [Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      congr 1
      have hcast : ((∑ x : Fin (2 ^ n), sign (eval A x) * sign (eval A' x) : ℤ) : ℝ) =
          ∑ x : Fin (2 ^ n), (sign (eval A x) : ℝ) * (sign (eval A' x) : ℝ) := by
        simp [Int.cast_sum, Int.cast_mul]
      rw [← hcast, Int.cast_abs]
    rw [hcorr_dot] at hle
    have hreal : (2 * (U : ℝ) ^ 2) * ((|dot univ (eval A) (eval A')| : ℤ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hU_pos.le hN_pos.le)
      have h2 : (2 * (U : ℝ) ^ 2 * ((2 ^ n : ℕ) : ℝ)) *
          (((2 ^ n : ℕ) : ℝ)⁻¹ * ((|dot univ (eval A) (eval A')| : ℤ) : ℝ)) =
          (2 * (U : ℝ) ^ 2) * ((|dot univ (eval A) (eval A')| : ℤ) : ℝ) := by
        field_simp [hN_pos.ne']
      have h3 : (2 * (U : ℝ) ^ 2 * ((2 ^ n : ℕ) : ℝ)) * (2 * (U : ℝ) ^ 2)⁻¹ = ((2 ^ n : ℕ) : ℝ) := by
        field_simp [hU_ne]
      linarith
    have hint_r : (((2 : ℤ) * (U : ℤ) ^ 2 * |dot univ (eval A) (eval A')| : ℤ) : ℝ) ≤
        (((2 : ℤ) ^ n : ℤ) : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        Nat.cast_pow, Nat.cast_ofNat] using hreal
    exact Int.cast_le.mp hint_r

/-! ## Section 4: Separator-Based `ReadOnceNBP` Lower Bound (`nbp_lower_bound_sep`) -/

private def splicedStatesSep {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) : Fin (m + 2) → S :=
  fun k =>
    if hk : k.val < m + 1 then
      (cut (w ⟨k.val, hk⟩)).states k
    else
      P.sink

private theorem splicedStatesSep_zero {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) :
    splicedStatesSep P cut w 0 = P.src := by
  simp [splicedStatesSep, (cut (w 0)).src_eq]

private theorem splicedStatesSep_last {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) :
    splicedStatesSep P cut w (Fin.last (m + 1)) = P.sink := by
  simp [splicedStatesSep]

private theorem splicedStatesSep_castSucc {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A) (i : Fin (m + 1)) :
    splicedStatesSep P cut w i.castSucc = (cut (w i)).states i.castSucc := by
  simp [splicedStatesSep, i.isLt]

private theorem splicedStatesSep_succ {S X A : Type} {m : ℕ} (P : ReadOnceNBP S X)
    (cut : A → P.PathCut m) (w : Fin (m + 1) → A)
    (hcompat : Compatible (pathTree m) (fun e a => (cut a).states e.castSucc.succ) w)
    (i : Fin (m + 1)) :
    splicedStatesSep P cut w i.succ = (cut (w i)).states i.succ := by
  unfold splicedStatesSep
  split_ifs with hlt
  · have hi : i.val < m := by simp at hlt; omega
    let e : Fin m := ⟨i.val, hi⟩
    have he_cast : e.castSucc = i := by ext; rfl
    have he_succ : (⟨i.succ.val, hlt⟩ : Fin (m + 1)) = e.succ := by ext; simp [e]
    have hidx : i.succ = e.castSucc.succ := by rw [he_cast]
    rw [he_succ, hidx]
    have hc := hcompat e
    simp only [pathTree] at hc
    rw [hc, he_cast]
  · have hi_last : i.succ = Fin.last (m + 1) := by
      ext
      simp only [Fin.val_succ, Fin.val_last] at hlt ⊢
      have := i.isLt
      omega
    rw [hi_last, (cut (w i)).sink_eq]

private theorem pathFragMask_splicedStatesSep {S X A : Type} [Fintype X] {m : ℕ}
    (P : ReadOnceNBP S X) (cut : A → P.PathCut m) (w : Fin (m + 1) → A)
    (hcompat : Compatible (pathTree m) (fun e a => (cut a).states e.castSucc.succ) w)
    (i : Fin (m + 1)) :
    P.pathFragMask (splicedStatesSep P cut w) i = P.pathFragMask (cut (w i)).states i := by
  unfold ReadOnceNBP.pathFragMask ReadOnceNBP.cutVars
  rw [splicedStatesSep_castSucc P cut w i, splicedStatesSep_succ P cut w hcompat i]

/-- Separator-based finite lower bound for any syntactic `ReadOnceNBP S X` accepting a
coherent family `Z` inside `allowed`, requiring only `2 * H * |X| < q * B` (linear in `|X| / B`). -/
theorem nbp_lower_bound_sep {S X : Type} [Fintype X] [Fintype S] [Nonempty X]
    {U B O q H : ℕ} (P : ReadOnceNBP S X)
    (Z allowed : Finset (X → Bool))
    (hZ : Z.Nonempty)
    (hU : 1 ≤ U) (hB : 0 < B) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hBO : 2 * B + O ≤ Fintype.card X)
    (hsmall : q ^ 2 * (3 * B + O) ≤ U ^ 2 * Fintype.card X)
    (hlarge : 2 * H * Fintype.card X < q * B)
    (hallow : allowed.card < 2 ^ (O + 1))
    (coh : ∀ f ∈ Z, ∀ g ∈ Z, f ≠ g →
      (2 : ℤ) * (U : ℤ) ^ 2 * |dot univ f g| ≤ Fintype.card X)
    (sound : ∀ f, P.Accepts f → f ∈ allowed)
    (accepts : ∀ f ∈ Z, P.Accepts f) :
    ∃ m : ℕ, (Fintype.card X - O) / B ≤ m + 1 ∧
      m + 1 ≤ Fintype.card X / B ∧
      1 ≤ m ∧
      Z.card ^ (m + 1 - (m + 1) / H) ≤
        ((Fintype.card X / B) * (2 * ((m + 1) * (2 * U ^ 2)) + 1)) ^ (m + 1 - (m + 1) / H) *
        (4 * (m * Fintype.card S)) ^ m *
        (2 * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
  -- Step 1: Pigeonhole over fragment count `m`
  let lsOf : (X → Bool) → List (EdgeLabel X) := fun f =>
    if hf : P.Accepts f then hf.choose else []
  have hlsOf : ∀ f ∈ Z, P.Path P.src P.sink (lsOf f) ∧ SatisfiesPath f (lsOf f) := by
    intro f hf
    have hacc := accepts f hf
    simpa only [lsOf, dite_eq_left hacc] using hacc.choose_spec
  let mOf : (X → Bool) → ℕ := fun f => (testedVars (lsOf f)).card / B - 1
  let M : Finset ℕ := Icc ((Fintype.card X - O) / B - 1) (Fintype.card X / B - 1)
  have hmOf_mem : ∀ f ∈ Z, mOf f ∈ M := by
    intro f hf
    obtain ⟨hpath, hsat⟩ := hlsOf f hf
    have homit := P.omitted_le_of_card_lt sound hallow hpath hsat
    have hlo : Fintype.card X - O ≤ (testedVars (lsOf f)).card := by omega
    have hhi : (testedVars (lsOf f)).card ≤ Fintype.card X := card_le_univ _
    exact mem_Icc.mpr ⟨Nat.sub_le_sub_right (Nat.div_le_div_right hlo) 1,
      Nat.sub_le_sub_right (Nat.div_le_div_right hhi) 1⟩
  have hM_nonempty : M.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hZ
    exact ⟨mOf f₀, hmOf_mem f₀ hf₀⟩
  obtain ⟨m, hmM, hmax⟩ := exists_max_image M (fun k => (Z.filter (fun f => mOf f = k)).card)
    hM_nonempty
  let Z' := Z.filter (fun f => mOf f = m)
  have hZ_le : Z.card ≤ M.card * Z'.card := by
    calc
      Z.card = ∑ k ∈ M, (Z.filter (fun f => mOf f = k)).card :=
        card_eq_sum_card_fiberwise hmOf_mem
      _ ≤ ∑ _k ∈ M, Z'.card := sum_le_sum fun k hk => hmax k hk
      _ = M.card * Z'.card := by simp
  have hlo_div : 2 ≤ (Fintype.card X - O) / B := by
    have : 2 * B ≤ Fintype.card X - O := by omega
    exact (Nat.le_div_iff_mul_le hB).mpr this
  have hM_card : M.card ≤ Fintype.card X / B := by
    simp only [M, Nat.card_Icc]
    have h1 : (Fintype.card X - O) / B ≤ Fintype.card X / B :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    omega
  have hm_lo : (Fintype.card X - O) / B ≤ m + 1 := by
    have := (mem_Icc.mp hmM).1; omega
  have hm_hi : m + 1 ≤ Fintype.card X / B := by
    have := (mem_Icc.mp hmM).2
    have h1 : (Fintype.card X - O) / B ≤ Fintype.card X / B :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    omega
  have hm_pos : 1 ≤ m := by omega
  have hZ'_le : Z.card ≤ (Fintype.card X / B) * Z'.card :=
    hZ_le.trans (Nat.mul_le_mul_right _ hM_card)
  -- Step 2: Extract `PathCut m` for each `f ∈ Z'`
  have hcut_ex : ∀ f ∈ Z', ∃ cut : P.PathCut m,
      (∀ i, SatisfiesPath f (cut.segs i)) ∧
      (∀ i, B ≤ (P.pathFragMask cut.states i).card ∧
        (P.pathFragMask cut.states i).card ≤ 3 * B + O) := by
    intro f hf
    have hfZ : f ∈ Z := (mem_filter.mp hf).1
    have hmf : mOf f = m := (mem_filter.mp hf).2
    obtain ⟨hpath, hsat⟩ := hlsOf f hfZ
    have homit := P.omitted_le_of_card_lt sound hallow hpath hsat
    have hL : B ≤ (testedVars (lsOf f)).card := by omega
    obtain ⟨cut, _, _, _, hsat', _, hmask⟩ := P.cut_accepting_path hB hpath hsat hL
    have hmeq : (testedVars (lsOf f)).card / B - 1 = m := hmf
    refine ⟨hmeq ▸ cut, ?_, ?_⟩
    · subst hmeq; exact hsat'
    · subst hmeq
      intro i
      exact ⟨(hmask i).1, (hmask i).2.trans (Nat.add_le_add_left homit _)⟩
  have hZ'_pos : 0 < Z'.card := by
    by_contra h0
    have hz : Z'.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hZ'_le
    exact absurd hZ'_le (not_le_of_gt hZ.card_pos)
  obtain ⟨f₀, hf₀⟩ := card_pos.mp hZ'_pos
  obtain ⟨cut₀, _, _⟩ := hcut_ex f₀ hf₀
  let cut : (X → Bool) → P.PathCut m := fun f =>
    if hf : f ∈ Z' then (hcut_ex f hf).choose else cut₀
  have hcut_spec : ∀ f ∈ Z',
      (∀ i, SatisfiesPath f ((cut f).segs i)) ∧
      (∀ i, B ≤ (P.pathFragMask (cut f).states i).card ∧
        (P.pathFragMask (cut f).states i).card ≤ 3 * B + O) := by
    intro f hf
    simpa only [cut, dite_eq_left hf] using (hcut_ex f hf).choose_spec
  -- Step 3: Clean subset `u ⊆ Z'`
  let mask : Fin (m + 1) → (X → Bool) → Finset X := fun i f => P.pathFragMask (cut f).states i
  let lab : Fin m → (X → Bool) → S := fun e f => (cut f).states e.castSucc.succ
  obtain ⟨u, huZ', hclean_price, hclean⟩ :=
    clean_subset id mask Z' hq hU
      (fun a ha b hb hne => coh a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      (fun f hf i => (Nat.mul_le_mul_left _ ((hcut_spec f hf).2 i).2).trans hsmall)
  simp only [Fintype.card_fin] at hclean_price
  have hZ_u : Z.card ≤ ((Fintype.card X / B) * (2 * ((m + 1) * (2 * U ^ 2)) + 1)) * u.card := by
    calc
      Z.card ≤ (Fintype.card X / B) * Z'.card := hZ'_le
      _ ≤ (Fintype.card X / B) * ((2 * ((m + 1) * (2 * U ^ 2)) + 1) * u.card) :=
        Nat.mul_le_mul_left _ hclean_price
      _ = _ := by ring
  have hu_pos : 0 < u.card := by
    by_contra h0
    have hu0 : u.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hu0, mul_zero] at hZ_u
    exact absurd hZ_u (not_le_of_gt hZ.card_pos)
  -- Helper: any compatible tuple `w : Fin (m + 1) → (X → Bool)` in `u` produces an `Assembly` in `allowed`.
  have hglue_asm : ∀ w : Fin (m + 1) → (X → Bool),
      (∀ v, w v ∈ u) → Compatible (pathTree m) lab w →
      ∃ h ∈ allowed, Assembly id mask u q H w id h := by
    intro w hw hcompat
    let ws := splicedStatesSep P cut w
    let wsegs : Fin (m + 1) → List (EdgeLabel X) := fun i => (cut (w i)).segs i
    have hsrc : ws 0 = P.src := splicedStatesSep_zero P cut w
    have hsink : ws (Fin.last (m + 1)) = P.sink := splicedStatesSep_last P cut w
    have hseg : ∀ i, P.Path (ws i.castSucc) (ws i.succ) (wsegs i) := fun i => by
      change P.Path (splicedStatesSep P cut w i.castSucc) (splicedStatesSep P cut w i.succ) _
      rw [splicedStatesSep_castSucc P cut w i, splicedStatesSep_succ P cut w hcompat i]
      exact (cut (w i)).seg_path i
    have hmask_eq : ∀ i, mask i (w i) = P.pathFragMask ws i := fun i =>
      (pathFragMask_splicedStatesSep P cut w hcompat i).symm
    have hdisj := P.pathFragMask_disjoint ws wsegs hseg
    have hcover := P.pathFragMask_cover ws hsrc
    let partOf : X → Fin (m + 1) := fun x =>
      (mem_biUnion.mp (hcover ▸ mem_univ x)).choose
    have hmem_partOf : ∀ x, x ∈ P.pathFragMask ws (partOf x) := fun x =>
      (mem_biUnion.mp (hcover ▸ mem_univ x)).choose_spec.2
    have hpartOf_eq : ∀ i x, x ∈ P.pathFragMask ws i → partOf x = i := by
      intro i x hx
      by_contra hne
      exact disjoint_left.mp (hdisj hne) (hmem_partOf x) hx
    let h : X → Bool := fun x => w (partOf x) x
    have hagrees : ∀ i, ∀ x ∈ P.pathFragMask ws i, h x = w i x := by
      intro i x hx
      simp only [h, hpartOf_eq i x hx]
    have hacc : P.Accepts h :=
      P.path_splice_accepts ws wsegs hsrc hsink hseg w
        (fun i => (hcut_spec (w i) (huZ' (hw i))).1 i) h hagrees
    refine ⟨h, sound h hacc, hw, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only [id]
      rw [hmask_eq i, hmask_eq j]
      exact hdisj hij
    · intro x
      exact ⟨partOf x, by dsimp only [id]; rw [hmask_eq]; exact hmem_partOf x⟩
    · intro i x hx
      dsimp only [id] at hx ⊢
      rw [hmask_eq i] at hx
      exact hagrees i x hx
    · intro i
      exact hlarge.trans_le (Nat.mul_le_mul_left q ((hcut_spec (w i) (huZ' (hw i))).2 i).1)
  -- Step 4: For every `l`, prune labels and apply `component_count` on `pathTree m`.
  have hhist : ∀ l : ℕ,
      (u.card - (m * Fintype.card S) * l) * l ^ m ≤
        allowed.card * (u.card * (m + 1)) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1) := by
    intro l
    obtain ⟨t, htu, hprune_cost, hlarge_t⟩ := prune lab l u
    simp only [Fintype.card_fin] at hprune_cost
    obtain ⟨runs, hruns_card, hruns_ok⟩ := tree_count (pathTree m) lab t hlarge_t
    let lift : (Fin (m + 1) → (X → Bool)) → (Fin (m + 1) → (X → Bool) × Fin (m + 1)) :=
      fun w v => (w v, v)
    have hlift_inj : Function.Injective lift := by
      intro w₁ w₂ hEq
      funext v
      exact congrArg Prod.fst (congrFun hEq v)
    let runs' := runs.image lift
    have hruns'_card : runs'.card = t.card * l ^ m := by
      rw [card_image_of_injective _ hlift_inj, hruns_card]
    have hruns'_mem : ∀ w' ∈ runs',
        (∀ v, (w' v).1 ∈ u ∧ (w' v).2 = v) ∧ Compatible (pathTree m) lab (Prod.fst ∘ w') := by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hw'
      obtain ⟨hvals, hcompat⟩ := hruns_ok w hw
      exact ⟨fun v => ⟨htu (hvals v), rfl⟩, hcompat⟩
    have hcomp := component_count (pathTree m) u runs' allowed hH hclean
      (fun w' hw' => by
        obtain ⟨hvals, hcompat⟩ := hruns'_mem w' hw'
        have hsnd : Prod.snd ∘ w' = id := funext fun v => (hvals v).2
        rw [hsnd]
        exact hglue_asm (Prod.fst ∘ w') (fun v => (hvals v).1) hcompat)
      (fun w' hw' z' hz' C hbd => by
        obtain ⟨hw_vals, hw_compat⟩ := hruns'_mem w' hw'
        obtain ⟨hz_vals, hz_compat⟩ := hruns'_mem z' hz'
        have hsnd : Prod.snd ∘ C.piecewise w' z' = id := by
          funext v
          by_cases hv : v ∈ C
          · simp [piecewise_eq_of_mem _ _ _ hv, (hw_vals v).2]
          · simp [piecewise_eq_of_notMem _ _ _ hv, (hz_vals v).2]
        have hvals_mix : ∀ v, (Prod.fst ∘ C.piecewise w' z') v ∈ u := by
          intro v
          by_cases hv : v ∈ C
          · simp [piecewise_eq_of_mem _ _ _ hv, (hw_vals v).1]
          · simp [piecewise_eq_of_notMem _ _ _ hv, (hz_vals v).1]
        have hcompat_mix : Compatible (pathTree m) lab (Prod.fst ∘ C.piecewise w' z') := by
          intro e
          by_cases hp : (pathTree m).parent e ∈ C <;> by_cases hc : e.succ ∈ C
          · simp only [Function.comp_apply, piecewise_eq_of_mem _ _ _ hp,
              piecewise_eq_of_mem _ _ _ hc]
            exact hw_compat e
          · simp only [Function.comp_apply, piecewise_eq_of_mem _ _ _ hp,
              piecewise_eq_of_notMem _ _ _ hc]
            rw [← (hbd e).2 hp hc]
            exact hw_compat e
          · simp only [Function.comp_apply, piecewise_eq_of_notMem _ _ _ hp,
              piecewise_eq_of_mem _ _ _ hc]
            rw [← (hbd e).1 hc hp]
            exact hw_compat e
          · simp only [Function.comp_apply, piecewise_eq_of_notMem _ _ _ hp,
              piecewise_eq_of_notMem _ _ _ hc]
            exact hz_compat e
        rw [hsnd]
        obtain ⟨h, _, hasm⟩ := hglue_asm (Prod.fst ∘ C.piecewise w' z') hvals_mix hcompat_mix
        exact ⟨h, hasm⟩)
    simp only [Fintype.card_fin] at hcomp
    rw [hruns'_card] at hcomp
    have hret : u.card - m * Fintype.card S * l ≤ t.card := by omega
    exact (Nat.mul_le_mul_right _ hret).trans hcomp
  -- Step 5: Eliminate `l` via `history_power_bound` and cancel `u.card ^ ((m + 1) / H)`
  have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨P.src⟩
  have hG_pos : 1 ≤ m * Fintype.card S := Nat.mul_pos hm_pos hS_pos
  have hu_le_allow : u.card ≤ allowed.card := by
    apply card_le_card
    intro f hf
    exact sound f (accepts f (mem_filter.mp (huZ' hf)).1)
  have hR_ge : u.card ≤ allowed.card * (u.card * (m + 1)) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1) := by
    have h1 : 1 ≤ (u.card * (m + 1)) ^ ((m + 1) / H) :=
      Nat.one_le_pow _ _ (Nat.mul_pos hu_pos (Nat.succ_pos m))
    have h2 : 1 ≤ (H * (m + 1)) ^ (m + 1) :=
      Nat.one_le_pow _ _ (Nat.mul_pos hH (Nat.succ_pos m))
    calc
      u.card ≤ allowed.card := hu_le_allow
      _ = allowed.card * 1 * 1 := by ring
      _ ≤ allowed.card * (u.card * (m + 1)) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have hpow := history_power_bound hG_pos hR_ge hhist
  have hsplit : u.card ^ (m + 1) = u.card ^ (m + 1 - (m + 1) / H) * u.card ^ ((m + 1) / H) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self _ _)]
  have hcancel : u.card ^ (m + 1 - (m + 1) / H) ≤
      (4 * (m * Fintype.card S)) ^ m *
      (2 * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
    have hpos_div : 0 < u.card ^ ((m + 1) / H) := Nat.pow_pos hu_pos
    apply Nat.le_of_mul_le_mul_right _ hpos_div
    rw [← hsplit]
    calc
      u.card ^ (m + 1)
        ≤ (4 * (m * Fintype.card S)) ^ m *
          (2 * (allowed.card * (u.card * (m + 1)) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1))) := hpow
      _ = (4 * (m * Fintype.card S)) ^ m *
          (2 * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) *
          u.card ^ ((m + 1) / H) := by rw [mul_pow u.card (m + 1)]; ring
  refine ⟨m, hm_lo, hm_hi, hm_pos, ?_⟩
  calc
    Z.card ^ (m + 1 - (m + 1) / H)
      ≤ (((Fintype.card X / B) * (2 * ((m + 1) * (2 * U ^ 2)) + 1)) * u.card) ^
          (m + 1 - (m + 1) / H) := Nat.pow_le_pow_left hZ_u _
    _ = ((Fintype.card X / B) * (2 * ((m + 1) * (2 * U ^ 2)) + 1)) ^ (m + 1 - (m + 1) / H) *
          u.card ^ (m + 1 - (m + 1) / H) := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hcancel

/-! ## Section 5: Asymptotic Lemma 3a Parameter Instantiation (`exists_lemma3a_witness`) -/

private lemma choose_le_exp_pow (N m : ℕ) (hm : 0 < m) :
    (N.choose m : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdesc : (N.choose m : ℝ) * (m.factorial : ℝ) ≤ (N : ℝ) ^ m := by
    have h1 : N.choose m * m.factorial = N.descFactorial m := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : N.descFactorial m ≤ N ^ m := Nat.descFactorial_le_pow N m
    have h3 : N.choose m * m.factorial ≤ N ^ m := h1.le.trans h2
    exact_mod_cast h3
  have hchoose_le : (N.choose m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdesc
  have hexp : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp
  have hfac_inv : ((m.factorial : ℝ))⁻¹ ≤ (Real.exp 1) ^ m / (m : ℝ) ^ m := by
    rw [le_div_iff₀ (pow_pos hm_pos m)]
    have := (div_le_iff₀ hfac_pos).mp hexp
    rw [inv_mul_le_iff₀ hfac_pos]
    linarith
  calc
    (N.choose m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := hchoose_le
    _ = (N : ℝ) ^ m * ((m.factorial : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ (N : ℝ) ^ m * ((Real.exp 1) ^ m / (m : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hfac_inv (by positivity)
    _ = (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
        rw [div_pow, mul_pow]
        ring

private lemma two_pow_le_exp_nat (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp (m : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc
    (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2e m
    _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma mgg_pow_75_le_quarter : (49 / 50 : ℝ) ^ 75 ≤ 1 / 4 := by
  norm_num

private lemma nat_log_sq_le (a : ℕ) (ha : 1 ≤ a) :
    Nat.log 2 (600 * a ^ 2) + 2 ≤ 2 * (Nat.log 2 a + 1) + 12 := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have h2 : 600 * a ^ 2 < 2 ^ (2 * (Nat.log 2 a + 1) + 10) := by
    have h600 : 600 < 2 ^ 10 := by decide
    have hsq : a ^ 2 < 2 ^ (2 * (Nat.log 2 a + 1)) := by
      rw [mul_comm 2, pow_mul]
      exact Nat.pow_lt_pow_left h1 (by decide)
    rw [pow_add]
    calc
      600 * a ^ 2 = a ^ 2 * 600 := mul_comm _ _
      _ < 2 ^ (2 * (Nat.log 2 a + 1)) * 2 ^ 10 := Nat.mul_lt_mul_of_lt_of_lt hsq h600
  have hlog : Nat.log 2 (600 * a ^ 2) < 2 * (Nat.log 2 a + 1) + 10 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mpr h2
  omega

/-- Modular helper: group-schedule union bound for Lemma 3a. -/
private lemma lemma3a_group_union_ok {a w : ℕ} (ha_4096 : 4096 ≤ a)
    (hw_pos : 0 < w) (hw_le_3a2 : w ≤ 3 * a ^ 2)
    (hlog_a : 256 * (Nat.log 2 a + 1) ≤ a) :
    let δ_w : ℝ := ((2 ^ a : ℕ) : ℝ)⁻¹
    let b : ℕ := 1024 * a ^ 3
    let G : ℕ := 2 ^ (16 * a)
    let bz : ℕ := 24 * a
    let m₀ : ℕ := ⌊δ_w * (2 ^ bz : ℕ) / 2⌋₊ + 1
    (w : ℝ) * 2 ^ G * ((2 ^ bz).choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a)) +
      ((2 ^ bz : ℕ) : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) < 1 := by
  intro δ_w b G bz m₀
  have ha_pos : 0 < a := by omega
  have hb_le_G : b ≤ G := by
    have h1 : a ≤ 2 ^ a := (Nat.lt_two_pow_self).le
    have h2 : a ^ 3 ≤ 2 ^ (3 * a) := by
      rw [mul_comm 3, pow_mul]; exact Nat.pow_le_pow_left h1 3
    have h3 : 1024 = 2 ^ 10 := by decide
    calc
      b = 2 ^ 10 * a ^ 3 := by dsimp only [b]; rw [h3]
      _ ≤ 2 ^ 10 * 2 ^ (3 * a) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (10 + 3 * a) := (pow_add 2 10 (3 * a)).symm
      _ ≤ 2 ^ (16 * a) := Nat.pow_le_pow_right (by decide) (by omega)
  have hδM0 : δ_w * (2 ^ bz : ℕ) / 2 = (2 : ℝ) ^ (23 * a - 1) := by
    dsimp only [δ_w, bz]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have h23 : 24 * a = a + 1 + (23 * a - 1) := by omega
    rw [h23, pow_add, pow_add, pow_one]
    have hne : (2 : ℝ) ^ a ≠ 0 := by positivity
    field_simp [hne]
  have hm₀_ge : ((2 ^ (23 * a - 1) : ℕ) : ℝ) ≤ (m₀ : ℝ) := by
    have h1 : 2 ^ (23 * a - 1) ≤ ⌊δ_w * (2 ^ bz : ℕ) / 2⌋₊ := by
      rw [Nat.le_floor_iff (by positivity), hδM0]; simp
    exact_mod_cast (by omega : 2 ^ (23 * a - 1) ≤ m₀)
  have hterm1 : (w : ℝ) * 2 ^ G * ((2 ^ bz).choose m₀ : ℝ) *
      Real.exp (-(m₀ : ℝ) * b / (16 * a)) < 1 / 2 := by
    have hch : ((2 ^ bz).choose m₀ : ℝ) ≤ Real.exp ((24 * a * m₀ : ℕ) : ℝ) := by
      have h1 : ((2 ^ bz).choose m₀ : ℝ) ≤ ((2 ^ bz : ℕ) : ℝ) ^ m₀ := by
        exact_mod_cast Nat.choose_le_pow (2 ^ bz) m₀
      have h2 : ((2 ^ bz : ℕ) : ℝ) ^ m₀ = (2 : ℝ) ^ (24 * a * m₀) := by
        dsimp only [bz]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      rw [h2] at h1
      exact h1.trans (two_pow_le_exp_nat _)
    have hwG : (w : ℝ) * 2 ^ G ≤ Real.exp (((w + G : ℕ) : ℝ)) := by
      have h1 : (w : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast (Nat.lt_two_pow_self (n := w)).le
      calc
        (w : ℝ) * 2 ^ G ≤ (2 : ℝ) ^ w * (2 : ℝ) ^ G :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (w + G) := (pow_add 2 w G).symm
        _ ≤ Real.exp (((w + G : ℕ) : ℝ)) := two_pow_le_exp_nat _
    have hexp_neg : -(m₀ : ℝ) * (b : ℝ) / (16 * (a : ℝ)) = -64 * (a : ℝ) ^ 2 * (m₀ : ℝ) := by
      dsimp only [b]
      have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
      push_cast; field_simp [ha_ne]; ring
    have hexp_sum : ((w + G : ℕ) : ℝ) + ((24 * a * m₀ : ℕ) : ℝ) +
        (-(m₀ : ℝ) * b / (16 * a)) ≤ -1 := by
      rw [hexp_neg]
      have h1 : (24 * (a : ℝ) * (m₀ : ℝ)) ≤ 24 * (a : ℝ) ^ 2 * (m₀ : ℝ) := by
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
        have ha2 : (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith only [ha1]
        have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
        nlinarith only [ha2, hm0]
      have h2 : ((w + G : ℕ) : ℝ) + 1 ≤ 40 * (a : ℝ) ^ 2 * (m₀ : ℝ) := by
        have hw_le_G : w ≤ G := hw_le_3a2.trans (by
          have : 3 * a ^ 2 ≤ b := by dsimp only [b]; nlinarith only [ha_4096]
          exact this.trans hb_le_G)
        have hG_le_m0 : 2 * G + 1 ≤ 2 ^ (23 * a - 1) := by
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 16 * a + 2 ≤ 23 * a - 1)
          have : 2 * G + 1 ≤ 2 ^ (16 * a + 2) := by
            dsimp only [G]; rw [pow_add]; omega
          exact this.trans hpow
        have h3 : ((w + G : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by
          have hwg : ((w + G + 1 : ℕ) : ℝ) ≤ ((2 ^ (23 * a - 1) : ℕ) : ℝ) := by
            exact_mod_cast (show w + G + 1 ≤ 2 ^ (23 * a - 1) by omega)
          have hwg' : ((w + G : ℕ) : ℝ) + 1 ≤ ((2 ^ (23 * a - 1) : ℕ) : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using hwg
          linarith only [hwg', hm₀_ge]
        have ha1 : (1 : ℝ) ≤ 40 * (a : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
          nlinarith only [this]
        have hm0 : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
        nlinarith only [h3, ha1, hm0]
      push_cast at h2 ⊢; linarith only [h1, h2]
    calc
      (w : ℝ) * 2 ^ G * ((2 ^ bz).choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a))
        ≤ Real.exp (((w + G : ℕ) : ℝ)) * Real.exp ((24 * a * m₀ : ℕ) : ℝ) *
            Real.exp (-(m₀ : ℝ) * b / (16 * a)) := by gcongr
      _ = Real.exp (((w + G : ℕ) : ℝ) + ((24 * a * m₀ : ℕ) : ℝ) +
            (-(m₀ : ℝ) * b / (16 * a))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr hexp_sum
      _ < 1 / 2 := by
          have h2e : (2 : ℝ) < Real.exp 1 := by
            have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
            simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hterm2 : ((2 ^ bz : ℕ) : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) < 1 / 2 := by
    have hwb : w * b ≤ a ^ 6 := by
      calc w * b ≤ (3 * a ^ 2) * (1024 * a ^ 3) := Nat.mul_le_mul_right _ hw_le_3a2
        _ = 3072 * a ^ 5 := by ring
        _ ≤ a * a ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = a ^ 6 := by ring
    have hbase : ((2 ^ bz : ℕ) : ℝ) * ((((w * b : ℕ) : ℝ) ^ 2 / G) ^ 2) < 1 / 2 := by
      have h1 : (((w * b : ℕ) : ℝ) ^ 2) ^ 2 ≤ (a : ℝ) ^ 24 := by
        have : ((w * b : ℕ) : ℝ) ≤ (a : ℝ) ^ 6 := by exact_mod_cast hwb
        calc (((w * b : ℕ) : ℝ) ^ 2) ^ 2 = ((w * b : ℕ) : ℝ) ^ 4 := by ring
          _ ≤ ((a : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) this 4
          _ = (a : ℝ) ^ 24 := by ring
      have h2 : (a : ℝ) ^ 24 < (2 : ℝ) ^ (8 * a - 1) := by
        have h2a : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
        have hnat : a ^ 24 < 2 ^ (8 * a - 1) := by
          calc a ^ 24 < (2 ^ (Nat.log 2 a + 1)) ^ 24 := Nat.pow_lt_pow_left h2a (by decide)
            _ = 2 ^ (24 * (Nat.log 2 a + 1)) := by rw [← pow_mul, mul_comm]
            _ ≤ 2 ^ (8 * a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast hnat
      have hG_eq : (G : ℝ) ^ 2 = (2 : ℝ) ^ (32 * a) := by
        dsimp only [G]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]; congr 1; ring
      have hbz_eq : ((2 ^ bz : ℕ) : ℝ) = (2 : ℝ) ^ (24 * a) := by
        dsimp only [bz]; rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [div_pow, hG_eq, hbz_eq]
      have hdiv : (2 : ℝ) ^ (24 * a) * ((2 : ℝ) ^ (8 * a - 1) / (2 : ℝ) ^ (32 * a)) = 1 / 2 := by
        have h32 : 32 * a = 24 * a + (8 * a - 1) + 1 := by omega
        rw [h32, pow_add, pow_add, pow_one]
        have hne1 : (2 : ℝ) ^ (24 * a) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (8 * a - 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      have hlt : (2 : ℝ) ^ (24 * a) * ((((w * b : ℕ) : ℝ) ^ 2) ^ 2 / (2 : ℝ) ^ (32 * a)) <
          (2 : ℝ) ^ (24 * a) * ((2 : ℝ) ^ (8 * a - 1) / (2 : ℝ) ^ (32 * a)) := by
        gcongr; exact h1.trans_lt h2
      linarith only [hlt, hdiv]
    have heq : ((2 ^ bz : ℕ) : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) =
        (((2 ^ bz : ℕ) : ℝ) * ((((w * b : ℕ) : ℝ) ^ 2 / G) ^ 2)) ^ w := by
      rw [mul_pow, ← pow_mul, mul_comm 2 w]
    rw [heq]
    have h1 : (((2 ^ bz : ℕ) : ℝ) * ((((w * b : ℕ) : ℝ) ^ 2 / G) ^ 2)) ^ w < (1 / 2 : ℝ) ^ w :=
      pow_lt_pow_left₀ hbase (by positivity) hw_pos.ne'
    have h2 : (1 / 2 : ℝ) ^ w ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ w)
    linarith only [h1, h2]
  linarith only [hterm1, hterm2]

/-- Modular helper: slot-schedule union bound for Lemma 3a. -/
private lemma lemma3a_slot_union_ok {a w k h d : ℕ}
    (ha_4096 : 4096 ≤ a) (hk_512 : 512 ≤ k) (hw_le_3a2 : w ≤ 3 * a ^ 2)
    (hh_le_k : h ≤ k) (hd_ub : d ≤ 2 ^ (16 * a) * 2 ^ (4 * a + 4 * (Nat.log 2 k + 1)) / a + 1) :
    let δ_w : ℝ := ((2 ^ a : ℕ) : ℝ)⁻¹
    let b : ℕ := 1024 * a ^ 3
    let G : ℕ := 2 ^ (16 * a)
    let L : ℕ := 2 ^ (4 * a + 4 * (Nat.log 2 k + 1))
    let bz : ℕ := 24 * a
    let by_ : ℕ := 5 * (Nat.log 2 k + 1)
    let m₁ : ℕ := ⌊δ_w * (2 ^ bz : ℕ) * (2 ^ by_ : ℕ) / 2⌋₊ + 1
    (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d) *
      (((2 ^ bz * 2 ^ by_).choose m₁ : ℕ) : ℝ) *
      Real.exp ((m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2))) < 1 := by
  intro δ_w b G L bz by_ m₁
  have ha_pos : 0 < a := by omega
  have hm₁_pos : 0 < m₁ := Nat.succ_pos _
  have hm₁_ge : δ_w * (2 ^ bz : ℕ) * (2 ^ by_ : ℕ) / 2 ≤ (m₁ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (δ_w * (2 ^ bz : ℕ) * (2 ^ by_ : ℕ) / 2)
    exact_mod_cast h1.le
  have hm₁_lb : (2 : ℝ) ^ (23 * a - 1) * (k : ℝ) ^ 5 ≤ (m₁ : ℝ) := by
    have hδM0 : δ_w * (2 ^ bz : ℕ) / 2 = (2 : ℝ) ^ (23 * a - 1) := by
      dsimp only [δ_w, bz]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have h23 : 24 * a = a + 1 + (23 * a - 1) := by omega
      rw [h23, pow_add, pow_add, pow_one]
      have hne : (2 : ℝ) ^ a ≠ 0 := by positivity
      field_simp [hne]
    have hM1_ge : (k : ℝ) ^ 5 ≤ ((2 ^ by_ : ℕ) : ℝ) := by
      have h1 : k ≤ 2 ^ (Nat.log 2 k + 1) := (Nat.lt_pow_succ_log_self (by decide) k).le
      have h2 : k ^ 5 ≤ 2 ^ by_ := by
        dsimp only [by_]; rw [mul_comm 5, pow_mul]; exact Nat.pow_le_pow_left h1 5
      exact_mod_cast h2
    have hre : δ_w * (2 ^ bz : ℕ) * (2 ^ by_ : ℕ) / 2 =
        (δ_w * (2 ^ bz : ℕ) / 2) * ((2 ^ by_ : ℕ) : ℝ) := by ring
    rw [hre, hδM0] at hm₁_ge
    exact (mul_le_mul_of_nonneg_left hM1_ge (by positivity)).trans hm₁_ge
  have hch_m1 : (((2 ^ bz * 2 ^ by_).choose m₁ : ℕ) : ℝ) ≤ Real.exp ((m₁ : ℝ) * ((a : ℝ) + 4)) := by
    have h1 := choose_le_exp_pow (2 ^ bz * 2 ^ by_) m₁ hm₁_pos
    have hbase_le : Real.exp 1 * ((2 ^ bz * 2 ^ by_ : ℕ) : ℝ) / (m₁ : ℝ) ≤ Real.exp ((a : ℝ) + 4) := by
      have h2 : ((2 ^ bz * 2 ^ by_ : ℕ) : ℝ) / (m₁ : ℝ) ≤ 2 * (2 : ℝ) ^ a := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm₁_pos)]
        have h3 : ((2 ^ bz * 2 ^ by_ : ℕ) : ℝ) =
            2 * (2 : ℝ) ^ a * (δ_w * (2 ^ bz : ℕ) * (2 ^ by_ : ℕ) / 2) := by
          dsimp only [δ_w]
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hne : (2 : ℝ) ^ a ≠ 0 := by positivity
          field_simp [hne]
        rw [h3]
        exact mul_le_mul_of_nonneg_left hm₁_ge (by positivity)
      have h3 : Real.exp 1 * ((2 ^ bz * 2 ^ by_ : ℕ) : ℝ) / (m₁ : ℝ) ≤
          Real.exp 1 * (2 * (2 : ℝ) ^ a) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
      have h4 : Real.exp 1 * (2 * (2 : ℝ) ^ a) ≤ Real.exp ((a : ℝ) + 4) := by
        have h2a : (2 : ℝ) ^ a ≤ Real.exp (a : ℝ) := two_pow_le_exp_nat a
        have h2e : (2 : ℝ) ≤ Real.exp 3 := by
          have := Real.add_one_le_exp (3 : ℝ); linarith
        calc Real.exp 1 * (2 * (2 : ℝ) ^ a) ≤ Real.exp 1 * (Real.exp 3 * Real.exp (a : ℝ)) := by gcongr
          _ = Real.exp ((a : ℝ) + 4) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      exact h3.trans h4
    calc (((2 ^ bz * 2 ^ by_).choose m₁ : ℕ) : ℝ)
        ≤ (Real.exp 1 * ((2 ^ bz * 2 ^ by_ : ℕ) : ℝ) / (m₁ : ℝ)) ^ m₁ := h1
      _ ≤ (Real.exp ((a : ℝ) + 4)) ^ m₁ := pow_le_pow_left₀ (by positivity) hbase_le m₁
      _ = Real.exp ((m₁ : ℝ) * ((a : ℝ) + 4)) := by rw [← Real.exp_nat_mul]
  have hpref : (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d) ≤
      Real.exp (((w + G * L + h * d : ℕ) : ℝ)) := by
    have hw2 : (w : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast (Nat.lt_two_pow_self (n := w)).le
    have hch2 : ((G * L).choose d : ℝ) ≤ (2 : ℝ) ^ (G * L) := by
      exact_mod_cast Nat.choose_le_two_pow (G * L) d
    calc (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d)
        ≤ (2 : ℝ) ^ w * (2 : ℝ) ^ (G * L) * (2 : ℝ) ^ (h * d) := by gcongr
      _ = (2 : ℝ) ^ (w + G * L + h * d) := by rw [pow_add, pow_add]
      _ ≤ Real.exp (((w + G * L + h * d : ℕ) : ℝ)) := two_pow_le_exp_nat _
  have hexp_tail : (a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2) ≤ -37 * (a : ℝ) := by
    dsimp only [b]
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
    have heq : 3 * ((1024 * a ^ 3 : ℕ) : ℝ) / (80 * (a : ℝ) ^ 2) = (192 / 5 : ℝ) * (a : ℝ) := by
      push_cast; field_simp [ha_ne]; ring
    rw [heq]; linarith
  have hexp_tot : ((w + G * L + h * d : ℕ) : ℝ) + (m₁ : ℝ) * ((a : ℝ) + 4) +
      (m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2)) < 0 := by
    have hstep1 : (m₁ : ℝ) * ((a : ℝ) + 4) +
        (m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2)) ≤ -30 * (a : ℝ) * (m₁ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_tail (Nat.cast_nonneg m₁)
      have ha4 : (4 : ℝ) ≤ 6 * (a : ℝ) := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
        linarith
      nlinarith only [h1, ha4]
    have hGL_le : G * L ≤ 2 ^ (20 * a) * (16 * k ^ 4) := by
      have h2logk : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k := by
        rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      have hL_le : L ≤ 2 ^ (4 * a) * (16 * k ^ 4) := by
        have hpow4 : 2 ^ (4 * (Nat.log 2 k + 1)) = (2 ^ (Nat.log 2 k + 1)) ^ 4 := by
          rw [mul_comm, pow_mul]
        dsimp only [L]; rw [pow_add, hpow4]
        have h1 : (2 ^ (Nat.log 2 k + 1)) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left h2logk 4
        exact Nat.mul_le_mul_left _ (h1.trans_eq (by ring : (2 * k) ^ 4 = 16 * k ^ 4))
      calc G * L ≤ 2 ^ (16 * a) * (2 ^ (4 * a) * (16 * k ^ 4)) := Nat.mul_le_mul_left _ hL_le
        _ = 2 ^ (20 * a) * (16 * k ^ 4) := by rw [← mul_assoc, ← pow_add, show 16 * a + 4 * a = 20 * a by omega]
    have hd_le_GL : d ≤ G * L := by
      have h1 : G * L / a ≤ G * L / 2 := Nat.div_le_div_left (by omega) (by decide)
      have h2 : 2 ≤ G * L := by
        have hG2 : 2 ≤ G := by
          dsimp only [G]
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (16 * a) := Nat.pow_le_pow_right (by decide) (by omega)
        have hL1 : 1 ≤ L := Nat.two_pow_pos (4 * a + 4 * (Nat.log 2 k + 1))
        nlinarith only [hG2, hL1]
      have hdiv_le : G * L / a + 1 ≤ G * L := by omega
      exact hd_ub.trans hdiv_le
    have hw_le_GL : w ≤ G * L := by
      have hb_le_G : b ≤ G := by
        have h1 : a ≤ 2 ^ a := (Nat.lt_two_pow_self).le
        have h2 : a ^ 3 ≤ 2 ^ (3 * a) := by rw [mul_comm 3, pow_mul]; exact Nat.pow_le_pow_left h1 3
        have h1024 : 1024 = 2 ^ 10 := by decide
        calc b = 2 ^ 10 * a ^ 3 := by dsimp only [b]; rw [h1024]
          _ ≤ 2 ^ 10 * 2 ^ (3 * a) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ (10 + 3 * a) := (pow_add 2 10 (3 * a)).symm
          _ ≤ 2 ^ (16 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      have : w ≤ b := hw_le_3a2.trans (by dsimp only [b]; nlinarith only [ha_4096])
      exact this.trans (hb_le_G.trans (Nat.le_mul_of_pos_right G (Nat.two_pow_pos (4 * a + 4 * (Nat.log 2 k + 1)))))
    have hLHS_le : ((w + G * L + h * d : ℕ) : ℝ) ≤ 64 * (2 : ℝ) ^ (20 * a) * (k : ℝ) ^ 5 := by
      have h1 : w + G * L + h * d ≤ (k + 2) * (G * L) := by
        calc w + G * L + h * d ≤ G * L + G * L + k * (G * L) :=
            Nat.add_le_add (Nat.add_le_add hw_le_GL le_rfl) (Nat.mul_le_mul hh_le_k hd_le_GL)
          _ = (k + 2) * (G * L) := by ring
      have h2 : (k + 2) * (G * L) ≤ 64 * 2 ^ (20 * a) * k ^ 5 := by
        calc (k + 2) * (G * L) ≤ (2 * k) * (2 ^ (20 * a) * (16 * k ^ 4)) :=
            Nat.mul_le_mul (by omega) hGL_le
          _ = 32 * (2 ^ (20 * a) * k ^ 5) := by ring
          _ ≤ 64 * (2 ^ (20 * a) * k ^ 5) := Nat.mul_le_mul_right _ (by decide)
          _ = 64 * 2 ^ (20 * a) * k ^ 5 := by ring
      exact_mod_cast (h1.trans h2)
    have hRHS_ge : 64 * (2 : ℝ) ^ (20 * a) * (k : ℝ) ^ 5 < 30 * (a : ℝ) * (m₁ : ℝ) := by
      have h20 : (2 : ℝ) ^ (20 * a) * 64 < 30 * (a : ℝ) * (2 : ℝ) ^ (23 * a - 1) := by
        have h23 : 23 * a - 1 = 20 * a + (3 * a - 1) := by omega
        rw [h23, pow_add]
        have h64 : (64 : ℝ) < 30 * (a : ℝ) * (2 : ℝ) ^ (3 * a - 1) := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * a - 1) := by exact_mod_cast Nat.one_le_two_pow
          have h2 : (4096 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_4096
          nlinarith only [h1, h2]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (20 * a) := by positivity
        nlinarith only [h64, hpos]
      have hk5 : (0 : ℝ) < (k : ℝ) ^ 5 := by positivity
      have h1 : 64 * (2 : ℝ) ^ (20 * a) * (k : ℝ) ^ 5 <
          30 * (a : ℝ) * ((2 : ℝ) ^ (23 * a - 1) * (k : ℝ) ^ 5) := by
        nlinarith only [h20, hk5]
      have h2 : 30 * (a : ℝ) * ((2 : ℝ) ^ (23 * a - 1) * (k : ℝ) ^ 5) ≤ 30 * (a : ℝ) * (m₁ : ℝ) :=
        mul_le_mul_of_nonneg_left hm₁_lb (by positivity)
      linarith only [h1, h2]
    linarith only [hstep1, hLHS_le, hRHS_ge]
  calc
    (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d) *
        (((2 ^ bz * 2 ^ by_).choose m₁ : ℕ) : ℝ) *
        Real.exp ((m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2)))
      ≤ Real.exp (((w + G * L + h * d : ℕ) : ℝ)) * Real.exp ((m₁ : ℝ) * ((a : ℝ) + 4)) *
          Real.exp ((m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2))) := by gcongr
    _ = Real.exp (((w + G * L + h * d : ℕ) : ℝ) + (m₁ : ℝ) * ((a : ℝ) + 4) +
          (m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_tot
    _ = 1 := Real.exp_zero

/-- Modular helper: expander amplification, shift multiset, and correlation bounds for Lemma 3a. -/
private lemma lemma3a_shift_corr_ok {a m_w u U_val : ℕ}
    (ha_4096 : 4096 ≤ a) (hU : 1 ≤ U_val) (h2U2 : 2 * U_val ^ 2 < 2 ^ u)
    (hw_le_3a2 : a * m_w ≤ 3 * a ^ 2)
    (hdrop_le : 59 * (Nat.log 2 a + 1) + 5 ≤ a)
    (hu_le_weff : u ≤ a * m_w * (a - (59 * (Nat.log 2 a + 1) + 5))) :
    let δ_w : ℝ := ((2 ^ a : ℕ) : ℝ)⁻¹
    let w : ℕ := a * m_w
    let b : ℕ := 1024 * a ^ 3
    let t_step : ℕ := 75 * a
    let bd' : ℕ := 2 * a + Nat.log 2 (600 * a ^ 2) + 2
    ((49 / 50 : ℝ) ^ t_step ≤ δ_w ^ 2) ∧
    (2 * ((2 : ℝ) ^ (a * (t_step * 4)) - 1) * Real.exp (-((2 ^ bd' : ℕ) : ℝ) * δ_w ^ 2 / 2) < 1) ∧
    ((1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) * ((2 * w).factorial : ℝ) *
      (8 : ℝ) ^ w * δ_w ^ (w - 3 * (w / a) - 2 * w / a) ≤ (2 * (U_val : ℝ) ^ 2)⁻¹) := by
  intro δ_w w b t_step bd'
  have ha_pos : 0 < a := by omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [t_step, δ_w]
    rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm a 2]
    calc (49 / 50 : ℝ) ^ (75 * a) = ((49 / 50 : ℝ) ^ 75) ^ a := pow_mul _ _ _
      _ ≤ (1 / 4 : ℝ) ^ a := pow_le_pow_left₀ (by positivity) mgg_pow_75_le_quarter a
      _ = ((2 : ℝ) ^ (2 * a))⁻¹ := by
          rw [one_div, inv_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  · have hD'_lb : (300 * (a : ℝ) ^ 2 + 2) ≤ ((2 ^ bd' : ℕ) : ℝ) * δ_w ^ 2 / 2 := by
      have h1 : 600 * a ^ 2 ≤ 2 ^ (Nat.log 2 (600 * a ^ 2) + 1) :=
        (Nat.lt_pow_succ_log_self (by decide) _).le
      have h2 : 2 ^ bd' = 2 ^ (2 * a) * (2 * 2 ^ (Nat.log 2 (600 * a ^ 2) + 1)) := by
        dsimp only [bd']
        rw [show 2 * a + Nat.log 2 (600 * a ^ 2) + 2 =
          2 * a + (Nat.log 2 (600 * a ^ 2) + 1 + 1) by omega, pow_add, pow_succ']
      have h3 : ((2 ^ bd' : ℕ) : ℝ) * δ_w ^ 2 / 2 =
          ((2 ^ (Nat.log 2 (600 * a ^ 2) + 1) : ℕ) : ℝ) := by
        rw [h2]; dsimp only [δ_w]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
          inv_pow, ← pow_mul, mul_comm a 2]
        have hne : (2 : ℝ) ^ (2 * a) ≠ 0 := by positivity
        field_simp [hne]
      rw [h3]
      have h4 : (600 * (a : ℝ) ^ 2) ≤ ((2 ^ (Nat.log 2 (600 * a ^ 2) + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h5 : (2 : ℝ) ≤ 300 * (a : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
        nlinarith only [this]
      linarith only [h4, h5]
    have hpre : 2 * ((2 : ℝ) ^ (a * (t_step * 4)) - 1) < Real.exp (300 * (a : ℝ) ^ 2 + 2) := by
      have h1 : 2 * ((2 : ℝ) ^ (a * (t_step * 4)) - 1) < (2 : ℝ) ^ (300 * a ^ 2 + 1) := by
        have heq : a * (t_step * 4) = 300 * a ^ 2 := by dsimp only [t_step]; ring
        rw [heq, pow_succ (2 : ℝ)]
        linarith
      have h2 : (2 : ℝ) ^ (300 * a ^ 2 + 1) ≤ Real.exp ((300 * a ^ 2 + 1 : ℕ) : ℝ) :=
        two_pow_le_exp_nat _
      have h3 : Real.exp ((300 * a ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (300 * (a : ℝ) ^ 2 + 2) :=
        Real.exp_le_exp.mpr (by push_cast; linarith)
      exact h1.trans_le (h2.trans h3)
    calc 2 * ((2 : ℝ) ^ (a * (t_step * 4)) - 1) * Real.exp (-((2 ^ bd' : ℕ) : ℝ) * δ_w ^ 2 / 2)
        < Real.exp (300 * (a : ℝ) ^ 2 + 2) * Real.exp (-(300 * (a : ℝ) ^ 2 + 2)) := by
          have h1 : Real.exp (-((2 ^ bd' : ℕ) : ℝ) * δ_w ^ 2 / 2) ≤
              Real.exp (-(300 * (a : ℝ) ^ 2 + 2)) :=
            Real.exp_le_exp.mpr (by linarith only [hD'_lb])
          exact (mul_lt_mul_of_pos_right hpre (Real.exp_pos _)).trans_le
            (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · have hwb : w * b ≤ a ^ 6 := by
      calc w * b ≤ (3 * a ^ 2) * (1024 * a ^ 3) := Nat.mul_le_mul_right _ hw_le_3a2
        _ = 3072 * a ^ 5 := by ring
        _ ≤ a * a ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = a ^ 6 := by ring
    have h1 : (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) ≤ (a : ℝ) ^ (52 * w) := by
      have hbase : 1 + ((w * b : ℕ) : ℝ) ^ 2 ≤ (a : ℝ) ^ 13 := by
        have hnat : 1 + (w * b) ^ 2 ≤ a ^ 13 := by
          calc 1 + (w * b) ^ 2 ≤ 1 + (a ^ 6) ^ 2 := Nat.add_le_add_left (Nat.pow_le_pow_left hwb 2) 1
            _ = 1 + a ^ 12 := by ring
            _ ≤ 2 * a ^ 12 := by have : 1 ≤ a ^ 12 := Nat.one_le_pow 12 a ha_pos; omega
            _ ≤ a * a ^ 12 := Nat.mul_le_mul_right _ (by omega)
            _ = a ^ 13 := by ring
        exact_mod_cast hnat
      calc (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) ≤ ((a : ℝ) ^ 13) ^ (4 * w) :=
          pow_le_pow_left₀ (by positivity) hbase (4 * w)
        _ = (a : ℝ) ^ (52 * w) := by rw [← pow_mul]; ring
    have h2 : ((2 * w).factorial : ℝ) ≤ (a : ℝ) ^ (6 * w) := by
      have hnat : (2 * w).factorial ≤ a ^ (6 * w) := by
        have h2w : 2 * w ≤ a ^ 3 := by
          calc 2 * w ≤ 2 * (3 * a ^ 2) := Nat.mul_le_mul_left 2 hw_le_3a2
            _ = 6 * a ^ 2 := by ring
            _ ≤ a * a ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = a ^ 3 := by ring
        calc (2 * w).factorial ≤ (2 * w) ^ (2 * w) := Nat.factorial_le_pow (2 * w)
          _ ≤ (a ^ 3) ^ (2 * w) := Nat.pow_le_pow_left h2w (2 * w)
          _ = a ^ (6 * w) := by rw [← pow_mul]; ring
      exact_mod_cast hnat
    have h3 : (8 : ℝ) ^ w ≤ (a : ℝ) ^ w := by
      have : (8 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 8 ≤ a)
      exact pow_le_pow_left₀ (by norm_num) this w
    have hpref : (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) * ((2 * w).factorial : ℝ) * (8 : ℝ) ^ w ≤
        (2 : ℝ) ^ (w * (59 * (Nat.log 2 a + 1))) := by
      have ha2 : (a : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 a + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) a).le
      calc (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) * ((2 * w).factorial : ℝ) * (8 : ℝ) ^ w
          ≤ (a : ℝ) ^ (52 * w) * (a : ℝ) ^ (6 * w) * (a : ℝ) ^ w := by gcongr
        _ = (a : ℝ) ^ (59 * w) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ ((2 : ℝ) ^ (Nat.log 2 a + 1)) ^ (59 * w) := pow_le_pow_left₀ (Nat.cast_nonneg a) ha2 _
        _ = (2 : ℝ) ^ (w * (59 * (Nat.log 2 a + 1))) := by rw [← pow_mul]; congr 1; ring
    have hexp_δ : w - 3 * (w / a) - 2 * w / a = m_w * (a - 5) := by
      have hdiv1 : w / a = m_w := Nat.mul_div_cancel_left m_w ha_pos
      have hdiv2 : 2 * w / a = 2 * m_w := by
        rw [show 2 * w = a * (2 * m_w) by dsimp only [w]; ring,
          Nat.mul_div_cancel_left (2 * m_w) ha_pos]
      rw [hdiv1, hdiv2]
      dsimp only [w]
      have h5 : 5 ≤ a := by omega
      have hsub : a * m_w = m_w * (a - 5) + 3 * m_w + 2 * m_w := by
        have : m_w * (a - 5) + 5 * m_w = m_w * a := by
          rw [mul_comm 5 m_w, ← mul_add, Nat.sub_add_cancel h5]
        linarith only [this]
      omega
    have hδ_pow : δ_w ^ (w - 3 * (w / a) - 2 * w / a) = ((2 : ℝ) ^ (w * (a - 5)))⁻¹ := by
      rw [hexp_δ]; dsimp only [δ_w]
      rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      congr 2; dsimp only [w]; ring
    rw [hδ_pow]
    have hsub_exp : u + w * (59 * (Nat.log 2 a + 1)) ≤ w * (a - 5) := by
      have h1 : w * (59 * (Nat.log 2 a + 1)) + w * (a - (59 * (Nat.log 2 a + 1) + 5)) = w * (a - 5) := by
        rw [← mul_add]; congr 1; omega
      have hu' : u ≤ w * (a - (59 * (Nat.log 2 a + 1) + 5)) := hu_le_weff
      omega
    calc (1 + ((w * b : ℕ) : ℝ) ^ 2) ^ (4 * w) * ((2 * w).factorial : ℝ) * (8 : ℝ) ^ w *
          ((2 : ℝ) ^ (w * (a - 5)))⁻¹
        ≤ (2 : ℝ) ^ (w * (59 * (Nat.log 2 a + 1))) * ((2 : ℝ) ^ (w * (a - 5)))⁻¹ :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
      _ ≤ ((2 : ℝ) ^ u)⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have hpow : (2 : ℝ) ^ (u + w * (59 * (Nat.log 2 a + 1))) ≤ (2 : ℝ) ^ (w * (a - 5)) :=
            pow_le_pow_right₀ (by norm_num) hsub_exp
          rw [pow_add] at hpow
          have hne : (2 : ℝ) ^ u ≠ 0 := by positivity
          calc (2 : ℝ) ^ (w * (59 * (Nat.log 2 a + 1)))
              = ((2 : ℝ) ^ u)⁻¹ * ((2 : ℝ) ^ u * (2 : ℝ) ^ (w * (59 * (Nat.log 2 a + 1)))) := by
                field_simp [hne]
            _ ≤ ((2 : ℝ) ^ u)⁻¹ * (2 : ℝ) ^ (w * (a - 5)) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (2 * (U_val : ℝ) ^ 2)⁻¹ := by
          apply inv_anti₀ (by positivity)
          exact_mod_cast h2U2.le

/-- Modular helper: total gate budget `lemma3aCost ≤ sn`. -/
private lemma lemma3a_cost_ok {a w k sn bx m_tor ρ : ℕ}
    (ha_4096 : 4096 ≤ a) (hk_512 : 512 ≤ k) (ha_le_k : a ≤ k)
    (hw_le_3a2 : w ≤ 3 * a ^ 2)
    (hlog_a : 256 * (Nat.log 2 a + 1) ≤ a)
    (h2k_le_sn : 2 ^ k ≤ sn)
    (hexp_dom : 2 ^ (30 * a) * (1000000 * k ^ 12) ≤ sn)
    (hdrop_le : 24 * a + 8 * (Nat.log 2 k + 1) ≤ k)
    (hρ_pos : 1 ≤ ρ)
    (hGrho_le : 2 ^ (16 * a) * ρ * 2 ^ (4 * a + 4 * (Nat.log 2 k + 1)) ≤ sn - sn / k)
    (h2bx_ub : 2 ^ bx ≤ 4 * 2 ^ (2 * a) * (2 ^ (16 * a) * ρ + 1))
    (hbx_le : bx ≤ k + 4)
    (hm_tor_eq : m_tor = (bx + 24 * a + 5 * (Nat.log 2 k + 1) + 1) / 2) :
    let u_G := 16 * a
    let u_L := 4 * a + 4 * (Nat.log 2 k + 1)
    let G := 2 ^ u_G
    let L := 2 ^ u_L
    let h := k - (24 * a + 8 * (Nat.log 2 k + 1))
    let b := 1024 * a ^ 3
    let bz := 24 * a
    let by_ := 5 * (Nat.log 2 k + 1)
    let t_step := 75 * a
    let bd' := 2 * a + Nat.log 2 (600 * a ^ 2) + 2
    lemma3aCost w a t_step m_tor bx bz by_ bd' b G L ρ h u_G u_L ≤ sn := by
  intro u_G u_L G L h b bz by_ t_step bd'
  have ha_pos : 0 < a := by omega
  have hG_pos : 0 < G := Nat.two_pow_pos u_G
  have hL_pos : 0 < L := Nat.two_pow_pos u_L
  have h2logk_le : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hL_ge : 2 ^ (4 * a) * k ^ 4 ≤ L := by
    have hpow4 : 2 ^ (4 * (Nat.log 2 k + 1)) = (2 ^ (Nat.log 2 k + 1)) ^ 4 := by
      rw [mul_comm, pow_mul]
    dsimp only [L, u_L]; rw [pow_add, hpow4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le 4)
  have hGL_le : G * L ≤ 2 ^ (20 * a) * (16 * k ^ 4) := by
    have hL_le : L ≤ 2 ^ (4 * a) * (16 * k ^ 4) := by
      have hpow4 : 2 ^ (4 * (Nat.log 2 k + 1)) = (2 ^ (Nat.log 2 k + 1)) ^ 4 := by
        rw [mul_comm, pow_mul]
      dsimp only [L, u_L]; rw [pow_add, hpow4]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h2logk_le 4).trans_eq (by ring : (2 * k) ^ 4 = 16 * k ^ 4))
    calc G * L ≤ 2 ^ (16 * a) * (2 ^ (4 * a) * (16 * k ^ 4)) := Nat.mul_le_mul_left _ hL_le
      _ = 2 ^ (20 * a) * (16 * k ^ 4) := by rw [← mul_assoc, ← pow_add, show 16 * a + 4 * a = 20 * a by omega]
  have hlead : G * ρ * (L - 1) ≤ sn - sn / k :=
    (Nat.mul_le_mul_left (G * ρ) (Nat.sub_le L 1)).trans hGrho_le
  have hsn_div_k : 2 ^ (30 * a) * (1000000 * k ^ 11) ≤ sn / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    calc 2 ^ (30 * a) * (1000000 * k ^ 11) * k = 2 ^ (30 * a) * (1000000 * k ^ 12) := by ring
      _ ≤ sn := hexp_dom
  have h2bd'_le : 2 ^ bd' ≤ 2 ^ (2 * a) * (2400 * a ^ 2) := by
    have h1 : 2 ^ (Nat.log 2 (600 * a ^ 2) + 2) ≤ 4 * (600 * a ^ 2) := by
      rw [pow_add, show 2 ^ 2 = 4 by decide]
      have h2 := Nat.pow_log_le_self 2 (show 600 * a ^ 2 ≠ 0 by positivity)
      linarith only [h2]
    dsimp only [bd']; rw [add_assoc, pow_add]
    exact Nat.mul_le_mul_left _ (h1.trans_eq (by ring))
  have hbd'_le : bd' ≤ 16 * a := by
    have := nat_log_sq_le a (by omega)
    have hlog_le : Nat.log 2 a + 1 ≤ a := by
      have : Nat.log 2 a < a := (Nat.log_lt_iff_lt_pow (by decide) ha_pos.ne').mpr Nat.lt_two_pow_self
      omega
    dsimp only [bd']; omega
  have hlogk_le : Nat.log 2 k + 1 ≤ k := by
    have : Nat.log 2 k < k := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr Nat.lt_two_pow_self
    omega
  have hm_tor_le : m_tor ≤ 16 * k := by rw [hm_tor_eq]; omega
  have h2by_le : 2 ^ by_ ≤ 32 * k ^ 5 := by
    dsimp only [by_]; rw [mul_comm 5, pow_mul]
    exact (Nat.pow_le_pow_left h2logk_le 5).trans_eq (by ring)
  have hT1 : w * (2 ^ bd' * (2 * bd') + (a * (t_step * 4)) * (2 ^ bd' - 1)) ≤
      2 ^ (30 * a) * (100000 * k ^ 11) := by
    have h1 : 2 ^ bd' * (2 * bd') + (a * (t_step * 4)) * (2 ^ bd' - 1) ≤ 2 ^ bd' * (332 * a ^ 2) := by
      have hsub : 2 ^ bd' - 1 ≤ 2 ^ bd' := Nat.sub_le _ _
      have h2bd : 2 * bd' ≤ 32 * a ^ 2 := by nlinarith only [hbd'_le, ha_4096]
      have h300 : a * (t_step * 4) = 300 * a ^ 2 := by dsimp only [t_step]; ring
      rw [h300]
      nlinarith only [h2bd, hsub]
    calc w * (2 ^ bd' * (2 * bd') + (a * (t_step * 4)) * (2 ^ bd' - 1))
        ≤ (3 * a ^ 2) * (2 ^ (2 * a) * (2400 * a ^ 2) * (332 * a ^ 2)) :=
          Nat.mul_le_mul hw_le_3a2 (h1.trans (Nat.mul_le_mul_right _ h2bd'_le))
      _ = 2 ^ (2 * a) * (2390400 * a ^ 6) := by ring
      _ ≤ 2 ^ (30 * a) * (100000 * k ^ 11) := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) ?_
          have ha6 : a ^ 6 ≤ k ^ 6 := Nat.pow_le_pow_left ha_le_k 6
          have hk5 : 512 ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left hk_512 5
          have hk11 : k ^ 6 * 512 ^ 5 ≤ k ^ 11 := by
            calc k ^ 6 * 512 ^ 5 ≤ k ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ hk5
              _ = k ^ 11 := by ring
          have h512 : 24 ≤ 512 ^ 5 := by decide
          have : 24 * a ^ 6 ≤ k ^ 11 :=
            calc 24 * a ^ 6 ≤ 24 * k ^ 6 := Nat.mul_le_mul_left 24 ha6
              _ ≤ 512 ^ 5 * k ^ 6 := Nat.mul_le_mul_right _ h512
              _ = k ^ 6 * 512 ^ 5 := by ring
              _ ≤ k ^ 11 := hk11
          omega
  have hT2 : w * (t_step * (34 * m_tor) + 4 * (a * (t_step * 4))) ≤
      2 ^ (30 * a) * (100000 * k ^ 11) := by
    have h1 : t_step * (34 * m_tor) + 4 * (a * (t_step * 4)) ≤ 50000 * k ^ 2 := by
      dsimp only [t_step]; nlinarith only [hm_tor_le, ha_le_k, hk_512]
    calc w * (t_step * (34 * m_tor) + 4 * (a * (t_step * 4)))
        ≤ (3 * k ^ 2) * (50000 * k ^ 2) :=
          Nat.mul_le_mul (hw_le_3a2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ha_le_k 2))) h1
      _ ≤ 1 * (100000 * k ^ 11) := by
          have : k ^ 4 * 512 ≤ k ^ 11 := by
            have h1 : 512 ≤ k ^ 7 := by
              calc 512 ≤ k := hk_512
                _ = k ^ 1 := (pow_one k).symm
                _ ≤ k ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
            calc k ^ 4 * 512 ≤ k ^ 4 * k ^ 7 := Nat.mul_le_mul_left _ h1
              _ = k ^ 11 := by ring
          nlinarith only [this]
      _ ≤ 2 ^ (30 * a) * (100000 * k ^ 11) := Nat.mul_le_mul_right _ Nat.one_le_two_pow
  have hT3 : w * (bx * (1 + (2 ^ bx + G * ρ) * 3)) ≤ sn / (8 * k) := by
    have hGr_pos : 1 ≤ G * ρ := Nat.mul_pos hG_pos hρ_pos
    have h1 : 1 + (2 ^ bx + G * ρ) * 3 ≤ 32 * 2 ^ (2 * a) * (G * ρ) := by
      have h2a : 1 ≤ 2 ^ (2 * a) := Nat.one_le_two_pow
      have h2bx' : 2 ^ bx ≤ 8 * 2 ^ (2 * a) * (G * ρ) := by
        calc 2 ^ bx ≤ 4 * 2 ^ (2 * a) * (G * ρ + 1) := h2bx_ub
          _ ≤ 4 * 2 ^ (2 * a) * (2 * (G * ρ)) := Nat.mul_le_mul_left _ (by omega)
          _ = 8 * 2 ^ (2 * a) * (G * ρ) := by ring
      nlinarith only [h2bx', h2a, hGr_pos]
    have hwbx : w * bx ≤ 6 * a ^ 2 * k := by
      calc w * bx ≤ (3 * a ^ 2) * (2 * k) := Nat.mul_le_mul hw_le_3a2 (by omega)
        _ = 6 * a ^ 2 * k := by ring
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 8 * k)]
    have hcoef : 8 * k * (6 * a ^ 2 * k * (32 * 2 ^ (2 * a))) ≤ L := by
      have ha2 : 1536 * a ^ 2 ≤ 2 ^ (2 * a) := by
        have hsq : a ^ 2 ≤ 2 ^ (2 * (Nat.log 2 a + 1)) := by
          rw [mul_comm 2, pow_mul]
          exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) a).le 2
        calc 1536 * a ^ 2 ≤ 2 ^ 11 * 2 ^ (2 * (Nat.log 2 a + 1)) := Nat.mul_le_mul (by decide) hsq
          _ = 2 ^ (11 + 2 * (Nat.log 2 a + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 8 * k * (6 * a ^ 2 * k * (32 * 2 ^ (2 * a)))
          = (1536 * a ^ 2) * 2 ^ (2 * a) * k ^ 2 := by ring
        _ ≤ 2 ^ (2 * a) * 2 ^ (2 * a) * k ^ 4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ ha2) (Nat.pow_le_pow_right (by omega) (by decide))
        _ = 2 ^ (4 * a) * k ^ 4 := by rw [← pow_add, show 2 * a + 2 * a = 4 * a by omega]
        _ ≤ L := hL_ge
    calc w * (bx * (1 + (2 ^ bx + G * ρ) * 3)) * (8 * k)
        = 8 * k * (w * bx * (1 + (2 ^ bx + G * ρ) * 3)) := by ring
      _ ≤ 8 * k * (6 * a ^ 2 * k * (32 * 2 ^ (2 * a) * (G * ρ))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hwbx h1)
      _ = (8 * k * (6 * a ^ 2 * k * (32 * 2 ^ (2 * a)))) * (G * ρ) := by ring
      _ ≤ L * (G * ρ) := Nat.mul_le_mul_right _ hcoef
      _ = G * ρ * L := by ring
      _ ≤ sn := hGrho_le.trans (Nat.sub_le _ _)
  have hT45 :
      w * (2 ^ bz * (2 * bz) + (b * u_G) * (2 ^ bz - 1)) +
      w * (2 ^ (bz + by_) * (2 * (bz + by_)) + (b * (u_L + h)) * (2 ^ (bz + by_) - 1)) ≤
      2 ^ (30 * a) * (200000 * k ^ 11) := by
    have huL_h : u_L + h ≤ 9 * k := by dsimp only [u_L, h]; omega
    have h2bz_by : 2 ^ (bz + by_) ≤ 2 ^ (24 * a) * (32 * k ^ 5) := by
      rw [pow_add]; exact Nat.mul_le_mul_left _ h2by_le
    have hT4 : w * (2 ^ bz * (2 * bz) + (b * u_G) * (2 ^ bz - 1)) ≤ 2 ^ (30 * a) * (100000 * k ^ 11) := by
      have h1 : 2 ^ bz * (2 * bz) + (b * u_G) * (2 ^ bz - 1) ≤ 2 ^ (24 * a) * (20000 * a ^ 4) := by
        have hsub : 2 ^ bz - 1 ≤ 2 ^ bz := Nat.sub_le _ _
        have ha4 : a ≤ a ^ 4 := le_self_pow₀ (by omega) (by decide)
        have h2bz : 2 * bz ≤ 48 * a ^ 4 := by dsimp only [bz]; omega
        have hbu : b * u_G = 16384 * a ^ 4 := by dsimp only [b, u_G]; ring
        have hbz_eq : 2 ^ bz = 2 ^ (24 * a) := rfl
        rw [hbz_eq] at hsub ⊢
        rw [hbu]
        nlinarith only [h2bz, hsub]
      calc w * (2 ^ bz * (2 * bz) + (b * u_G) * (2 ^ bz - 1))
          ≤ (3 * a ^ 2) * (2 ^ (24 * a) * (20000 * a ^ 4)) := Nat.mul_le_mul hw_le_3a2 h1
        _ = 2 ^ (24 * a) * (60000 * a ^ 6) := by ring
        _ ≤ 2 ^ (30 * a) * (100000 * k ^ 11) := by
            refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) ?_
            have : a ^ 6 ≤ k ^ 11 :=
              (Nat.pow_le_pow_left ha_le_k 6).trans (Nat.pow_le_pow_right (by omega) (by decide))
            omega
    have hT5 : w * (2 ^ (bz + by_) * (2 * (bz + by_)) + (b * (u_L + h)) * (2 ^ (bz + by_) - 1)) ≤
        2 ^ (30 * a) * (100000 * k ^ 11) := by
      have h1 : 2 ^ (bz + by_) * (2 * (bz + by_)) + (b * (u_L + h)) * (2 ^ (bz + by_) - 1) ≤
          2 ^ (bz + by_) * (10000 * k ^ 4) := by
        have hsub : 2 ^ (bz + by_) - 1 ≤ 2 ^ (bz + by_) := Nat.sub_le _ _
        have hbzby1 : 2 * (bz + by_) ≤ 60 * k := by dsimp only [bz, by_]; omega
        have hbzby : 2 * (bz + by_) ≤ 60 * k ^ 4 := by
          have hk4 : k ≤ k ^ 4 := le_self_pow₀ (by omega) (by decide)
          nlinarith only [hk4, hbzby1]
        have hbu : b * (u_L + h) ≤ 9216 * k ^ 4 := by
          have : b ≤ 1024 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha_le_k 3)
          nlinarith only [this, huL_h]
        nlinarith only [hsub, hbzby, hbu]
      calc w * (2 ^ (bz + by_) * (2 * (bz + by_)) + (b * (u_L + h)) * (2 ^ (bz + by_) - 1))
          ≤ (3 * k ^ 2) * (2 ^ (24 * a) * (32 * k ^ 5) * (10000 * k ^ 4)) :=
            Nat.mul_le_mul
              (hw_le_3a2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left ha_le_k 2)))
              (h1.trans (Nat.mul_le_mul_right _ h2bz_by))
        _ = 2 ^ (24 * a) * (960000 * k ^ 11) := by ring
        _ ≤ 2 ^ (30 * a) * (100000 * k ^ 11) := by
            have h10 : 2 ^ (24 * a) * 10 ≤ 2 ^ (30 * a) := by
              have h6 : 10 ≤ 2 ^ (6 * a) := (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
              calc 2 ^ (24 * a) * 10 ≤ 2 ^ (24 * a) * 2 ^ (6 * a) := Nat.mul_le_mul_left _ h6
                _ = 2 ^ (30 * a) := by rw [← pow_add, show 24 * a + 6 * a = 30 * a by omega]
            calc 2 ^ (24 * a) * (960000 * k ^ 11)
                ≤ 2 ^ (24 * a) * (1000000 * k ^ 11) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
              _ = (2 ^ (24 * a) * 10) * (100000 * k ^ 11) := by ring
              _ ≤ 2 ^ (30 * a) * (100000 * k ^ 11) := Nat.mul_le_mul_right _ h10
    have hadd := Nat.add_le_add hT4 hT5
    calc _ ≤ 2 ^ (30 * a) * (100000 * k ^ 11) + 2 ^ (30 * a) * (100000 * k ^ 11) := hadd
      _ = 2 ^ (30 * a) * (200000 * k ^ 11) := by ring
  have hT6_route :
      G * (w * b) * (2 * u_G + 2 * u_L + 2 * h + 3) + G * L * (2 * u_L) ≤
      2 ^ (30 * a) * (100000 * k ^ 11) := by
    have hlin : 2 * u_G + 2 * u_L + 2 * h + 3 ≤ 60 * k := by dsimp only [u_G, u_L, h]; omega
    have hwb_le : w * b ≤ 3072 * k ^ 5 := by
      calc w * b ≤ (3 * a ^ 2) * (1024 * a ^ 3) := Nat.mul_le_mul_right _ hw_le_3a2
        _ = 3072 * a ^ 5 := by ring
        _ ≤ 3072 * k ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha_le_k 5)
    have h1 : G * (w * b) * (2 * u_G + 2 * u_L + 2 * h + 3) ≤ 2 ^ (16 * a) * (200000 * k ^ 6) := by
      calc G * (w * b) * (2 * u_G + 2 * u_L + 2 * h + 3)
          ≤ 2 ^ (16 * a) * (3072 * k ^ 5) * (60 * k) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hwb_le) hlin
        _ = 2 ^ (16 * a) * (184320 * k ^ 6) := by ring
        _ ≤ 2 ^ (16 * a) * (200000 * k ^ 6) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
    have h2 : G * L * (2 * u_L) ≤ 2 ^ (20 * a) * (256 * k ^ 5) := by
      calc G * L * (2 * u_L) ≤ (2 ^ (20 * a) * (16 * k ^ 4)) * (16 * k) := Nat.mul_le_mul hGL_le (by dsimp only [u_L]; omega)
        _ = 2 ^ (20 * a) * (256 * k ^ 5) := by ring
    have hk6 : 200000 * k ^ 6 ≤ 50000 * k ^ 11 := by
      have h4k : 4 ≤ k ^ 5 := (by omega : 4 ≤ k).trans (le_self_pow₀ (by omega) (by decide))
      have : 4 * k ^ 6 ≤ k ^ 11 := by calc 4 * k ^ 6 ≤ k ^ 5 * k ^ 6 := Nat.mul_le_mul_right _ h4k
                                         _ = k ^ 11 := by ring
      nlinarith only [this]
    have hk5 : 256 * k ^ 5 ≤ 50000 * k ^ 11 := by
      have : k ^ 5 ≤ k ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    calc G * (w * b) * (2 * u_G + 2 * u_L + 2 * h + 3) + G * L * (2 * u_L)
        ≤ 2 ^ (30 * a) * (50000 * k ^ 11) + 2 ^ (30 * a) * (50000 * k ^ 11) :=
          Nat.add_le_add (h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hk6))
            (h2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hk5))
      _ = 2 ^ (30 * a) * (100000 * k ^ 11) := by ring
  have hT6_rows : 2 * (G * ρ * (w * b)) + 6 * (G * ρ) ≤ sn / (8 * k) := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 8 * k)]
    have h2 : 2 * (w * b) + 6 ≤ 2 ^ (4 * a) := by
      have hwb : w * b ≤ a ^ 6 := by
        calc w * b ≤ (3 * a ^ 2) * (1024 * a ^ 3) := Nat.mul_le_mul_right _ hw_le_3a2
          _ = 3072 * a ^ 5 := by ring
          _ ≤ a * a ^ 5 := Nat.mul_le_mul_right _ (by omega)
          _ = a ^ 6 := by ring
      have ha6 : a ^ 6 ≤ 2 ^ (6 * (Nat.log 2 a + 1)) := by
        rw [mul_comm 6, pow_mul]
        exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) a).le 6
      have h3 : 3 * a ^ 6 ≤ 2 ^ (4 * a) := by
        calc 3 * a ^ 6 ≤ 2 ^ 2 * 2 ^ (6 * (Nat.log 2 a + 1)) := Nat.mul_le_mul (by decide) ha6
          _ = 2 ^ (2 + 6 * (Nat.log 2 a + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 6 ≤ a ^ 6 := (by omega : 6 ≤ a).trans (le_self_pow₀ (by omega) (by decide))
      omega
    have hcoef : (2 * (w * b) + 6) * (8 * k) ≤ L := by
      calc (2 * (w * b) + 6) * (8 * k) ≤ 2 ^ (4 * a) * (8 * k) := Nat.mul_le_mul_right _ h2
        _ ≤ 2 ^ (4 * a) * k ^ 4 := by
            refine Nat.mul_le_mul_left _ ?_
            have : 8 ≤ k ^ 3 := (by omega : 8 ≤ k).trans (le_self_pow₀ (by omega) (by decide))
            calc 8 * k ≤ k ^ 3 * k := Nat.mul_le_mul_right k this
              _ = k ^ 4 := by ring
        _ ≤ L := hL_ge
    calc (2 * (G * ρ * (w * b)) + 6 * (G * ρ)) * (8 * k)
        = (G * ρ) * ((2 * (w * b) + 6) * (8 * k)) := by ring
      _ ≤ (G * ρ) * L := Nat.mul_le_mul_left _ hcoef
      _ ≤ sn := hGrho_le.trans (Nat.sub_le _ _)
  have hT6_sig : G * ((2 ^ h - 1) * 4) + G * (L * 2 ^ h) ≤ sn / (8 * k) := by
    have h1 : G * ((2 ^ h - 1) * 4) + G * (L * 2 ^ h) ≤ 5 * (G * L * 2 ^ h) := by
      have hsub : 2 ^ h - 1 ≤ 2 ^ h := Nat.sub_le _ _
      have hG1 : G * ((2 ^ h - 1) * 4) ≤ 4 * (G * L * 2 ^ h) := by
        have hmul : (2 ^ h - 1) * 4 ≤ 4 * (L * 2 ^ h) := by nlinarith only [hsub, hL_pos]
        calc G * ((2 ^ h - 1) * 4) ≤ G * (4 * (L * 2 ^ h)) := Nat.mul_le_mul_left G hmul
          _ = 4 * (G * L * 2 ^ h) := by ring
      have hG2 : G * (L * 2 ^ h) = G * L * 2 ^ h := by ring
      linarith only [hG1, hG2]
    have hGL2h : G * L * 2 ^ h * (40 * k) ≤ sn := by
      have hGL2h_pow : G * L * 2 ^ h = 2 ^ (u_G + u_L + h) := by
        dsimp only [G, L]; rw [← pow_add, ← pow_add]
      have h40k : 40 * k ≤ 2 ^ (4 * a + 4 * (Nat.log 2 k + 1)) := by
        have hk1 : k ≤ 2 ^ (Nat.log 2 k + 1) := (Nat.lt_pow_succ_log_self (by decide) k).le
        have h40 : 40 ≤ 2 ^ (4 * a) := (by decide : 40 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc 40 * k ≤ 2 ^ (4 * a) * 2 ^ (Nat.log 2 k + 1) := Nat.mul_le_mul h40 hk1
          _ = 2 ^ (4 * a + (Nat.log 2 k + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (4 * a + 4 * (Nat.log 2 k + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      calc G * L * 2 ^ h * (40 * k)
          ≤ 2 ^ (u_G + u_L + h) * 2 ^ (4 * a + 4 * (Nat.log 2 k + 1)) := by
            rw [hGL2h_pow]; exact Nat.mul_le_mul_left _ h40k
        _ = 2 ^ (u_G + u_L + h + (4 * a + 4 * (Nat.log 2 k + 1))) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by dsimp only [u_G, u_L, h]; omega)
        _ ≤ sn := h2k_le_sn
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 8 * k)]
    calc (G * ((2 ^ h - 1) * 4) + G * (L * 2 ^ h)) * (8 * k)
        ≤ 5 * (G * L * 2 ^ h) * (8 * k) := Nat.mul_le_mul_right _ h1
      _ = G * L * 2 ^ h * (40 * k) := by ring
      _ ≤ sn := hGL2h
  have hdiv8 : 3 * (sn / (8 * k)) ≤ sn / (2 * k) := by
    have h1 : sn / (8 * k) * (8 * k) ≤ sn := Nat.div_mul_le_self _ _
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 2 * k)]; nlinarith only [h1]
  have hdiv_sum : sn / (2 * k) + 2 ^ (30 * a) * (500000 * k ^ 11) ≤ sn / k := by
    have h1 : sn / (2 * k) * 2 ≤ sn / k := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
      calc sn / (2 * k) * 2 * k = sn / (2 * k) * (2 * k) := by ring
        _ ≤ sn := Nat.div_mul_le_self _ _
    have h2 : 2 ^ (30 * a) * (500000 * k ^ 11) * 2 = 2 ^ (30 * a) * (1000000 * k ^ 11) := by ring
    omega
  unfold lemma3aCost
  have hsub_le : sn - sn / k + sn / k = sn := Nat.sub_add_cancel (Nat.div_le_self _ _)
  have hsum_nonlead :
      w * (2 ^ bd' * (2 * bd') + a * (t_step * 4) * (2 ^ bd' - 1)) +
      w * (t_step * (34 * m_tor) + 4 * (a * (t_step * 4))) +
      w * (bx * (1 + (2 ^ bx + G * ρ) * 3)) +
      w * (2 ^ bz * (2 * bz) + b * u_G * (2 ^ bz - 1)) +
      w * (2 ^ (bz + by_) * (2 * (bz + by_)) + b * (u_L + h) * (2 ^ (bz + by_) - 1)) +
      (G * (w * b) * (2 * u_G + 2 * u_L + 2 * h + 3) + 2 * (G * ρ * (w * b)) +
        (G * ((2 ^ h - 1) * 4) + G * L * (2 * u_L) + G * (L * 2 ^ h) + 6 * (G * ρ))) ≤ sn / k := by
    linarith only [hT1, hT2, hT3, hT45, hT6_route, hT6_rows, hT6_sig, hdiv8, hdiv_sum]
  linarith only [hlead, hsum_nonlead, hsub_le]

/-- Modular helper: net witness entropy `(1 - δ) * sn * log₂ sn ≤ log₂ Z_card`. -/
private lemma lemma3a_entropy_ok {a k sn G L ρ h d M Z_card : ℕ} {δ δ₁ : ℝ}
    (hδ₁_pos : 0 < δ₁) (hδ₁_le_quarter : δ₁ ≤ 1 / 4) (hδ₁_le_eighth : δ₁ ≤ δ / 8)
    (hM4 : 4 ≤ M) (hM_ge : 1 / δ₁ ≤ (M : ℝ))
    (_ha_4096 : 4096 ≤ a) (ha_ge_4M : 4 * M ≤ a)
    (hk_512 : 512 ≤ k) (hk_8M : 8 * M ≤ k) (hk_eq : k = Nat.log 2 sn) (hsn_pos : 1 ≤ sn)
    (hG_pos : 0 < G) (hL_pos : 0 < L) (hρ_pos : 1 ≤ ρ) (h2a_le_G : 2 * a ≤ G)
    (hdrop_le : M * (k - h) ≤ k) (hh_le_k : h ≤ k)
    (hGL_tiny : G * L * (1000 * k ^ 2) ≤ sn)
    (hρ_eq : ρ = (sn - sn / k) / (G * L))
    (hd_ub : d ≤ G * L / a + 1)
    (hZ_card : 2 ^ (h * ρ * (G * L)) ≤ Z_card * 2 ^ (G * L + h * ρ * d)) :
    (1 - δ) * ((sn : ℝ) * Real.logb 2 sn) ≤ Real.logb 2 (Z_card : ℝ) := by
  have hZ_pos : 0 < Z_card := by
    by_contra h0
    have hz : Z_card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_mul] at hZ_card
    exact absurd hZ_card (not_le_of_gt (Nat.two_pow_pos _))
  have hGL_pos : 0 < G * L := Nat.mul_pos hG_pos hL_pos
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by positivity
  have h1_M : 1 / (M : ℝ) ≤ δ₁ := by
    rw [div_le_iff₀ hM_pos_r]
    have h := (div_le_iff₀ hδ₁_pos).mp hM_ge
    linarith only [h]
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hcard_r : ((2 : ℝ) ^ (h * ρ * (G * L))) ≤
      (Z_card : ℝ) * ((2 : ℝ) ^ (G * L + h * ρ * d)) := by exact_mod_cast hZ_card
  have hlog_step := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hcard_r
  rw [Real.logb_pow, hlog2_1, mul_one,
    Real.logb_mul (Nat.cast_pos.mpr hZ_pos).ne' (by positivity),
    Real.logb_pow, hlog2_1, mul_one] at hlog_step
  have hh_lb : (1 - 2 * δ₁) * Real.logb 2 (sn : ℝ) ≤ (h : ℝ) := by
    have hlog_le : Real.logb 2 (sn : ℝ) ≤ (k : ℝ) + 1 := by
      rw [hk_eq]; exact logb_le_nat_log_add_one hsn_pos
    have hdrop_r : ((k - h : ℕ) : ℝ) ≤ δ₁ * (k : ℝ) := by
      have h1 : (M : ℝ) * ((k - h : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdrop_le
      have h2 : ((k - h : ℕ) : ℝ) ≤ (k : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos_r).mpr (by linarith)
      rw [div_eq_mul_one_div] at h2
      exact (h2.trans (mul_le_mul_of_nonneg_left h1_M (Nat.cast_nonneg k))).trans_eq (mul_comm _ _)
    have h1_le : (1 : ℝ) ≤ δ₁ * (k : ℝ) := by
      have h1 : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : M ≤ k)
      have h2 := (div_le_iff₀ hδ₁_pos).mp (hM_ge.trans h1)
      linarith only [h2]
    have hh_sub : (h : ℝ) = (k : ℝ) - ((k - h : ℕ) : ℝ) := by
      rw [Nat.cast_sub hh_le_k]; ring
    have h1_2d : 0 ≤ 1 - 2 * δ₁ := by linarith only [hδ₁_le_quarter]
    nlinarith only [hh_sub, hlog_le, hdrop_r, h1_le, h1_2d, hδ₁_pos]
  have hρGL_lb : (1 - 2 * δ₁) * (sn : ℝ) ≤ ((ρ * (G * L) : ℕ) : ℝ) := by
    have h1 : sn - sn / k - G * L ≤ ρ * (G * L) := by
      have hdiv := Nat.lt_mul_div_succ (sn - sn / k) hGL_pos
      rw [hρ_eq]
      have : (sn - sn / k) / (G * L) * (G * L) + G * L > sn - sn / k := by linarith only [hdiv]
      omega
    have h2 : sn / k + G * L ≤ sn / (2 * M) + sn / (2 * M) := by
      have ha1 : sn / k ≤ sn / (2 * M) := Nat.div_le_div_left (by omega) (by omega)
      have ha2 : G * L ≤ sn / (2 * M) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * M)]
        have : 2 * M ≤ 1000 * k ^ 2 := by nlinarith only [hk_8M, hk_512]
        exact (Nat.mul_le_mul_left (G * L) this).trans hGL_tiny
      exact Nat.add_le_add ha1 ha2
    have h3 : ((sn / (2 * M) : ℕ) : ℝ) ≤ (δ₁ / 2) * (sn : ℝ) := by
      have hdiv : ((sn / (2 * M) : ℕ) : ℝ) ≤ (sn : ℝ) / ((2 * M : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self sn (2 * M)
      have h2M : (1 : ℝ) / ((2 * M : ℕ) : ℝ) ≤ δ₁ / 2 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hM_pos_r).mp h1_M
        linarith only [this]
      rw [div_eq_mul_one_div] at hdiv
      exact (hdiv.trans (mul_le_mul_of_nonneg_left h2M (Nat.cast_nonneg sn))).trans_eq (mul_comm _ _)
    have h4 : (sn : ℝ) - ((sn / k + G * L : ℕ) : ℝ) ≤ ((ρ * (G * L) : ℕ) : ℝ) := by
      have hnat : sn - (sn / k + G * L) ≤ ρ * (G * L) := by omega
      have hcast : ((sn - (sn / k + G * L) : ℕ) : ℝ) ≤ ((ρ * (G * L) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hsub : (sn : ℝ) - ((sn / k + G * L : ℕ) : ℝ) ≤ ((sn - (sn / k + G * L) : ℕ) : ℝ) := by
        by_cases hle : sn / k + G * L ≤ sn
        · rw [Nat.cast_sub hle]
        · push Not at hle
          have : (sn : ℝ) < ((sn / k + G * L : ℕ) : ℝ) := by exact_mod_cast hle
          have : (0 : ℝ) ≤ ((sn - (sn / k + G * L) : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
      linarith only [hcast, hsub]
    have h2_r : ((sn / k + G * L : ℕ) : ℝ) ≤ 2 * ((sn / (2 * M) : ℕ) : ℝ) := by
      have : ((sn / k + G * L : ℕ) : ℝ) ≤ ((sn / (2 * M) + sn / (2 * M) : ℕ) : ℝ) :=
        Nat.cast_le.mpr h2
      push_cast at this ⊢; linarith only [this]
    linarith only [h4, h2_r, h3]
  have hloss : ((G * L + h * ρ * d : ℕ) : ℝ) ≤ 2 * δ₁ * ((h * ρ * (G * L) : ℕ) : ℝ) := by
    have h1 : d * (2 * M) ≤ G * L := by
      have hdiv : G * L / a * (2 * M) ≤ G * L / 2 := by
        rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
        have h1 : G * L / a * a ≤ G * L := Nat.div_mul_le_self _ _
        have : G * L / a * (2 * M * 2) ≤ G * L := (Nat.mul_le_mul_left _ (by omega : 2 * M * 2 ≤ a)).trans h1
        linarith only [this]
      have h2M_le : 2 * M ≤ G * L / 2 := by
        have : 2 * M * 2 ≤ G * L := by nlinarith only [ha_ge_4M, h2a_le_G, hL_pos]
        omega
      calc d * (2 * M) ≤ (G * L / a + 1) * (2 * M) := Nat.mul_le_mul_right _ hd_ub
        _ = G * L / a * (2 * M) + 2 * M := by ring
        _ ≤ G * L / 2 + G * L / 2 := Nat.add_le_add hdiv h2M_le
        _ ≤ G * L := by omega
    have h2 : G * L * (2 * M) ≤ h * ρ * (G * L) := by
      have h2M_h : 2 * M ≤ h := by
        have : 2 * (k - h) ≤ k := by nlinarith only [hdrop_le, hM4]
        omega
      calc G * L * (2 * M) ≤ G * L * h := Nat.mul_le_mul_left _ h2M_h
        _ ≤ G * L * (h * ρ) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right h hρ_pos)
        _ = h * ρ * (G * L) := by ring
    have h3 : (G * L + h * ρ * d) * (2 * M) ≤ 2 * (h * ρ * (G * L)) := by
      calc (G * L + h * ρ * d) * (2 * M) = G * L * (2 * M) + h * ρ * (d * (2 * M)) := by ring
        _ ≤ h * ρ * (G * L) + h * ρ * (G * L) := Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)
        _ = 2 * (h * ρ * (G * L)) := by ring
    have h3_r : ((G * L + h * ρ * d : ℕ) : ℝ) * (M : ℝ) ≤ ((h * ρ * (G * L) : ℕ) : ℝ) := by
      have hcast : ((G * L + h * ρ * d : ℕ) : ℝ) * (2 * (M : ℝ)) ≤
          2 * ((h * ρ * (G * L) : ℕ) : ℝ) := by exact_mod_cast h3
      linarith only [hcast]
    have h4 := (le_div_iff₀ hM_pos_r).mpr h3_r
    rw [div_eq_mul_one_div] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left h1_M (Nat.cast_nonneg _))
    linarith only [h5, hδ₁_pos]
  have hE_nn : 0 ≤ (sn : ℝ) * Real.logb 2 (sn : ℝ) := by
    have : 0 ≤ Real.logb 2 (sn : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hsn_pos)
    positivity
  have h1_2d : 0 ≤ 1 - 2 * δ₁ := by linarith only [hδ₁_le_quarter]
  have hprod : (1 - 2 * δ₁) * (1 - 2 * δ₁) * ((sn : ℝ) * Real.logb 2 (sn : ℝ)) ≤
      ((h * ρ * (G * L) : ℕ) : ℝ) := by
    have hmul := mul_le_mul hh_lb hρGL_lb (mul_nonneg h1_2d (Nat.cast_nonneg _)) (Nat.cast_nonneg h)
    have heq1 : (h : ℝ) * ((ρ * (G * L) : ℕ) : ℝ) = ((h * ρ * (G * L) : ℕ) : ℝ) := by push_cast; ring
    have heq2 : (1 - 2 * δ₁) * Real.logb 2 (sn : ℝ) * ((1 - 2 * δ₁) * (sn : ℝ)) =
        (1 - 2 * δ₁) * (1 - 2 * δ₁) * ((sn : ℝ) * Real.logb 2 (sn : ℝ)) := by ring
    linarith only [hmul, heq1, heq2]
  have hmain : (1 - 2 * δ₁) * ((1 - 2 * δ₁) * (1 - 2 * δ₁)) * ((sn : ℝ) * Real.logb 2 (sn : ℝ)) ≤
      ((h * ρ * (G * L) : ℕ) : ℝ) - ((G * L + h * ρ * d : ℕ) : ℝ) := by
    calc (1 - 2 * δ₁) * ((1 - 2 * δ₁) * (1 - 2 * δ₁)) * ((sn : ℝ) * Real.logb 2 (sn : ℝ))
        = (1 - 2 * δ₁) * ((1 - 2 * δ₁) * (1 - 2 * δ₁) * ((sn : ℝ) * Real.logb 2 (sn : ℝ))) := by ring
      _ ≤ (1 - 2 * δ₁) * ((h * ρ * (G * L) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hprod h1_2d
      _ ≤ ((h * ρ * (G * L) : ℕ) : ℝ) - ((G * L + h * ρ * d : ℕ) : ℝ) := by linarith only [hloss]
  have hcoeff : 1 - δ ≤ (1 - 2 * δ₁) * ((1 - 2 * δ₁) * (1 - 2 * δ₁)) := by
    have h1 : (1 - 2 * δ₁) * ((1 - 2 * δ₁) * (1 - 2 * δ₁)) =
        1 - 6 * δ₁ + 12 * δ₁ ^ 2 - 8 * δ₁ ^ 3 := by ring
    have h2 : 8 * δ₁ ^ 3 ≤ 12 * δ₁ ^ 2 := by nlinarith only [hδ₁_pos, hδ₁_le_quarter]
    linarith only [h1, h2, hδ₁_le_eighth, hδ₁_pos]
  have hfinal := (mul_le_mul_of_nonneg_right hcoeff hE_nn).trans hmain
  have hlog_step' : ((h * ρ * (G * L) : ℕ) : ℝ) - ((G * L + h * ρ * d : ℕ) : ℝ) ≤
      Real.logb 2 (Z_card : ℝ) := by linarith only [hlog_step]
  exact hfinal.trans hlog_step'

/-- Modular helper: address-width bound `2 * m_tor + a * (t_step * 4) + w * bd' ≤ n`. -/
private lemma lemma3a_naddr_ok
    {a u k sn n bx m_tor ρ c_gap m_w a_drop : ℕ}
    {ε_gap η C_u lam_n : ℝ}
    (hε_gap : 0 < ε_gap) (hη_le_quarter : η ≤ 1 / 4) (hη_le_gap : η ≤ ε_gap / 16)
    (hCu_pos : 0 < C_u) (hlam_ge : 1 ≤ lam_n)
    (ha_4096 : 4096 ≤ a) (hk_512 : 512 ≤ k) (hsn_pos : 1 ≤ sn)
    (hk_eq : k = Nat.log 2 sn)
    (ha3_le_8u : a ^ 3 ≤ 8 * u)
    (h2u_le_Cu : (2 : ℝ) ^ u ≤ C_u * lam_n)
    (ha_drop_η : (a_drop : ℝ) ≤ η * (a : ℝ))
    (ha_drop_le_quarter : 4 * a_drop ≤ a)
    (hm_w_eq : m_w = u / (a * (a - a_drop)) + 1)
    (hw_le_3a2 : a * m_w ≤ 3 * a ^ 2)
    (ha2' : 16 * c_gap * (Nat.log 2 a + 1) ≤ a)
    (hca : 1000 * c_gap ≤ a)
    (hcgap_ge : 512 / ε_gap ≤ (c_gap : ℝ))
    (hρ_pos : 1 ≤ ρ)
    (hGrho_le : 2 ^ (16 * a) * ρ * 2 ^ (4 * a + 4 * (Nat.log 2 k + 1)) ≤ sn - sn / k)
    (h2bx_ub : 2 ^ bx ≤ 4 * 2 ^ (2 * a) * (2 ^ (16 * a) * ρ + 1))
    (hm_tor_eq : m_tor = (bx + 24 * a + 5 * (Nat.log 2 k + 1) + 1) / 2)
    (hho : (sn : ℝ) * Real.logb 2 (sn : ℝ) * lam_n ^ (2 + ε_gap) / (2 : ℝ) ^ n <
      1 / (32 * C_u ^ (2 + ε_gap / 2))) :
    let w : ℕ := a * m_w
    let t_step : ℕ := 75 * a
    let bd' : ℕ := 2 * a + Nat.log 2 (600 * a ^ 2) + 2
    2 * m_tor + a * (t_step * 4) + w * bd' ≤ n := by
  intro w t_step bd'
  let bz : ℕ := 24 * a
  let by_ : ℕ := 5 * (Nat.log 2 k + 1)
  let G : ℕ := 2 ^ (16 * a)
  let L : ℕ := 2 ^ (4 * a + 4 * (Nat.log 2 k + 1))
  let a_eff : ℕ := a - a_drop
  have ha_pos : 0 < a := by omega
  have ha_eff_pos : 0 < a_eff := by dsimp only [a_eff]; omega
  have hG_pos : 0 < G := Nat.two_pow_pos _
  have h2logk_le : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2bx_by : ((2 ^ (bx + by_) : ℕ) : ℝ) ≤ 16 * ((sn : ℝ) * Real.logb 2 (sn : ℝ)) := by
    have hGr_pos : 1 ≤ G * ρ := Nat.mul_pos hG_pos hρ_pos
    have h2by : 2 ^ by_ = 2 ^ (4 * (Nat.log 2 k + 1)) * 2 ^ (Nat.log 2 k + 1) := by
      dsimp only [by_]; rw [← pow_add, show 4 * (Nat.log 2 k + 1) + (Nat.log 2 k + 1) =
        5 * (Nat.log 2 k + 1) by ring]
    have hL_eq : L = 2 ^ (4 * a) * 2 ^ (4 * (Nat.log 2 k + 1)) := by
      dsimp only [L]; rw [pow_add]
    have hnat : 2 ^ (bx + by_) ≤ 16 * sn * k := by
      rw [pow_add, h2by]
      have hstep1 : 2 ^ bx * 2 ^ (4 * (Nat.log 2 k + 1)) ≤ 8 * sn := by
        have h22 : 2 ^ (2 * a) * 2 ^ (4 * (Nat.log 2 k + 1)) ≤ L := by
          rw [hL_eq]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        calc 2 ^ bx * 2 ^ (4 * (Nat.log 2 k + 1))
            ≤ 4 * 2 ^ (2 * a) * (2 * (G * ρ)) * 2 ^ (4 * (Nat.log 2 k + 1)) :=
              Nat.mul_le_mul_right _ (h2bx_ub.trans (Nat.mul_le_mul_left _ (by dsimp only [G] at hGr_pos ⊢; omega)))
          _ = 8 * (G * ρ * (2 ^ (2 * a) * 2 ^ (4 * (Nat.log 2 k + 1)))) := by ring
          _ ≤ 8 * (G * ρ * L) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ h22)
          _ ≤ 8 * sn := Nat.mul_le_mul_left 8 (hGrho_le.trans (Nat.sub_le _ _))
      calc 2 ^ bx * (2 ^ (4 * (Nat.log 2 k + 1)) * 2 ^ (Nat.log 2 k + 1))
          = (2 ^ bx * 2 ^ (4 * (Nat.log 2 k + 1))) * 2 ^ (Nat.log 2 k + 1) := by ring
        _ ≤ (8 * sn) * (2 * k) := Nat.mul_le_mul hstep1 h2logk_le
        _ = 16 * sn * k := by ring
    have hcast : ((2 ^ (bx + by_) : ℕ) : ℝ) ≤ 16 * (sn : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    have hk_log : (k : ℝ) ≤ Real.logb 2 (sn : ℝ) := hk_eq ▸ nat_log_le_logb hsn_pos
    nlinarith only [hcast, hk_log]
  have hR_bits : ((bz + 1 + a * (t_step * 4) + w * bd' : ℕ) : ℝ) ≤
      (2 + ε_gap / 2) * (u : ℝ) := by
    have hw_2a : (w : ℝ) * (2 * (a : ℝ)) ≤ (2 + ε_gap / 4) * (u : ℝ) + 2 * (a : ℝ) ^ 2 := by
      have hm_le : (m_w : ℝ) ≤ (u : ℝ) / ((a : ℝ) * (a_eff : ℝ)) + 1 := by
        rw [hm_w_eq, Nat.cast_add, Nat.cast_one]
        have hdiv : ((u / (a * a_eff) : ℕ) : ℝ) ≤ (u : ℝ) / ((a * a_eff : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self u (a * a_eff)
        simpa [Nat.cast_mul] using add_le_add_right hdiv 1
      have hw_r : (w : ℝ) * (2 * (a : ℝ)) = 2 * (a : ℝ) ^ 2 * (m_w : ℝ) := by dsimp only [w]; push_cast; ring
      rw [hw_r]
      have hstep : 2 * (a : ℝ) ^ 2 * (m_w : ℝ) ≤ 2 * ((a : ℝ) / (a_eff : ℝ)) * (u : ℝ) + 2 * (a : ℝ) ^ 2 := by
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
        have hae_ne : (a_eff : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_eff_pos.ne'
        have h1 := mul_le_mul_of_nonneg_left hm_le (show 0 ≤ 2 * (a : ℝ) ^ 2 by positivity)
        have heq : 2 * (a : ℝ) ^ 2 * ((u : ℝ) / ((a : ℝ) * (a_eff : ℝ)) + 1) =
            2 * ((a : ℝ) / (a_eff : ℝ)) * (u : ℝ) + 2 * (a : ℝ) ^ 2 := by field_simp [ha_ne, hae_ne]
        linarith only [h1, heq]
      have hratio : 2 * ((a : ℝ) / (a_eff : ℝ)) ≤ 2 + ε_gap / 4 := by
        have hae_lb : (1 - η) * (a : ℝ) ≤ (a_eff : ℝ) := by
          have : (a_eff : ℝ) = (a : ℝ) - (a_drop : ℝ) := Nat.cast_sub (by omega : a_drop ≤ a)
          linarith only [this, ha_drop_η]
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr ha_eff_pos)]
        have h1 := mul_le_mul_of_nonneg_left hae_lb (show 0 ≤ 2 + ε_gap / 4 by positivity)
        have hcoeff : 2 ≤ (2 + ε_gap / 4) * (1 - η) := by
          have h3 : (2 + ε_gap / 4) * (1 - η) = 2 + ε_gap / 4 - 2 * η - (ε_gap / 4) * η := by ring
          nlinarith only [h3, hη_le_quarter, hη_le_gap, hε_gap]
        nlinarith only [h1, hcoeff]
      nlinarith only [hstep, hratio]
    have htail_bits :
        ((bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2 : ℕ) : ℝ) ≤
          (ε_gap / 4) * (u : ℝ) := by
      have h1 : w * (Nat.log 2 (600 * a ^ 2) + 2) ≤ 3 * a ^ 2 * (2 * (Nat.log 2 a + 1) + 12) :=
        Nat.mul_le_mul hw_le_3a2 (nat_log_sq_le a (by omega))
      have hnat_tail :
          c_gap * (bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2) ≤ a ^ 3 := by
        have hsum_le : bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2 ≤
            6 * a ^ 2 * (Nat.log 2 a + 1) + 400 * a ^ 2 := by
          dsimp only [bz, t_step]; nlinarith only [h1, ha_4096]
        calc c_gap * (bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2)
            ≤ c_gap * (6 * a ^ 2 * (Nat.log 2 a + 1) + 400 * a ^ 2) := Nat.mul_le_mul_left _ hsum_le
          _ = a ^ 2 * (6 * c_gap * (Nat.log 2 a + 1) + 400 * c_gap) := by ring
          _ ≤ a ^ 2 * a := Nat.mul_le_mul_left _ (by nlinarith only [ha2', hca])
          _ = a ^ 3 := by ring
      have hcast : (c_gap : ℝ) *
          ((bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2 : ℕ) : ℝ) ≤
          (a ^ 3 : ℝ) := by exact_mod_cast hnat_tail
      have ha3_r : (a ^ 3 : ℝ) ≤ 8 * (u : ℝ) := by exact_mod_cast ha3_le_8u
      have hdiv : ((bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2 : ℕ) : ℝ) *
          (512 / ε_gap) ≤ 8 * (u : ℝ) := by nlinarith only [hcgap_ge, hcast, ha3_r]
      have hmul := mul_le_mul_of_nonneg_right hdiv hε_gap.le
      have hcancel : ((bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2 : ℕ) : ℝ) *
          (512 / ε_gap) * ε_gap =
          512 * ((bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2 : ℕ) : ℝ) := by
        field_simp [hε_gap.ne']
      linarith only [hmul, hcancel]
    have hsplit : ((bz + 1 + a * (t_step * 4) + w * bd' : ℕ) : ℝ) + 2 * (a : ℝ) ^ 2 =
        (w : ℝ) * (2 * (a : ℝ)) +
        ((bz + 1 + a * (t_step * 4) + w * (Nat.log 2 (600 * a ^ 2) + 2) + 2 * a ^ 2 : ℕ) : ℝ) := by
      dsimp only [bd']; push_cast; ring
    linarith only [hsplit, hw_2a, htail_bits]
  have h2R_le : ((2 ^ (bz + 1 + a * (t_step * 4) + w * bd') : ℕ) : ℝ) ≤
      C_u ^ (2 + ε_gap / 2) * lam_n ^ (2 + ε_gap) := by
    have h1 : ((2 ^ (bz + 1 + a * (t_step * 4) + w * bd') : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((2 + ε_gap / 2) * (u : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hR_bits
    have h2 : (2 : ℝ) ^ ((2 + ε_gap / 2) * (u : ℝ)) = ((2 : ℝ) ^ u) ^ (2 + ε_gap / 2) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h3 : ((2 : ℝ) ^ u) ^ (2 + ε_gap / 2) ≤ (C_u * lam_n) ^ (2 + ε_gap / 2) :=
      Real.rpow_le_rpow (by positivity) h2u_le_Cu (by positivity)
    rw [Real.mul_rpow hCu_pos.le (by linarith only [hlam_ge])] at h3
    have h4 : lam_n ^ (2 + ε_gap / 2) ≤ lam_n ^ (2 + ε_gap) :=
      Real.rpow_le_rpow_of_exponent_le hlam_ge (by linarith)
    exact h1.trans (h2 ▸ h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
  have h2_naddr_lt : ((2 ^ (2 * m_tor + a * (t_step * 4) + w * bd') : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    have h1 : ((2 ^ (2 * m_tor + a * (t_step * 4) + w * bd') : ℕ) : ℝ) ≤
        ((2 ^ (bx + by_) : ℕ) : ℝ) * ((2 ^ (bz + 1 + a * (t_step * 4) + w * bd') : ℕ) : ℝ) := by
      have hnat : 2 ^ (2 * m_tor + a * (t_step * 4) + w * bd') ≤
          2 ^ (bx + by_) * 2 ^ (bz + 1 + a * (t_step * 4) + w * bd') := by
        rw [← pow_add]
        have h2m : 2 * m_tor ≤ bx + bz + by_ + 1 := by rw [hm_tor_eq]; exact Nat.mul_div_le _ 2
        exact Nat.pow_le_pow_right (by decide) (by linarith only [h2m])
      exact_mod_cast hnat
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hho_mul := (div_lt_iff₀ h2n_pos).mp hho
    have hcomb : 16 * ((sn : ℝ) * Real.logb 2 (sn : ℝ)) *
        (C_u ^ (2 + ε_gap / 2) * lam_n ^ (2 + ε_gap)) < (2 : ℝ) ^ n := by
      have hmul := mul_lt_mul_of_pos_left hho_mul (show 0 < 16 * C_u ^ (2 + ε_gap / 2) by positivity)
      have hne : C_u ^ (2 + ε_gap / 2) ≠ 0 := by positivity
      have hcancel : 16 * C_u ^ (2 + ε_gap / 2) *
          (1 / (32 * C_u ^ (2 + ε_gap / 2)) * (2 : ℝ) ^ n) = (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
        field_simp [hne]; ring
      linarith only [hmul, hcancel, h2n_pos]
    have hprod := mul_le_mul h2bx_by h2R_le (Nat.cast_nonneg _) (by
      have : (0 : ℝ) ≤ Real.logb 2 (sn : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hsn_pos)
      positivity)
    rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n by rw [Nat.cast_pow, Nat.cast_ofNat]]
    exact (h1.trans hprod).trans_lt hcomb
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.cast_lt.mp h2_naddr_lt))

/-- Asymptotic Lemma 3a witness family on `Fin (2 ^ n)` for growing gaps:
whenever `1 ≤ lam n ≤ (s n)^C`, `E * (lam n)^(2 + ε_gap) = o(2^n)`, and `U n ^ 2 ≤ C_U * lam n`,
eventually there exists a family `Z` of `Fin (2 ^ n)` truth tables in `A_{s n}` with
coherence `2 * U(n)^2 * |dot f g| ≤ 2^n` and `log₂ |Z| ≥ (1 - δ) * s n * log₂(s n)`. -/
theorem exists_lemma3a_witness
    (C : ℝ) (ε_gap : ℝ) (hε_gap : 0 < ε_gap)
    (δ : ℝ) (hδ : 0 < δ)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (lam : ℕ → ℝ) (hlam_ge : ∀ n, 1 ≤ lam n) (hlam_le : ∀ n, lam n ≤ (s n : ℝ) ^ C)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) * (lam n) ^ (2 + ε_gap) / (2 : ℝ) ^ n)
      atTop (nhds 0))
    (C_U : ℝ) (hCU : 1 ≤ C_U)
    (U : ℕ → ℕ) (hU_pos : ∀ n, 1 ≤ U n) (hU_le : ∀ n, ((U n : ℝ) ^ 2) ≤ C_U * lam n) :
    ∃ n₀, ∀ n ≥ n₀,
      ∃ Z : Finset (Fin (2 ^ n) → Bool),
        Z.Nonempty ∧
        (∀ f ∈ Z, Cost (bitBank n) (s n) {f}) ∧
        (∀ f ∈ Z, ∀ g ∈ Z, f ≠ g → (2 : ℤ) * (U n : ℤ) ^ 2 * |dot univ f g| ≤ 2 ^ n) ∧
        (1 - δ) * ((s n : ℝ) * Real.logb 2 (s n)) ≤ Real.logb 2 (Z.card : ℝ) := by
  let C_pos : ℝ := max C 1
  have hCpos_ge1 : 1 ≤ C_pos := le_max_right C 1
  have hlam_Cpos : ∀ n, 1 ≤ s n → lam n ≤ (s n : ℝ) ^ C_pos := fun n hsn =>
    (hlam_le n).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hsn) (le_max_left C 1))
  let δ₁ : ℝ := min (1 / 4) (δ / 8)
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_le_quarter : δ₁ ≤ 1 / 4 := min_le_left _ _
  have hδ₁_le_eighth : δ₁ ≤ δ / 8 := min_le_right _ _
  let M : ℕ := Nat.ceil (1 / δ₁) + 4
  have hM4 : 4 ≤ M := by omega
  let η : ℝ := min (1 / 4) (ε_gap / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_gap : η ≤ ε_gap / 16 := min_le_right _ _
  let c_η : ℕ := max 256 (Nat.ceil (120 / η) + 4)
  obtain ⟨a₁, ha₁⟩ := exists_mul_log_succ_le c_η
  let c_gap : ℕ := Nat.ceil (512 / ε_gap) + 8
  obtain ⟨a₂, ha₂⟩ := exists_mul_log_succ_le (16 * c_gap)
  let a_min : ℕ := max (max 4096 (max (4 * M) (Nat.ceil (20 / η) + 4)))
    (max (max a₁ a₂) (max (1000 * c_gap) 4096))
  have hamin_4096 : 4096 ≤ a_min := le_trans (le_max_left _ _) (le_max_left _ _)
  let u_min : ℕ := a_min ^ 3
  let C_u : ℝ := max ((2 : ℝ) ^ u_min) (8 * C_U)
  let C_a3 : ℕ := Nat.ceil (8 * (C_pos + 2)) + 4
  obtain ⟨k₁, hk₁⟩ := exists_mul_pow_le_two_pow 1000000 12
  obtain ⟨k₂, hk₂⟩ := exists_mul_log_succ_le (32 * M)
  let k_Cu : ℕ := Nat.ceil (Real.logb 2 C_u + C_pos + 8) + 4
  let M_k : ℕ := max 120 (48 * M)
  let k₀ : ℕ := max (max (max 512 (8 * M)) (max (2 * k₁ + 4) k₂))
    (max (max k_Cu (M_k ^ 3 * C_a3 + 4)) (16 * C_a3 + 4))
  have h_small : ∀ᶠ n in atTop,
      (s n : ℝ) * Real.logb 2 (s n) * (lam n) ^ (2 + ε_gap) / (2 : ℝ) ^ n <
        1 / (32 * C_u ^ (2 + ε_gap / 2)) := by
    have hCu_pos : 0 < C_u := lt_of_lt_of_le (by linarith : (0 : ℝ) < 8 * C_U) (le_max_right _ _)
    exact ho.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at h_small
  obtain ⟨n_ho, hn_ho⟩ := h_small
  refine ⟨max n_ho (2 ^ k₀), fun n hn => ?_⟩
  have hn_ho' : n_ho ≤ n := le_of_max_le_left hn
  have hsn_2k : 2 ^ k₀ ≤ s n := (le_of_max_le_right hn).trans (hns n)
  have hsn_pos : 1 ≤ s n := le_trans (Nat.two_pow_pos k₀) hsn_2k
  let k : ℕ := Nat.log 2 (s n)
  have hk_ge : k₀ ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hsn_2k
  have hk_512 : 512 ≤ k := by omega
  have h2k_le_sn : 2 ^ k ≤ s n := Nat.pow_log_le_self 2 (by omega)
  have hsn_lt_2k1 : s n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (s n)
  let u : ℕ := max u_min (Nat.log 2 (2 * U n ^ 2) + 2)
  have hu_ge_min : u_min ≤ u := le_max_left _ _
  have h2U2_lt : 2 * U n ^ 2 < 2 ^ u :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _)
      (Nat.pow_le_pow_right (by decide) (by dsimp only [u]; omega))
  have h2u_le_Cu : (2 : ℝ) ^ u ≤ C_u * lam n := by
    by_cases hcase : u_min ≤ Nat.log 2 (2 * U n ^ 2) + 2
    · have hu_eq : u = Nat.log 2 (2 * U n ^ 2) + 2 := max_eq_right hcase
      rw [hu_eq, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hpow : ((2 ^ Nat.log 2 (2 * U n ^ 2) : ℕ) : ℝ) ≤ ((2 * U n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by have := hU_pos n; positivity))
      have hpow' : (2 : ℝ) ^ Nat.log 2 (2 * U n ^ 2) ≤ 2 * (U n : ℝ) ^ 2 := by
        simpa [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hpow
      have h1 : (2 : ℝ) ^ Nat.log 2 (2 * U n ^ 2) * 4 ≤ 8 * C_U * lam n := by
        have := hU_le n; nlinarith only [hpow', this]
      have h2 : 8 * C_U ≤ C_u := le_max_right _ _
      have hlam1 := hlam_ge n
      nlinarith only [h1, h2, hlam1]
    · have hu_eq : u = u_min := max_eq_left (le_of_not_ge hcase)
      rw [hu_eq]
      have h1 : (2 : ℝ) ^ u_min ≤ C_u := le_max_left _ _
      have h2 : 1 ≤ lam n := hlam_ge n
      have hpos : (0 : ℝ) ≤ C_u := le_trans (by positivity) h1
      nlinarith only [h1, h2, hpos]
  let a : ℕ := Nat.ceil ((u : ℝ) ^ (1 / 3 : ℝ))
  have ha_ge_min : a_min ≤ a := by
    have h1 : (a_min : ℝ) ≤ (u : ℝ) ^ (1 / 3 : ℝ) := by
      have hcast : (a_min : ℝ) ^ (3 : ℕ) ≤ (u : ℝ) := by exact_mod_cast hu_ge_min
      have h3 : ((a_min : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤ (u : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using hcast) (by norm_num)
      rw [← Real.rpow_mul (Nat.cast_nonneg a_min)] at h3; norm_num at h3; exact h3
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
  have ha_4096 : 4096 ≤ a := hamin_4096.trans ha_ge_min
  have ha_pos : 0 < a := by omega
  have hu_le_a3 : u ≤ a ^ 3 := by
    have h2 : ((u : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (a : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 3
    have h3 : ((u : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (u : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg u)]; norm_num
    rw [h3] at h2; exact_mod_cast h2
  have ha_sub_cube_le : (a - 1) ^ 3 ≤ u := by
    by_cases hgt : a_min < a
    · have hlt : ((a - 1 : ℕ) : ℝ) < (u : ℝ) ^ (1 / 3 : ℝ) := by
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ (u : ℝ) ^ (1 / 3 : ℝ) by positivity)
        have hsub : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]; ring
        linarith only [hceil, hsub]
      have h2 : ((a - 1 : ℕ) : ℝ) ^ (3 : ℕ) ≤ ((u : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 3
      have h3 : ((u : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (u : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg u)]; norm_num
      rw [h3] at h2; exact_mod_cast h2
    · rw [le_antisymm (le_of_not_gt hgt) ha_ge_min]
      exact (Nat.pow_le_pow_left (Nat.sub_le _ _) 3).trans hu_ge_min
  have ha3_le_8u : a ^ 3 ≤ 8 * u := by
    calc a ^ 3 ≤ (2 * (a - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (a - 1) ^ 3 := by ring
      _ ≤ 8 * u := Nat.mul_le_mul_left 8 ha_sub_cube_le
  have hCu_pos : 0 < C_u := lt_of_lt_of_le (by linarith : (0 : ℝ) < 8 * C_U) (le_max_right _ _)
  have hu_le_k : (u : ℝ) ≤ (C_pos + 2) * (k : ℝ) := by
    have h1 : (2 : ℝ) ^ u ≤ C_u * (s n : ℝ) ^ C_pos :=
      h2u_le_Cu.trans (mul_le_mul_of_nonneg_left (hlam_Cpos n hsn_pos) hCu_pos.le)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [Real.logb_pow, hlog2_1, mul_one,
      Real.logb_mul hCu_pos.ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (Nat.cast_pos.mpr hsn_pos)] at hlog
    have hlog_sn : Real.logb 2 (s n : ℝ) ≤ (k : ℝ) + 1 := logb_le_nat_log_add_one hsn_pos
    have hCu_k : Real.logb 2 C_u + C_pos ≤ (k : ℝ) := by
      have h1 : Real.logb 2 C_u + C_pos + 8 ≤ (Nat.ceil (Real.logb 2 C_u + C_pos + 8) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.logb 2 C_u + C_pos + 8) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.logb 2 C_u + C_pos + 8) ≤ k)
      linarith only [h1, h2]
    nlinarith only [hlog, hlog_sn, hCu_k, hCpos_ge1]
  have ha3_le_Cak : a ^ 3 ≤ C_a3 * k := by
    have h1 : (8 * (C_pos + 2) : ℝ) ≤ (C_a3 : ℝ) := by
      have hcl : 8 * (C_pos + 2) ≤ (Nat.ceil (8 * (C_pos + 2)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (8 * (C_pos + 2)) : ℝ) ≤ (C_a3 : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (8 * (C_pos + 2)) ≤ C_a3)
      linarith only [hcl, hle]
    have h2 : (a ^ 3 : ℝ) ≤ (C_a3 : ℝ) * (k : ℝ) := by
      have h3 : (a ^ 3 : ℝ) ≤ 8 * (u : ℝ) := by exact_mod_cast ha3_le_8u
      nlinarith only [h3, hu_le_k, h1]
    exact_mod_cast h2
  have hMk_a_le_k : M_k * a ≤ k := by
    have hcube : (M_k * a) ^ 3 ≤ k ^ 3 := by
      have hk_big : M_k ^ 3 * C_a3 ≤ k ^ 2 := by
        have h1 : M_k ^ 3 * C_a3 ≤ k := by omega
        nlinarith only [h1, hk_512]
      calc (M_k * a) ^ 3 = M_k ^ 3 * a ^ 3 := mul_pow M_k a 3
        _ ≤ M_k ^ 3 * (C_a3 * k) := Nat.mul_le_mul_left _ ha3_le_Cak
        _ = (M_k ^ 3 * C_a3) * k := by ring
        _ ≤ k ^ 2 * k := Nat.mul_le_mul_right k hk_big
        _ = k ^ 3 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hcube
  have ha_le_k : a ≤ k := by
    have : 120 * a ≤ k := (Nat.mul_le_mul_right a (le_max_left 120 _)).trans hMk_a_le_k
    omega
  have hlog_a : 256 * (Nat.log 2 a + 1) ≤ a :=
    (Nat.mul_le_mul_right _ (le_max_left 256 _)).trans (ha₁ a (by
      have : a₁ ≤ a_min := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact this.trans ha_ge_min))
  let δ_w : ℝ := ((2 ^ a : ℕ) : ℝ)⁻¹
  have hδw_pos : 0 < δ_w := by positivity
  have hδw_le1 : δ_w ≤ 1 := by
    dsimp only [δ_w]; rw [inv_le_one₀ (by positivity)]; exact_mod_cast Nat.one_le_two_pow
  let a_drop : ℕ := 59 * (Nat.log 2 a + 1) + 5
  have ha_drop_η : (a_drop : ℝ) ≤ η * (a : ℝ) := by
    have ha1' : c_η * (Nat.log 2 a + 1) ≤ a := ha₁ a (by
      have : a₁ ≤ a_min := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact this.trans ha_ge_min)
    have hc_η_ge : 120 / η ≤ (c_η : ℝ) := by
      have h1 : 120 / η ≤ (Nat.ceil (120 / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (120 / η) : ℝ) ≤ (c_η : ℝ) := by
        exact_mod_cast (le_trans (by omega : Nat.ceil (120 / η) ≤ Nat.ceil (120 / η) + 4)
          (le_max_right 256 _))
      linarith only [h1, h2]
    have hlog_part : (59 * ((Nat.log 2 a + 1 : ℕ) : ℝ)) ≤ (η / 2) * (a : ℝ) := by
      have h1 : (120 / η) * ((Nat.log 2 a + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        have hcast : (c_η : ℝ) * ((Nat.log 2 a + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1'
        nlinarith only [hc_η_ge, hcast]
      have h2 := mul_le_mul_of_nonneg_left h1 hη_pos.le
      have hcancel : η * (120 / η * ((Nat.log 2 a + 1 : ℕ) : ℝ)) =
          120 * ((Nat.log 2 a + 1 : ℕ) : ℝ) := by field_simp [hη_pos.ne']
      linarith only [h2, hcancel]
    have hconst_part : (5 : ℝ) ≤ (η / 2) * (a : ℝ) := by
      have h1 : 20 / η ≤ (a : ℝ) := by
        have hc : 20 / η ≤ (Nat.ceil (20 / η) : ℝ) := Nat.le_ceil _
        have hle : Nat.ceil (20 / η) ≤ a := by
          have : Nat.ceil (20 / η) + 4 ≤ a_min :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
          omega
        exact hc.trans (Nat.cast_le.mpr hle)
      have h2 := (div_le_iff₀ hη_pos).mp h1
      linarith only [h2]
    have hcast : (a_drop : ℝ) = 59 * ((Nat.log 2 a + 1 : ℕ) : ℝ) + 5 := by
      dsimp only [a_drop]; push_cast; ring
    linarith only [hcast, hlog_part, hconst_part]
  have ha_drop_le_quarter : 4 * a_drop ≤ a := by
    have : (a_drop : ℝ) ≤ (1 / 4 : ℝ) * (a : ℝ) :=
      ha_drop_η.trans (mul_le_mul_of_nonneg_right hη_le_quarter (Nat.cast_nonneg a))
    have : ((4 * a_drop : ℕ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let a_eff : ℕ := a - a_drop
  have ha_eff_pos : 0 < a_eff := by omega
  let m_w : ℕ := u / (a * a_eff) + 1
  let w : ℕ := a * m_w
  have hw_pos : 0 < w := Nat.mul_pos ha_pos (Nat.succ_pos _)
  have hw_a_eff_ge : u ≤ w * a_eff := by
    have h1 : u < (a * a_eff) * m_w := Nat.lt_mul_div_succ u (Nat.mul_pos ha_pos ha_eff_pos)
    have h2 : (a * a_eff) * m_w = w * a_eff := by dsimp only [w]; ring
    omega
  have hw_le_3a2 : w ≤ 3 * a ^ 2 := by
    have hdiv : u / (a * a_eff) ≤ 2 * a := by
      rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha_pos ha_eff_pos)]
      have : a ^ 3 ≤ (a * a_eff) * (2 * a) := by
        calc a ^ 3 = a ^ 2 * a := by ring
          _ ≤ a ^ 2 * (2 * a_eff) := Nat.mul_le_mul_left _ (by omega)
          _ = (a * a_eff) * (2 * a) := by ring
      omega
    calc w = a * (u / (a * a_eff) + 1) := rfl
      _ ≤ a * (2 * a + 1) := Nat.mul_le_mul_left a (by omega)
      _ ≤ 3 * a ^ 2 := by nlinarith only [ha_4096]
  let b : ℕ := 1024 * a ^ 3
  let u_G : ℕ := 16 * a
  let G : ℕ := 2 ^ u_G
  let u_L : ℕ := 4 * a + 4 * (Nat.log 2 k + 1)
  let L : ℕ := 2 ^ u_L
  let hdrop : ℕ := 24 * a + 8 * (Nat.log 2 k + 1)
  let h : ℕ := k - hdrop
  let ρ : ℕ := (s n - s n / k) / (G * L)
  let d : ℕ := (G * L + a - 1) / a
  let bx : ℕ := Nat.log 2 (2 * (2 ^ a) ^ 2 * (G * ρ + 1)) + 1
  let bz : ℕ := 24 * a
  let by_ : ℕ := 5 * (Nat.log 2 k + 1)
  let m_tor : ℕ := (bx + bz + by_ + 1) / 2
  let bp : ℕ := 2 * m_tor - (bx + bz + by_)
  let t_step : ℕ := 75 * a
  let bd' : ℕ := 2 * a + Nat.log 2 (600 * a ^ 2) + 2
  have hG_pos : 0 < G := Nat.two_pow_pos u_G
  have hL_pos : 0 < L := Nat.two_pow_pos u_L
  have hGL_pos : 0 < G * L := Nat.mul_pos hG_pos hL_pos
  have hdrop_le : M * hdrop ≤ k := by
    have h1 : 48 * M * a ≤ k := (Nat.mul_le_mul_right a (le_max_right 120 _)).trans hMk_a_le_k
    have h2 : 32 * M * (Nat.log 2 k + 1) ≤ k := hk₂ k (by omega)
    dsimp only [hdrop]; nlinarith only [h1, h2]
  have hb_le_G : b ≤ G := by
    have h1 : a ≤ 2 ^ a := (Nat.lt_two_pow_self).le
    have h2 : a ^ 3 ≤ 2 ^ (3 * a) := by rw [mul_comm 3, pow_mul]; exact Nat.pow_le_pow_left h1 3
    calc b = 2 ^ 10 * a ^ 3 := by dsimp only [b]; norm_num
      _ ≤ 2 ^ 10 * 2 ^ (3 * a) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (10 + 3 * a) := (pow_add 2 10 (3 * a)).symm
      _ ≤ 2 ^ (16 * a) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd_cell : G * L ≤ a * d := by
    dsimp only [d]
    have hdiv := Nat.div_add_mod (G * L + a - 1) a
    have hmod := Nat.mod_lt (G * L + a - 1) ha_pos
    omega
  have hd_ub : d ≤ G * L / a + 1 := by
    dsimp only [d]
    calc (G * L + a - 1) / a ≤ (G * L + a) / a := Nat.div_le_div_right (by omega)
      _ = G * L / a + 1 := Nat.add_div_right (G * L) ha_pos
  have hexp_dom : 2 ^ (30 * a) * (1000000 * k ^ 12) ≤ s n := by
    have hk_half : k₁ ≤ k / 2 := by omega
    have h30a' : 30 * a + 24 ≤ k / 2 := by
      have : 120 * a ≤ k := (Nat.mul_le_mul_right a (le_max_left 120 _)).trans hMk_a_le_k
      omega
    have hpoly' : 1000000 * k ^ 12 ≤ 2 ^ 20 * 2 ^ (k / 2) := by
      calc 1000000 * k ^ 12 ≤ 1000000 * (3 * (k / 2)) ^ 12 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 12)
        _ = 3 ^ 12 * (1000000 * (k / 2) ^ 12) := by rw [mul_pow]; ring
        _ ≤ 2 ^ 20 * 2 ^ (k / 2) := Nat.mul_le_mul (by decide) (hk₁ (k / 2) hk_half)
    calc 2 ^ (30 * a) * (1000000 * k ^ 12)
        ≤ 2 ^ (30 * a) * (2 ^ 20 * 2 ^ (k / 2)) := Nat.mul_le_mul_left _ hpoly'
      _ = 2 ^ (30 * a + 20 + k / 2) := by rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ s n := h2k_le_sn
  have h2logk_le : 2 ^ (Nat.log 2 k + 1) ≤ 2 * k := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hGL_le : G * L ≤ 2 ^ (20 * a) * (16 * k ^ 4) := by
    have hL_le : L ≤ 2 ^ (4 * a) * (16 * k ^ 4) := by
      have hpow4 : 2 ^ (4 * (Nat.log 2 k + 1)) = (2 ^ (Nat.log 2 k + 1)) ^ 4 := by
        rw [mul_comm, pow_mul]
      dsimp only [L, u_L]; rw [pow_add, hpow4]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h2logk_le 4).trans_eq (by ring : (2 * k) ^ 4 = 16 * k ^ 4))
    calc G * L ≤ 2 ^ (16 * a) * (2 ^ (4 * a) * (16 * k ^ 4)) := Nat.mul_le_mul_left _ hL_le
      _ = 2 ^ (20 * a) * (16 * k ^ 4) := by rw [← mul_assoc, ← pow_add, show 16 * a + 4 * a = 20 * a by omega]
  have hGL_tiny : G * L * (1000 * k ^ 2) ≤ s n := by
    calc G * L * (1000 * k ^ 2) ≤ 2 ^ (20 * a) * (16 * k ^ 4) * (1000 * k ^ 2) :=
        Nat.mul_le_mul_right _ hGL_le
      _ = 2 ^ (20 * a) * (16000 * k ^ 6) := by ring
      _ ≤ 2 ^ (30 * a) * (1000000 * k ^ 12) := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) ?_
          have : k ^ 6 ≤ k ^ 12 := Nat.pow_le_pow_right (by omega) (by decide)
          nlinarith only [this]
      _ ≤ s n := hexp_dom
  have hρ_pos : 1 ≤ ρ := by
    dsimp only [ρ]
    apply Nat.div_pos _ hGL_pos
    have h1 : s n / k ≤ s n / 2 := Nat.div_le_div_left (by omega) (by decide)
    have h2 : G * L * 2 ≤ s n := (Nat.mul_le_mul_left (G * L) (by nlinarith only [hk_512])).trans hGL_tiny
    omega
  have hGrho_le : G * ρ * L ≤ s n - s n / k := by
    calc G * ρ * L = ρ * (G * L) := by ring
      _ ≤ s n - s n / k := Nat.div_mul_le_self _ _
  have h2bx_ub : 2 ^ bx ≤ 4 * 2 ^ (2 * a) * (G * ρ + 1) := by
    have hle := Nat.pow_log_le_self 2 (show 2 * (2 ^ a) ^ 2 * (G * ρ + 1) ≠ 0 by positivity)
    have hsq : (2 ^ a) ^ 2 = 2 ^ (2 * a) := by rw [← pow_mul, mul_comm]
    calc 2 ^ bx = 2 * 2 ^ Nat.log 2 (2 * (2 ^ a) ^ 2 * (G * ρ + 1)) := by dsimp only [bx]; rw [pow_succ']
      _ ≤ 2 * (2 * (2 ^ a) ^ 2 * (G * ρ + 1)) := Nat.mul_le_mul_left 2 hle
      _ = 4 * 2 ^ (2 * a) * (G * ρ + 1) := by rw [hsq]; ring
  have hbx_le : bx ≤ k + 4 := by
    have hL_ge : 2 ^ (4 * a) * k ^ 4 ≤ L := by
      have hpow4 : 2 ^ (4 * (Nat.log 2 k + 1)) = (2 ^ (Nat.log 2 k + 1)) ^ 4 := by
        rw [mul_comm, pow_mul]
      dsimp only [L, u_L]; rw [pow_add, hpow4]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le 4)
    have h1 : 4 * 2 ^ (2 * a) * (G * ρ + 1) ≤ 8 * s n := by
      have hGr_pos : 1 ≤ G * ρ := Nat.mul_pos hG_pos hρ_pos
      have h2aL : 2 ^ (2 * a) ≤ L :=
        (Nat.pow_le_pow_right (by decide) (by omega : 2 * a ≤ 4 * a)).trans
          (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hL_ge)
      calc 4 * 2 ^ (2 * a) * (G * ρ + 1)
          ≤ 4 * L * (2 * (G * ρ)) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2aL) (by omega)
        _ = 8 * (G * ρ * L) := by ring
        _ ≤ 8 * s n := Nat.mul_le_mul_left 8 (hGrho_le.trans (Nat.sub_le _ _))
    have h2 : 2 ^ bx < 2 ^ (k + 4) := by
      calc 2 ^ bx ≤ 8 * s n := h2bx_ub.trans h1
        _ < 8 * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hsn_lt_2k1 (by decide)
        _ = 2 ^ (k + 4) := by rw [show k + 4 = (k + 1) + 3 by omega, pow_add]; ring
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2)
  -- Check `n_addr ≤ n`
  have hn_addr : 2 * m_tor + a * (t_step * 4) + w * bd' ≤ n := by
    have ha2' : 16 * c_gap * (Nat.log 2 a + 1) ≤ a := ha₂ a (by
      have : a₂ ≤ a_min := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact this.trans ha_ge_min)
    have hca : 1000 * c_gap ≤ a :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans ha_ge_min
    have hcgap_ge : 512 / ε_gap ≤ (c_gap : ℝ) := by
      have hc : 512 / ε_gap ≤ (Nat.ceil (512 / ε_gap) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (512 / ε_gap) : ℝ) ≤ (c_gap : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (512 / ε_gap) ≤ c_gap)
      linarith only [hc, hle]
    exact lemma3a_naddr_ok hε_gap hη_le_quarter hη_le_gap hCu_pos (hlam_ge n)
      ha_4096 hk_512 hsn_pos rfl ha3_le_8u h2u_le_Cu ha_drop_η ha_drop_le_quarter rfl
      hw_le_3a2 ha2' hca hcgap_ge hρ_pos hGrho_le h2bx_ub rfl (hn_ho n hn_ho')
  -- Assemble `Lemma3aBudget` from the modular helpers!
  have hsc := lemma3a_shift_corr_ok ha_4096 (hU_pos n) h2U2_lt hw_le_3a2 (by omega) hw_a_eff_ge
  let B3a : Lemma3aBudget w a t_step m_tor bx bz by_ bp bd' b G L ρ h d u_G u_L (U n) n (2 ^ a) a δ_w :=
    { hr := ha_pos
      hdvd := dvd_mul_right a m_w
      hL := hL_pos
      hG := hG_pos
      hbG := hb_le_G
      hU := hU_pos n
      hm := by dsimp only [m_tor, bp]; omega
      hn := hn_addr
      hGcode := le_rfl
      hLcode := le_rfl
      hδ0 := hδw_pos.le
      hδ1 := hδw_le1
      hq_win := Nat.one_le_two_pow
      hq_win_δ := le_rfl
      hwin_X := (Nat.lt_pow_succ_log_self (by decide) _).le
      ha_sched := ha_pos
      hd_cell := hd_cell
      hgrp_union := lemma3a_group_union_ok ha_4096 hw_pos hw_le_3a2 hlog_a
      hslot_union := lemma3a_slot_union_ok ha_4096 hk_512 hw_le_3a2 (Nat.sub_le k hdrop) hd_ub
      ht_exp := hsc.1
      hshift_union := hsc.2.1
      hcorr := hsc.2.2 }
  obtain ⟨Z, hZ_card, hZ_cost, hZ_coh⟩ := lemma3a_charged_witness B3a
  have hhdrop_le_k : hdrop ≤ k := by nlinarith only [hdrop_le, hM4]
  have hcost_le : lemma3aCost w a t_step m_tor bx bz by_ bd' b G L ρ h u_G u_L ≤ s n :=
    lemma3a_cost_ok ha_4096 hk_512 ha_le_k hw_le_3a2 hlog_a h2k_le_sn hexp_dom
      hhdrop_le_k hρ_pos hGrho_le h2bx_ub hbx_le rfl
  have hZ_ne : Z.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, card_empty, zero_mul] at hZ_card
    exact absurd hZ_card (not_le_of_gt (Nat.two_pow_pos _))
  have hM_ge : 1 / δ₁ ≤ (M : ℝ) := by
    have h1 : 1 / δ₁ ≤ (Nat.ceil (1 / δ₁) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / δ₁) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / δ₁) ≤ M)
    linarith only [h1, h2]
  have h2a_le_G : 2 * a ≤ G := by
    have ha3 : a ≤ a ^ 3 := le_self_pow₀ (by omega) (by decide)
    exact (by dsimp only [b]; omega : 2 * a ≤ b).trans hb_le_G
  have hlog_Z : (1 - δ) * ((s n : ℝ) * Real.logb 2 (s n)) ≤ Real.logb 2 (Z.card : ℝ) :=
    lemma3a_entropy_ok hδ₁_pos hδ₁_le_quarter hδ₁_le_eighth hM4 hM_ge ha_4096
      ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans ha_ge_min)
      hk_512 (by omega) rfl hsn_pos hG_pos hL_pos hρ_pos h2a_le_G
      (by rw [show k - h = hdrop from Nat.sub_sub_self hhdrop_le_k]; exact hdrop_le)
      (Nat.sub_le k hdrop) hGL_tiny rfl hd_ub hZ_card
  exact ⟨Z, hZ_ne, fun f hf => (hZ_cost f hf).mono Set.Subset.rfl hcost_le Set.Subset.rfl,
    hZ_coh, hlog_Z⟩

/-! ## Section 6: Full Theorem 1 for Growing Gaps (`ReadOnceNBP` and `DNNF`) -/

/-- Exact quotient `N / (N / K) = K` when `1 ≤ K` and `2 * K ^ 2 ≤ N`. -/
private theorem div_div_eq_self_g {N K : ℕ} (hK : 1 ≤ K) (hN : 2 * K ^ 2 ≤ N) :
    N / (N / K) = K := by
  let B := N / K
  have hBge : 2 * K ≤ B := by
    rw [Nat.le_div_iff_mul_le hK]
    have : 2 * K * K = 2 * K ^ 2 := by ring
    omega
  have hBpos : 0 < B := by omega
  have hlo : K ≤ N / B := by
    rw [Nat.le_div_iff_mul_le hBpos, mul_comm]
    exact Nat.div_mul_le_self N K
  have hhi : N / B < K + 1 := by
    rw [Nat.div_lt_iff_lt_mul hBpos]
    have hlt : N < K * (B + 1) := by
      have := Nat.lt_mul_div_succ N hK
      simpa [B, mul_comm] using this
    have hKB : K * (B + 1) ≤ (K + 1) * B := by
      have : K ≤ B := by omega
      nlinarith only [this]
    exact lt_of_lt_of_le hlt hKB
  dsimp only [B] at hlo hhi
  omega

/-- Strict upper bound `N < (K + 1) * (N / K)` when `1 ≤ K` and `4 * K ^ 2 ≤ N`. -/
private theorem lt_succ_mul_div_g {N K : ℕ} (hK : 1 ≤ K) (hN : 4 * K ^ 2 ≤ N) :
    N < (K + 1) * (N / K) := by
  have hlt : N < K * (N / K + 1) := by
    have := Nat.lt_mul_div_succ N hK
    simpa [mul_comm] using this
  have hKB : K ≤ N / K := by
    rw [Nat.le_div_iff_mul_le hK]
    nlinarith only [hN]
  nlinarith only [hlt, hKB]

/-- Growing-gap upper bound on `Real.logb 2 |A_{⌊lam n * s n⌋}|` for `bitBank n`
when `1 ≤ lam n ≤ (s n)^C` and `n ≤ s n`. -/
private theorem logb_allowed_le_bitBank_growing
    (C : ℝ) (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (lam : ℕ → ℝ) (hlam_ge : ∀ n, 1 ≤ lam n) (hlam_le : ∀ n, lam n ≤ (s n : ℝ) ^ C) :
    ∃ n₁, ∀ n ≥ n₁,
      let a := ⌊lam n * (s n : ℝ)⌋₊
      Real.logb 2 (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) ≤
        (max C 1 + 3) * lam n * ((s n : ℝ) * Real.logb 2 (s n)) := by
  let C_pos : ℝ := max C 1
  have hCpos_ge1 : 1 ≤ C_pos := le_max_right C 1
  let n₁ : ℕ := max (2 ^ 16) (Nat.ceil (C_pos + 1) + 2)
  refine ⟨n₁, fun n hn => ?_⟩
  intro a
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_216 : 2 ^ 16 ≤ s n := (le_max_left _ _).trans (hn.trans hsn_ge_n)
  have hsn_2 : 2 ≤ s n := by omega
  have hsn_pos : 1 ≤ s n := by omega
  have hsn_Cpos : C_pos + 1 ≤ (s n : ℝ) := by
    have h1 : C_pos + 1 ≤ (Nat.ceil (C_pos + 1) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C_pos + 1) : ℝ) ≤ (s n : ℝ) := by
      have : Nat.ceil (C_pos + 1) ≤ n₁ := by
        have := le_max_right (2 ^ 16) (Nat.ceil (C_pos + 1) + 2)
        omega
      exact_mod_cast (this.trans (hn.trans hsn_ge_n))
    linarith only [h1, h2]
  have hlog_ge16 : (16 : ℝ) ≤ Real.logb 2 (s n : ℝ) := by
    have hlog : 16 ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hsn_216
    exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb hsn_pos)
  have hlam_Cpos : lam n ≤ (s n : ℝ) ^ C_pos :=
    (hlam_le n).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hsn_pos) (le_max_left C 1))
  have hcard_pos : 1 ≤ Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} := by
    refine Fintype.card_pos_iff.mpr ⟨⟨fun _ => false, ?_⟩⟩
    exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
  have hpos : (0 : ℝ) < (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) :=
    Nat.cast_pos.mpr hcard_pos
  have hcnt_r : (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) ≤
      3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ a * ((n + 2 + a : ℕ) : ℝ) ^ (a + 1) := by
    exact_mod_cast circuit_count_bitBank_le n a
  have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hcnt_r
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog3 : Real.logb 2 3 ≤ 2 := by
    have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h34
    simpa [Real.logb_pow, hlog2_1] using this
  have hlog9 : Real.logb 2 9 ≤ 4 := by
    have h916 : (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h916
    simpa [Real.logb_pow, hlog2_1] using this
  have ha_le : (a : ℝ) ≤ lam n * (s n : ℝ) :=
    Nat.floor_le (by have := hlam_ge n; positivity)
  have harg_pos : (0 : ℝ) < ((n + 2 + a : ℕ) : ℝ) := by positivity
  have harg_le : ((n + 2 + a : ℕ) : ℝ) ≤ 3 * (s n : ℝ) ^ (C_pos + 1) := by
    have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
    have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
    have hlam1 : 1 ≤ lam n := hlam_ge n
    have h1 : ((n + 2 + a : ℕ) : ℝ) ≤ 3 * (lam n * (s n : ℝ)) := by
      push_cast; nlinarith only [hn_r, h2_r, ha_le, hlam1]
    have h2 : lam n * (s n : ℝ) ≤ (s n : ℝ) ^ (C_pos + 1) := by
      rw [Real.rpow_add (by exact_mod_cast (by omega : 0 < s n)), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hlam_Cpos (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hlog_arg : Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
      2 + (C_pos + 1) * Real.logb 2 (s n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h1
    linarith only [h1, hlog3]
  have hrhs_expand : Real.logb 2
      (3 * (3 : ℝ) ^ (n + 2) * (9 : ℝ) ^ a * ((n + 2 + a : ℕ) : ℝ) ^ (a + 1)) =
      Real.logb 2 3 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 +
        (a : ℝ) * Real.logb 2 9 +
        ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow]
  rw [hrhs_expand] at hlog_le
  have hlin1 : Real.logb 2 3 + ((n + 2 : ℕ) : ℝ) * Real.logb 2 3 +
      (a : ℝ) * Real.logb 2 9 + ((a + 1 : ℕ) : ℝ) * Real.logb 2 ((n + 2 + a : ℕ) : ℝ) ≤
      (8 + 2 * (n : ℝ) + 6 * (a : ℝ)) +
        ((a : ℝ) + 1) * ((C_pos + 1) * Real.logb 2 (s n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg (α := ℝ) (n + 2))
    have h2 := mul_le_mul_of_nonneg_left hlog9 (Nat.cast_nonneg (α := ℝ) a)
    have h3 := mul_le_mul_of_nonneg_left hlog_arg (Nat.cast_nonneg (α := ℝ) (a + 1))
    push_cast at h1 h3 ⊢
    linarith only [hlog3, h1, h2, h3]
  have hpart1 : 8 + 2 * (n : ℝ) + 6 * (a : ℝ) ≤
      lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
    have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
    have h2_r : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
    have hlam1 : 1 ≤ lam n := hlam_ge n
    have h1 : 8 + 2 * (n : ℝ) + 6 * (a : ℝ) ≤ 16 * (lam n * (s n : ℝ)) := by
      nlinarith only [hn_r, h2_r, ha_le, hlam1]
    have h2 : 16 * (lam n * (s n : ℝ)) ≤ (lam n * (s n : ℝ)) * Real.logb 2 (s n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlog_ge16 (show 0 ≤ lam n * (s n : ℝ) by nlinarith only [hlam1, h2_r])
      linarith only [hmul]
    linarith only [h1, h2]
  have hpart2 : ((a : ℝ) + 1) * ((C_pos + 1) * Real.logb 2 (s n : ℝ)) ≤
      (C_pos + 2) * lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
    have hlam1 : 1 ≤ lam n := hlam_ge n
    have hlog_nn : 0 ≤ Real.logb 2 (s n : ℝ) := by linarith only [hlog_ge16]
    have ht1 : (a : ℝ) * ((C_pos + 1) * Real.logb 2 (s n : ℝ)) ≤
        (C_pos + 1) * lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right ha_le (show 0 ≤ (C_pos + 1) * Real.logb 2 (s n : ℝ) by positivity)
      linarith only [this]
    have ht2 : (C_pos + 1) * Real.logb 2 (s n : ℝ) ≤
        lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
      have h1 : C_pos + 1 ≤ lam n * (s n : ℝ) := by nlinarith only [hsn_Cpos, hlam1]
      have := mul_le_mul_of_nonneg_right h1 hlog_nn
      linarith only [this]
    linarith only [ht1, ht2]
  have htot : Real.logb 2 (Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a {f}} : ℝ) ≤
      (C_pos + 3) * lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) :=
    hlog_le.trans (hlin1.trans (by linarith only [hpart1, hpart2]))
  simpa only [C_pos] using htot

/-- Shared finite block-decomposition parameters for growing-gap Theorem 1 (`ReadOnceNBP` and `DNNF`). -/
private lemma growing_gap_block_params
    {K_allow δ ε_gap lam_n E C_K : ℝ} {H n U_val allow_card : ℕ}
    (hK_allow : 4 ≤ K_allow) (hδ : 0 < δ) (hε_gap : 0 < ε_gap)
    (hlam : 1 ≤ lam_n) (hE2 : 2 ≤ E) (hH : 4 ≤ H)
    (hCK : C_K = 16 * K_allow / δ + 17)
    (hU_ge : Real.sqrt (32 * (H : ℝ) ^ 2 * ((Nat.ceil (16 * K_allow * lam_n / δ) + 16 : ℕ) : ℝ) + 1) ≤ (U_val : ℝ))
    (hallow_pos : 1 ≤ allow_card)
    (hlog_allow : Real.logb 2 (allow_card : ℝ) ≤ K_allow * lam_n * E)
    (hho : E * lam_n ^ (2 + ε_gap) / (2 : ℝ) ^ n <
      1 / max (8 * C_K ^ 2) (4 * (K_allow + 2) * C_K)) :
    let K_n : ℕ := Nat.ceil (16 * K_allow * lam_n / δ) + 16
    let B : ℕ := 2 ^ n / K_n
    let q : ℕ := 2 * H * (K_n + 1)
    let O : ℕ := Nat.ceil ((K_allow + 1) * lam_n * E) + 1
    (16 ≤ K_n) ∧
    ((K_n : ℝ) ≤ C_K * lam_n) ∧
    (4 * K_n ^ 2 ≤ 2 ^ n) ∧
    (1 ≤ B) ∧
    (2 ^ n / B = K_n) ∧
    (O ≤ B) ∧
    (3 * B + O < 2 ^ n) ∧
    (q ^ 2 * (3 * B + O) ≤ U_val ^ 2 * 2 ^ n) ∧
    (2 * H * 2 ^ n < q * B) ∧
    (allow_card < 2 ^ (O + 1)) := by
  intro K_n B q O
  have hK_16 : 16 ≤ K_n := by omega
  have hK_pos : 0 < K_n := by omega
  have hCK_pos : 0 < C_K := by rw [hCK]; positivity
  have hKn_le : (K_n : ℝ) ≤ C_K * lam_n := by
    have hceil : (Nat.ceil (16 * K_allow * lam_n / δ) : ℝ) < 16 * K_allow * lam_n / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (K_n : ℝ) < (16 * K_allow / δ) * lam_n + 17 := by
      dsimp only [K_n]; rw [Nat.cast_add, Nat.cast_ofNat]
      have : 16 * K_allow * lam_n / δ = (16 * K_allow / δ) * lam_n := by ring
      linarith only [hceil, this]
    rw [hCK]; nlinarith only [h1, hlam]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let C_small : ℝ := max (8 * C_K ^ 2) (4 * (K_allow + 2) * C_K)
  have hCsmall_pos : 0 < C_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hho_mul : C_small * (E * lam_n ^ (2 + ε_gap)) < (2 : ℝ) ^ n := by
    have h1 := (div_lt_iff₀ h2n_pos).mp hho
    have h2 := mul_lt_mul_of_pos_left h1 hCsmall_pos
    have hne : C_small ≠ 0 := hCsmall_pos.ne'
    have hcancel : C_small * (1 / C_small * (2 : ℝ) ^ n) = (2 : ℝ) ^ n := by field_simp [hne]
    linarith only [h2, hcancel]
  have hlam2_le : lam_n ^ 2 ≤ lam_n ^ (2 + ε_gap) := by
    rw [← Real.rpow_natCast lam_n 2]
    exact Real.rpow_le_rpow_of_exponent_le hlam (by norm_num; linarith)
  have h4K2 : 4 * K_n ^ 2 ≤ 2 ^ n := by
    have h1 : (4 * K_n ^ 2 : ℝ) ≤ 4 * (C_K * lam_n) ^ 2 := by
      have : (K_n : ℝ) ^ 2 ≤ (C_K * lam_n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hKn_le 2
      linarith only [this]
    have h2 : 4 * (C_K * lam_n) ^ 2 ≤ (8 * C_K ^ 2) * (E * lam_n ^ (2 + ε_gap)) := by
      have hE : 2 * lam_n ^ 2 ≤ E * lam_n ^ (2 + ε_gap) := by nlinarith only [hE2, hlam2_le, hlam]
      have hpos : 0 ≤ C_K ^ 2 := by positivity
      nlinarith only [hE, hpos]
    have h3 : (8 * C_K ^ 2) * (E * lam_n ^ (2 + ε_gap)) ≤ C_small * (E * lam_n ^ (2 + ε_gap)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hreal : ((4 * K_n ^ 2 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
      linarith only [h1, h2, h3, hho_mul]
    exact (Nat.cast_lt.mp hreal).le
  have hB_pos : 1 ≤ B := by
    dsimp only [B]; rw [Nat.le_div_iff_mul_le hK_pos]; nlinarith only [h4K2, hK_16]
  have hNB_eq : 2 ^ n / B = K_n := div_div_eq_self_g hK_pos (by omega)
  have hO_le_B : O ≤ B := by
    dsimp only [B]; rw [Nat.le_div_iff_mul_le hK_pos]
    have hO_r : (O : ℝ) ≤ (K_allow + 1) * lam_n * E + 2 := by
      have hceil : (Nat.ceil ((K_allow + 1) * lam_n * E) : ℝ) < (K_allow + 1) * lam_n * E + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      dsimp only [O]; rw [Nat.cast_add, Nat.cast_one]; linarith only [hceil]
    have hO2 : (O : ℝ) ≤ (K_allow + 2) * lam_n * E := by
      have : 2 ≤ lam_n * E := by nlinarith only [hlam, hE2]
      linarith only [hO_r, this]
    have hprod : (O : ℝ) * (K_n : ℝ) ≤ ((K_allow + 2) * C_K) * (E * lam_n ^ 2) := by
      have h1 := mul_le_mul hO2 hKn_le (Nat.cast_nonneg _) (by positivity)
      linarith only [h1]
    have h2 : ((K_allow + 2) * C_K) * (E * lam_n ^ 2) ≤ C_small * (E * lam_n ^ (2 + ε_gap)) := by
      have hle1 : (K_allow + 2) * C_K ≤ C_small :=
        (by nlinarith only [hK_allow, hCK_pos] : (K_allow + 2) * C_K ≤ 4 * (K_allow + 2) * C_K).trans
          (le_max_right _ _)
      have hle2 : E * lam_n ^ 2 ≤ E * lam_n ^ (2 + ε_gap) :=
        mul_le_mul_of_nonneg_left hlam2_le (by positivity)
      exact mul_le_mul hle1 hle2 (by positivity) hCsmall_pos.le
    have hreal : ((O * K_n : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith only [hprod, h2, hho_mul]
    exact (Nat.cast_lt.mp hreal).le
  have h3BO_lt : 3 * B + O < 2 ^ n := by
    have hKB : K_n * B ≤ 2 ^ n := by dsimp only [B]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have : 4 * B < K_n * B := Nat.mul_lt_mul_of_pos_right (by omega : 4 < K_n) hB_pos
    omega
  have hsmall : q ^ 2 * (3 * B + O) ≤ U_val ^ 2 * 2 ^ n := by
    have h3BO_4B : 3 * B + O ≤ 4 * B := by omega
    have hBK : B * K_n ≤ 2 ^ n := Nat.div_mul_le_self _ _
    have hq_sq : 4 * q ^ 2 ≤ (32 * H ^ 2 * K_n) * K_n := by
      have hK1 : (K_n + 1) ^ 2 ≤ 2 * K_n ^ 2 := by nlinarith only [hK_16]
      have hq_eq : 4 * q ^ 2 = 16 * H ^ 2 * (K_n + 1) ^ 2 := by dsimp only [q]; ring
      rw [hq_eq]
      calc 16 * H ^ 2 * (K_n + 1) ^ 2 ≤ 16 * H ^ 2 * (2 * K_n ^ 2) := Nat.mul_le_mul_left _ hK1
        _ = (32 * H ^ 2 * K_n) * K_n := by ring
    have hU2 : 32 * H ^ 2 * K_n ≤ U_val ^ 2 := by
      have hsq : 32 * (H : ℝ) ^ 2 * (K_n : ℝ) + 1 ≤ (U_val : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hU_ge 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hreal : ((32 * H ^ 2 * K_n : ℕ) : ℝ) ≤ ((U_val ^ 2 : ℕ) : ℝ) := by
        push_cast; linarith only [hsq]
      exact Nat.cast_le.mp hreal
    apply Nat.le_of_mul_le_mul_right _ hK_pos
    calc q ^ 2 * (3 * B + O) * K_n
        ≤ q ^ 2 * (4 * B) * K_n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3BO_4B)
      _ = (4 * q ^ 2) * (B * K_n) := by ring
      _ ≤ ((32 * H ^ 2 * K_n) * K_n) * 2 ^ n := Nat.mul_le_mul hq_sq hBK
      _ ≤ (U_val ^ 2 * K_n) * 2 ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hU2)
      _ = U_val ^ 2 * 2 ^ n * K_n := by ring
  have hlarge : 2 * H * 2 ^ n < q * B := by
    have hlt := lt_succ_mul_div_g hK_pos h4K2
    have h1 : 2 * H * 2 ^ n < 2 * H * ((K_n + 1) * B) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    simpa only [q, mul_assoc] using h1
  have hallow_lt : allow_card < 2 ^ (O + 1) := by
    have hlog_lt : Real.logb 2 (allow_card : ℝ) < ((O + 1 : ℕ) : ℝ) := by
      have hceil : (K_allow + 1) * lam_n * E ≤ (Nat.ceil ((K_allow + 1) * lam_n * E) : ℝ) :=
        Nat.le_ceil _
      have h1 : K_allow * lam_n * E ≤ (K_allow + 1) * lam_n * E := by
        have : 0 ≤ lam_n * E := by positivity
        linarith only [this]
      dsimp only [O]; push_cast; linarith only [hlog_allow, h1, hceil]
    have hreal : (allow_card : ℝ) < ((2 ^ (O + 1) : ℕ) : ℝ) := by
      have h1 : (allow_card : ℝ) = (2 : ℝ) ^ Real.logb 2 (allow_card : ℝ) :=
        (Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (Nat.cast_pos.mpr hallow_pos)).symm
      rw [h1]
      have h2 : (2 : ℝ) ^ Real.logb 2 (allow_card : ℝ) < (2 : ℝ) ^ ((O + 1 : ℕ) : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt
      rw [Real.rpow_natCast] at h2
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
    exact Nat.cast_lt.mp hreal
  exact ⟨hK_16, hKn_le, h4K2, hB_pos, hNB_eq, hO_le_B, h3BO_lt, hsmall, hlarge, hallow_lt⟩

/-- Shared log-extraction step for growing-gap Theorem 1 (`ReadOnceNBP` and `DNNF`):
given the unified finite counting inequality for `A_card`, extracts
`(1 - 7 * δ / 4) * (sn * log₂ sn) ≤ log₂ A_card`. -/
private lemma growing_gap_log_extract
    {C_pos K_allow δ C_K C_U lam_n : ℝ} {H K_n U_val m Z_card allow_card A_card sn : ℕ}
    (hCpos : 1 ≤ C_pos) (hδ : 0 < δ) (hδ_quarter : δ ≤ 1 / 4)
    (hCK : 1 ≤ C_K) (hCU : 1 ≤ C_U) (hlam : 1 ≤ lam_n)
    (hlam_sn : lam_n ≤ (sn : ℝ) ^ C_pos)
    (hH : 4 ≤ H) (hH_ge : 4 / δ ≤ (H : ℝ))
    (hsn_2 : 2 ≤ sn) (hZ_pos : 1 ≤ Z_card) (hallow_pos : 1 ≤ allow_card) (hA_pos : 1 ≤ A_card)
    (hm_pos : 1 ≤ m) (hm_hi : m + 1 ≤ K_n)
    (hm_lb : 4 * K_allow * lam_n / δ ≤ (m : ℝ))
    (hKn_le : (K_n : ℝ) ≤ C_K * lam_n) (hU_le : (U_val : ℝ) ^ 2 ≤ C_U * lam_n)
    (hlog_Z : (1 - δ) * ((sn : ℝ) * Real.logb 2 (sn : ℝ)) ≤ Real.logb 2 (Z_card : ℝ))
    (hlog_allow : Real.logb 2 (allow_card : ℝ) ≤ K_allow * lam_n * ((sn : ℝ) * Real.logb 2 (sn : ℝ)))
    (hsn_over : 10 * (1 + |Real.logb 2 (max (5 * C_K ^ 2 * C_U) (max (4 * C_K) ((H : ℝ) * C_K)))| + 3 * C_pos) ≤
      (δ / 4) * (sn : ℝ))
    (hfin : Z_card ^ (m + 1 - (m + 1) / H) ≤
      (K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1)) ^ (m + 1 - (m + 1) / H) *
      (4 * (m + 1) * A_card) ^ m *
      (2 * (m + 1) ^ m * allow_card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1))) :
    (1 - 7 * δ / 4) * ((sn : ℝ) * Real.logb 2 (sn : ℝ)) ≤ Real.logb 2 (A_card : ℝ) := by
  let e_exp : ℕ := m + 1 - (m + 1) / H
  let E : ℝ := (sn : ℝ) * Real.logb 2 (sn : ℝ)
  have hlog_sn_ge1 : (1 : ℝ) ≤ Real.logb 2 (sn : ℝ) := by
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← hlog2]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hsn_2)
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hK_pos : 1 ≤ K_n := by omega
  have hfin_r : ((Z_card : ℝ) ^ e_exp) ≤
      ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) ^ e_exp *
      (((4 * (m + 1) : ℕ) : ℝ) * (A_card : ℝ)) ^ m *
      (2 * ((m + 1 : ℕ) : ℝ) ^ m * (allow_card : ℝ) *
        ((m + 1 : ℕ) : ℝ) ^ ((m + 1) / H) * ((H * (m + 1) : ℕ) : ℝ) ^ (m + 1)) := by
    have hcast : ((Z_card ^ e_exp : ℕ) : ℝ) ≤
        (((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1)) ^ e_exp *
          (4 * (m + 1) * A_card) ^ m *
          (2 * (m + 1) ^ m * allow_card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hfin
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hlog2_1 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog_ineq : (e_exp : ℝ) * Real.logb 2 (Z_card : ℝ) ≤
      (e_exp : ℝ) * Real.logb 2 ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) +
      (m : ℝ) * Real.logb 2 ((4 * (m + 1) : ℕ) : ℝ) +
      (m : ℝ) * Real.logb 2 (A_card : ℝ) +
      1 + (m : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) + Real.logb 2 (allow_card : ℝ) +
      (((m + 1) / H : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((H * (m + 1) : ℕ) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hfin_r
    have hK_arg_pos : (0 : ℝ) < ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) := by positivity
    have h4m_pos : (0 : ℝ) < ((4 * (m + 1) : ℕ) : ℝ) := by positivity
    have hA_r_pos : (0 : ℝ) < (A_card : ℝ) := Nat.cast_pos.mpr hA_pos
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hallow_r_pos : (0 : ℝ) < (allow_card : ℝ) := Nat.cast_pos.mpr hallow_pos
    have hHm1_pos : (0 : ℝ) < ((H * (m + 1) : ℕ) : ℝ) := by positivity
    rw [Real.logb_pow,
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow,
      Real.logb_mul h4m_pos.ne' hA_r_pos.ne',
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) hallow_r_pos.ne',
      Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, hlog2_1] at h1
    linarith only [h1]
  -- Bound every polynomial log factor by `L_poly := 1 + |log₂ M_poly| + 3 * C_pos * log₂ sn`.
  let M_poly : ℝ := max (5 * C_K ^ 2 * C_U) (max (4 * C_K) ((H : ℝ) * C_K))
  have hMpoly_ge1 : 1 ≤ M_poly := le_trans (by nlinarith only [hCK, hCU]) (le_max_left _ _)
  let L_poly : ℝ := (1 + |Real.logb 2 M_poly| + 3 * C_pos) * Real.logb 2 (sn : ℝ)
  have hLpoly_nn : 0 ≤ L_poly := by
    dsimp only [L_poly]
    have : 0 ≤ 1 + |Real.logb 2 M_poly| + 3 * C_pos := by positivity
    nlinarith only [this, hlog_sn_ge1]
  have hlog_bound : ∀ x : ℝ, 0 < x → x ≤ M_poly * (sn : ℝ) ^ (3 * C_pos) →
      Real.logb 2 x ≤ L_poly := fun x hx hle => by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hx hle
    have hM_pos : 0 < M_poly := by linarith only [hMpoly_ge1]
    have hsn_pos : (0 : ℝ) < (sn : ℝ) := by exact_mod_cast (by omega : 0 < sn)
    rw [Real.logb_mul hM_pos.ne' (Real.rpow_pos_of_pos hsn_pos _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hsn_pos] at h1
    have h2 : Real.logb 2 M_poly ≤ |Real.logb 2 M_poly| * Real.logb 2 (sn : ℝ) := by
      have ha : Real.logb 2 M_poly ≤ |Real.logb 2 M_poly| := le_abs_self _
      have hb : |Real.logb 2 M_poly| ≤ |Real.logb 2 M_poly| * Real.logb 2 (sn : ℝ) := by
        nlinarith only [hlog_sn_ge1, abs_nonneg (Real.logb 2 M_poly)]
      linarith only [ha, hb]
    dsimp only [L_poly]
    nlinarith only [h1, h2, hlog_sn_ge1]
  have hlam3 : lam_n ^ 3 ≤ (sn : ℝ) ^ (3 * C_pos) := by
    calc lam_n ^ 3 ≤ ((sn : ℝ) ^ C_pos) ^ 3 := pow_le_pow_left₀ (by positivity) hlam_sn 3
      _ = (sn : ℝ) ^ (C_pos * 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ = (sn : ℝ) ^ (3 * C_pos) := by ring_nf
  have hlam1_sn : lam_n ≤ (sn : ℝ) ^ (3 * C_pos) :=
    (le_self_pow₀ hlam (by decide)).trans hlam3
  have hm1_le_Kn : ((m + 1 : ℕ) : ℝ) ≤ C_K * lam_n :=
    (Nat.cast_le.mpr hm_hi).trans hKn_le
  have harg1 : ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) ≤
      M_poly * (sn : ℝ) ^ (3 * C_pos) := by
    have hle : ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) ≤
        5 * C_K ^ 2 * C_U * lam_n ^ 3 := by
      have hm1_u : ((m + 1 : ℕ) : ℝ) * (U_val : ℝ) ^ 2 ≤ (C_K * lam_n) * (C_U * lam_n) :=
        mul_le_mul hm1_le_Kn hU_le (by positivity) (by positivity)
      have h1_le : (1 : ℝ) ≤ (C_K * lam_n) * (C_U * lam_n) := by
        have hCKl : 1 ≤ C_K * lam_n := by nlinarith only [hCK, hlam]
        have hCUl : 1 ≤ C_U * lam_n := by nlinarith only [hCU, hlam]
        nlinarith only [hCKl, hCUl]
      have h1 : (2 * (((m + 1 : ℕ) : ℝ) * (2 * (U_val : ℝ) ^ 2)) + 1) ≤
          5 * (C_K * lam_n) * (C_U * lam_n) := by nlinarith only [hm1_u, h1_le]
      have h2 := mul_le_mul hKn_le h1 (by positivity) (by positivity)
      have hcast : ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) =
          (K_n : ℝ) * (2 * (((m + 1 : ℕ) : ℝ) * (2 * (U_val : ℝ) ^ 2)) + 1) := by
        push_cast; ring
      rw [hcast]
      have hring : C_K * lam_n * (5 * (C_K * lam_n) * (C_U * lam_n)) =
          5 * C_K ^ 2 * C_U * lam_n ^ 3 := by ring
      linarith only [h2, hring]
    exact hle.trans (mul_le_mul (le_max_left _ _) hlam3 (by positivity) (by linarith only [hMpoly_ge1]))
  have harg2 : ((4 * (m + 1) : ℕ) : ℝ) ≤ M_poly * (sn : ℝ) ^ (3 * C_pos) := by
    have h1 : ((4 * (m + 1) : ℕ) : ℝ) ≤ (4 * C_K) * lam_n := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith only [hm1_le_Kn]
    exact h1.trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hlam1_sn
      (by positivity) (by linarith only [hMpoly_ge1]))
  have harg3 : ((m + 1 : ℕ) : ℝ) ≤ M_poly * (sn : ℝ) ^ (3 * C_pos) := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ (4 * C_K) * lam_n := by
      have : C_K * lam_n ≤ (4 * C_K) * lam_n := by nlinarith only [hCK, hlam]
      linarith only [hm1_le_Kn, this]
    exact h1.trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_right _ _)) hlam1_sn
      (by positivity) (by linarith only [hMpoly_ge1]))
  have harg4 : ((H * (m + 1) : ℕ) : ℝ) ≤ M_poly * (sn : ℝ) ^ (3 * C_pos) := by
    have h1 : ((H * (m + 1) : ℕ) : ℝ) ≤ ((H : ℝ) * C_K) * lam_n := by
      rw [Nat.cast_mul]; have := mul_le_mul_of_nonneg_left hm1_le_Kn (Nat.cast_nonneg (α := ℝ) H)
      linarith only [this]
    exact h1.trans (mul_le_mul (le_trans (le_max_right _ _) (le_max_right _ _)) hlam1_sn
      (by positivity) (by linarith only [hMpoly_ge1]))
  have hL1 := hlog_bound _ (by positivity) harg1
  have hL2 := hlog_bound _ (by positivity) harg2
  have hL3 := hlog_bound _ (by positivity) harg3
  have hL4 := hlog_bound _ (by positivity) harg4
  -- Sum all overhead terms: `≤ 10 * m * L_poly ≤ (δ / 4) * m * E`.
  have hover : (e_exp : ℝ) * Real.logb 2 ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) +
      (m : ℝ) * Real.logb 2 ((4 * (m + 1) : ℕ) : ℝ) +
      1 + (m : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      (((m + 1) / H : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
      ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((H * (m + 1) : ℕ) : ℝ) ≤
      (δ / 4) * (m : ℝ) * E := by
    have he_le : (e_exp : ℝ) ≤ 2 * (m : ℝ) := by
      have : e_exp ≤ 2 * m := (Nat.sub_le (m + 1) _).trans (by omega)
      exact_mod_cast this
    have hdiv_le : (((m + 1) / H : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have : (m + 1) / H ≤ 2 * m := (Nat.div_le_self _ _).trans (by omega)
      exact_mod_cast this
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show m + 1 ≤ 2 * m by omega)
    have h1_le : (1 : ℝ) ≤ (m : ℝ) * L_poly := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hL1' : (1 : ℝ) ≤ L_poly := by
        dsimp only [L_poly]
        have : (1 : ℝ) ≤ 1 + |Real.logb 2 M_poly| + 3 * C_pos := by
          have := abs_nonneg (Real.logb 2 M_poly); linarith only [this, hCpos]
        nlinarith only [this, hlog_sn_ge1]
      nlinarith only [hm1, hL1']
    have hsum_L : (e_exp : ℝ) * Real.logb 2 ((K_n * (2 * ((m + 1) * (2 * U_val ^ 2)) + 1) : ℕ) : ℝ) +
        (m : ℝ) * Real.logb 2 ((4 * (m + 1) : ℕ) : ℝ) +
        1 + (m : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
        (((m + 1) / H : ℕ) : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) +
        ((m + 1 : ℕ) : ℝ) * Real.logb 2 ((H * (m + 1) : ℕ) : ℝ) ≤
        10 * (m : ℝ) * L_poly := by
      have t1 : (e_exp : ℝ) * Real.logb 2 _ ≤ 2 * (m : ℝ) * L_poly :=
        (mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right he_le hLpoly_nn)
      have t2 : (m : ℝ) * Real.logb 2 _ ≤ (m : ℝ) * L_poly :=
        mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _)
      have t3 : (m : ℝ) * Real.logb 2 _ ≤ (m : ℝ) * L_poly :=
        mul_le_mul_of_nonneg_left hL3 (Nat.cast_nonneg _)
      have t4 : (((m + 1) / H : ℕ) : ℝ) * Real.logb 2 _ ≤ 2 * (m : ℝ) * L_poly :=
        (mul_le_mul_of_nonneg_left hL3 (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hdiv_le hLpoly_nn)
      have t5 : ((m + 1 : ℕ) : ℝ) * Real.logb 2 _ ≤ 2 * (m : ℝ) * L_poly :=
        (mul_le_mul_of_nonneg_left hL4 (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hm1_le hLpoly_nn)
      have hmL_nn : 0 ≤ (m : ℝ) * L_poly := mul_nonneg (Nat.cast_nonneg _) hLpoly_nn
      linarith only [t1, t2, t3, t4, t5, h1_le, hmL_nn]
    have h10L : 10 * L_poly ≤ (δ / 4) * E := by
      have hmul := mul_le_mul_of_nonneg_right hsn_over (by linarith only [hlog_sn_ge1] : 0 ≤ Real.logb 2 (sn : ℝ))
      dsimp only [L_poly, E]; linarith only [hmul]
    have hm10 := mul_le_mul_of_nonneg_left h10L (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hsum_L, hm10]
  -- Lower bound `e_exp ≥ (1 - δ / 4) * m` and `log₂ allow_card ≤ (δ / 4) * m * E`.
  have he_lb : (1 - δ / 4) * (m : ℝ) ≤ (e_exp : ℝ) := by
    have hdiv : (((m + 1) / H : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (H : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (m + 1) H
    have h1_H : 1 / (H : ℝ) ≤ δ / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h := (div_le_iff₀ hδ).mp hH_ge
      linarith only [h]
    have he_eq : (e_exp : ℝ) = ((m + 1 : ℕ) : ℝ) - (((m + 1) / H : ℕ) : ℝ) :=
      Nat.cast_sub (Nat.div_le_self _ _)
    have hsub : (1 - 1 / (H : ℝ)) * ((m + 1 : ℕ) : ℝ) ≤ (e_exp : ℝ) := by
      rw [he_eq]; have : (1 - 1 / (H : ℝ)) * ((m + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) / (H : ℝ) := by ring
      linarith only [this, hdiv]
    have h1 : (1 - δ / 4) * ((m + 1 : ℕ) : ℝ) ≤ (1 - 1 / (H : ℝ)) * ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [h1_H]) (Nat.cast_nonneg _)
    have h2 : (1 - δ / 4) * (m : ℝ) ≤ (1 - δ / 4) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : 0 ≤ 1 - δ / 4 := by linarith only [hδ_quarter]
      linarith only [this]
    linarith only [h2, h1, hsub]
  have hallow_m : Real.logb 2 (allow_card : ℝ) ≤ (δ / 4) * (m : ℝ) * E := by
    have h1 : K_allow * lam_n ≤ (δ / 4) * (m : ℝ) := by
      have h := (div_le_iff₀ hδ).mp hm_lb
      linarith only [h]
    have h2 := mul_le_mul_of_nonneg_right h1 hE_nn
    exact hlog_allow.trans (by linarith only [h2])
  have hZ_e : (1 - 5 * δ / 4) * (m : ℝ) * E ≤ (e_exp : ℝ) * Real.logb 2 (Z_card : ℝ) := by
    have h1 : (1 - δ / 4) * (m : ℝ) * ((1 - δ) * E) ≤ (e_exp : ℝ) * Real.logb 2 (Z_card : ℝ) :=
      mul_le_mul he_lb hlog_Z (mul_nonneg (by linarith only [hδ_quarter]) hE_nn) (Nat.cast_nonneg _)
    have h2 : 1 - 5 * δ / 4 ≤ (1 - δ / 4) * (1 - δ) := by
      have : (1 - δ / 4) * (1 - δ) = 1 - 5 * δ / 4 + δ ^ 2 / 4 := by ring
      have : 0 ≤ δ ^ 2 / 4 := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hE_nn)
    linarith only [h1, h3]
  have hcomb : (m : ℝ) * ((1 - 7 * δ / 4) * E) ≤ (m : ℝ) * Real.logb 2 (A_card : ℝ) := by
    linarith only [hlog_ineq, hover, hallow_m, hZ_e]
  exact le_of_mul_le_mul_left hcomb (Nat.cast_pos.mpr hm_pos)

/-- **Theorem 1 (Growing-Gap Read-Once NBP Lower Bound).**
For any fixed `C : ℝ`, `ε_gap > 0`, `ε > 0`, `s : ℕ → ℕ` with `∀ n, n ≤ s n`, and
`lam : ℕ → ℝ` with `∀ n, 1 ≤ lam n`, `∀ n, lam n ≤ (s n)^C`, and
`(s n * log₂(s n) * lam(n)^(2 + ε_gap)) / 2^n → 0`:
eventually every syntactic `ReadOnceNBP S (Fin (2 ^ n))` accepting between `A_{s n}`
and `A_{⌊lam n * s n⌋}` satisfies `(1 - ε) * (s n * log₂(s n)) ≤ log₂ |S|`. -/
theorem theorem1_nbp_growing_gap_lower
    (C ε_gap : ℝ) (hε_gap : 0 < ε_gap)
    (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (lam : ℕ → ℝ) (hlam_ge : ∀ n, 1 ≤ lam n) (hlam_le : ∀ n, lam n ≤ (s n : ℝ) ^ C)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) * (lam n) ^ (2 + ε_gap) / (2 : ℝ) ^ n)
      atTop (nhds 0)) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (S : Type) [Fintype S] (P : ReadOnceNBP S (Fin (2 ^ n))),
      (∀ f : Wire (Fin (2 ^ n)), Cost (bitBank n) (s n) {f} → P.Accepts f) →
      (∀ f : Wire (Fin (2 ^ n)), P.Accepts f →
        Cost (bitBank n) ⌊lam n * (s n : ℝ)⌋₊ {f}) →
      (1 - ε) * ((s n : ℝ) * Real.logb 2 (s n)) ≤ Real.logb 2 (Fintype.card S : ℝ) := by
  let C_pos : ℝ := max C 1
  have hCpos_ge1 : 1 ≤ C_pos := le_max_right C 1
  let K_allow : ℝ := C_pos + 3
  have hK_allow : 4 ≤ K_allow := by dsimp only [K_allow]; linarith
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps4 : δ ≤ ε / 4 := min_le_right _ _
  let H : ℕ := Nat.ceil (4 / δ) + 4
  have hH4 : 4 ≤ H := by omega
  let C_K : ℝ := 16 * K_allow / δ + 17
  have hCK_ge1 : 1 ≤ C_K := by
    have : 0 ≤ 16 * K_allow / δ := by positivity
    dsimp only [C_K]; linarith
  let K_fun : ℕ → ℕ := fun n => Nat.ceil (16 * K_allow * lam n / δ) + 16
  let U : ℕ → ℕ := fun n => Nat.ceil (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1)) + 1
  let C_U : ℝ := 128 * (H : ℝ) ^ 2 * C_K + 16
  have hCU : 1 ≤ C_U := by
    have : 0 ≤ 128 * (H : ℝ) ^ 2 * C_K := by positivity
    dsimp only [C_U]; linarith
  have hU_pos : ∀ n, 1 ≤ U n := fun n => Nat.succ_le_succ (Nat.zero_le _)
  have hU_le : ∀ n, (U n : ℝ) ^ 2 ≤ C_U * lam n := fun n => by
    have hKn_le : (K_fun n : ℝ) ≤ C_K * lam n := by
      have hceil : (Nat.ceil (16 * K_allow * lam n / δ) : ℝ) < 16 * K_allow * lam n / δ + 1 :=
        Nat.ceil_lt_add_one (by have := hlam_ge n; positivity)
      have h1 : (K_fun n : ℝ) < (16 * K_allow / δ) * lam n + 17 := by
        dsimp only [K_fun]; rw [Nat.cast_add, Nat.cast_ofNat]
        have : 16 * K_allow * lam n / δ = (16 * K_allow / δ) * lam n := by ring
        linarith only [hceil, this]
      have hlam1 := hlam_ge n
      dsimp only [C_K]; nlinarith only [h1, hlam1]
    have hX_nn : 0 ≤ 32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1 := by positivity
    have hU_lt : (U n : ℝ) < Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) + 2 := by
      have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1))
      dsimp only [U]; rw [Nat.cast_add, Nat.cast_one]; linarith only [hceil]
    have hsq : (U n : ℝ) ^ 2 ≤ 2 * (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) + 8 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (U n)) hU_lt.le 2
      have h2 : (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) + 2) ^ 2 ≤
          2 * (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1)) ^ 2 + 8 := by
        nlinarith [sq_nonneg (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) - 2)]
      rw [Real.sq_sqrt hX_nn] at h2
      linarith only [h1, h2]
    have hlam1 := hlam_ge n
    have hH2_nn : 0 ≤ (H : ℝ) ^ 2 := by positivity
    dsimp only [C_U]; nlinarith only [hsq, hKn_le, hlam1, hH2_nn, hCK_ge1]
  obtain ⟨n_wit, hn_wit⟩ := exists_lemma3a_witness C ε_gap hε_gap δ hδ s hns lam hlam_ge hlam_le ho
    C_U hCU U hU_pos hU_le
  obtain ⟨n_allow, hn_allow⟩ := logb_allowed_le_bitBank_growing C s hns lam hlam_ge hlam_le
  let C_small : ℝ := max (8 * C_K ^ 2) (4 * (K_allow + 2) * C_K)
  have hCsmall_pos : 0 < C_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hev_ho : ∀ᶠ n in atTop,
      (s n : ℝ) * Real.logb 2 (s n) * (lam n) ^ (2 + ε_gap) / (2 : ℝ) ^ n < 1 / C_small :=
    ho.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev_ho
  obtain ⟨n_ho, hn_ho⟩ := hev_ho
  let M_poly : ℝ := max (5 * C_K ^ 2 * C_U) (max (4 * C_K) ((H : ℝ) * C_K))
  let C_over : ℝ := 10 * (1 + |Real.logb 2 M_poly| + 3 * C_pos)
  let n_over : ℕ := max 4 (Nat.ceil (4 * C_over / δ) + 2)
  refine ⟨max (max n_wit n_allow) (max n_ho n_over), fun n hn S _ P hcov hsound => ?_⟩
  have hn_wit' : n_wit ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn_allow' : n_allow ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hn_ho' : n_ho ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hn_over' : n_over ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_4 : 4 ≤ s n := (le_max_left _ _).trans (hn_over'.trans hsn_ge_n)
  have hsn_2 : 2 ≤ s n := by omega
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 (s n : ℝ) := by
    have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← hlog2]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hsn_2)
  have hE2 : (2 : ℝ) ≤ (s n : ℝ) * Real.logb 2 (s n : ℝ) := by
    have : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
    nlinarith only [this, hlog2_ge1]
  obtain ⟨Z, hZ_ne, hZ_cost, hZ_coh, hZ_log⟩ := hn_wit n hn_wit'
  let a_cap : ℕ := ⌊lam n * (s n : ℝ)⌋₊
  let allowed : Finset (Wire (Fin (2 ^ n))) :=
    univ.filter (fun f => Cost (bitBank n) a_cap {f})
  have hallow_pos : 1 ≤ allowed.card := by
    refine Finset.card_pos.mpr ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
  have hallow_eq : allowed.card = Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a_cap {f}} := by
    rw [← Fintype.card_coe allowed]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlog_allow : Real.logb 2 (allowed.card : ℝ) ≤
      K_allow * lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
    rw [hallow_eq]; exact hn_allow n hn_allow'
  have hU_ge : Real.sqrt (32 * (H : ℝ) ^ 2 * ((K_fun n : ℕ) : ℝ) + 1) ≤ (U n : ℝ) := by
    have h1 := Nat.le_ceil (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1))
    dsimp only [U]; push_cast; linarith only [h1]
  let K_n : ℕ := K_fun n
  let B : ℕ := 2 ^ n / K_n
  let q : ℕ := 2 * H * (K_n + 1)
  let O : ℕ := Nat.ceil ((K_allow + 1) * lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ))) + 1
  have hbp := growing_gap_block_params hK_allow hδ hε_gap (hlam_ge n) hE2 hH4 rfl
    hU_ge hallow_pos hlog_allow (hn_ho n hn_ho')
  obtain ⟨hK_16, hKn_le, _, hB_pos, hNB_eq, hO_le_B, h3BO_lt, hsmall, hlarge, hallow_lt⟩ := hbp
  change 16 ≤ K_n at hK_16
  change 1 ≤ B at hB_pos
  change 2 ^ n / B = K_n at hNB_eq
  change O ≤ B at hO_le_B
  change 3 * B + O < 2 ^ n at h3BO_lt
  change q ^ 2 * (3 * B + O) ≤ (U n) ^ 2 * 2 ^ n at hsmall
  change 2 * H * 2 ^ n < q * B at hlarge
  change allowed.card < 2 ^ (O + 1) at hallow_lt
  have hcard_fin : Fintype.card (Fin (2 ^ n)) = 2 ^ n := Fintype.card_fin (2 ^ n)
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hfin⟩ :=
    nbp_lower_bound_sep P Z allowed hZ_ne (hU_pos n) hB_pos
      (show 1 ≤ q from Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < H)) (Nat.succ_pos K_n))
      (by omega : 1 ≤ H)
      (by rw [hcard_fin]; omega) (by rw [hcard_fin]; exact hsmall)
      (by rw [hcard_fin]; exact hlarge) hallow_lt
      (by intro f hf g hg hne; rw [hcard_fin]; exact hZ_coh f hf g hg hne)
      (fun f hf => mem_filter.mpr ⟨mem_univ _, hsound f hf⟩)
      (fun f hf => hcov f (hZ_cost f hf))
  rw [hcard_fin] at hm_lo hm_hi hfin
  rw [hNB_eq] at hm_hi hfin
  have hm_ge : K_n - 2 ≤ m := by
    have h1 : (K_n - 1) * B ≤ 2 ^ n - O := by
      have hKB : K_n * B ≤ 2 ^ n := by dsimp only [B]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have hsub : (K_n - 1) * B + B = K_n * B := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    have h2 : K_n - 1 ≤ (2 ^ n - O) / B := (Nat.le_div_iff_mul_le hB_pos).mpr h1
    omega
  have hm_lb : 4 * K_allow * lam n / δ ≤ (m : ℝ) := by
    have h1 : 16 * K_allow * lam n / δ ≤ (K_n - 2 : ℕ) := by
      have hc := Nat.le_ceil (16 * K_allow * lam n / δ)
      have h2 : (Nat.ceil (16 * K_allow * lam n / δ) : ℝ) ≤ ((K_n - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (16 * K_allow * lam n / δ) ≤ K_n - 2 by dsimp only [K_n, K_fun]; omega)
      linarith only [hc, h2]
    have h2 : ((K_n - 2 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
    have hpos : 0 ≤ 4 * K_allow * lam n / δ := by have := hlam_ge n; positivity
    have h16 : 4 * (4 * K_allow * lam n / δ) = 16 * K_allow * lam n / δ := by ring
    linarith only [h1, h2, hpos, h16]
  have hfin_u : Z.card ^ (m + 1 - (m + 1) / H) ≤
      (K_n * (2 * ((m + 1) * (2 * (U n) ^ 2)) + 1)) ^ (m + 1 - (m + 1) / H) *
      (4 * (m + 1) * Fintype.card S) ^ m *
      (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
    have hf1 : (4 * (m * Fintype.card S)) ^ m ≤ (4 * (m + 1) * Fintype.card S) ^ m := by
      apply Nat.pow_le_pow_left
      calc 4 * (m * Fintype.card S) = 4 * m * Fintype.card S := by ring
        _ ≤ 4 * (m + 1) * Fintype.card S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ m))
    have hf2 : 2 * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1) ≤
        2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1) := by
      have h1 : 1 ≤ (m + 1) ^ m := Nat.one_le_pow _ _ (Nat.succ_pos m)
      have h2 : 2 * allowed.card ≤ 2 * (m + 1) ^ m * allowed.card := by
        calc 2 * allowed.card = 2 * 1 * allowed.card := by ring
          _ ≤ 2 * (m + 1) ^ m * allowed.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    exact hfin.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf1) hf2)
  have hlam_sn : lam n ≤ (s n : ℝ) ^ C_pos :=
    (hlam_le n).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ s n)) (le_max_left C 1))
  have hH_ge : 4 / δ ≤ (H : ℝ) := by
    have h1 := Nat.le_ceil (4 / δ)
    have h2 : (Nat.ceil (4 / δ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ H)
    linarith only [h1, h2]
  have hsn_over : C_over ≤ (δ / 4) * (s n : ℝ) := by
    have h1 : 4 * C_over / δ ≤ (s n : ℝ) := by
      have hc := Nat.le_ceil (4 * C_over / δ)
      have h2 : (Nat.ceil (4 * C_over / δ) : ℝ) ≤ (s n : ℝ) := by
        have hnat : Nat.ceil (4 * C_over / δ) ≤ n_over := by
          have := le_max_right 4 (Nat.ceil (4 * C_over / δ) + 2)
          omega
        exact_mod_cast (hnat.trans (hn_over'.trans hsn_ge_n))
      linarith only [hc, h2]
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith only [h2]
  have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨P.src⟩
  have hres := growing_gap_log_extract hCpos_ge1 hδ hδ_quarter hCK_ge1 hCU (hlam_ge n)
    hlam_sn hH4 hH_ge hsn_2 hZ_ne.card_pos hallow_pos hS_pos hm_pos hm_hi hm_lb
    hKn_le (hU_le n) hZ_log hlog_allow hsn_over hfin_u
  have h1_eps : 1 - ε ≤ 1 - 7 * δ / 4 := by linarith only [hδ_eps4, hε]
  exact (mul_le_mul_of_nonneg_right h1_eps (by linarith only [hE2])).trans hres

/-- **Theorem 1 (Growing-Gap Arbitrary-Fan-In DNNF Lower Bound).**
For any fixed `C : ℝ`, `ε_gap > 0`, `ε > 0`, `s : ℕ → ℕ` with `∀ n, n ≤ s n`, and
`lam : ℕ → ℝ` with `∀ n, 1 ≤ lam n`, `∀ n, lam n ≤ (s n)^C`, and
`(s n * log₂(s n) * lam(n)^(2 + ε_gap)) / 2^n → 0`:
eventually every arbitrary-fan-in `DNNF Gate (Fin (2 ^ n))` accepting between `A_{s n}`
and `A_{⌊lam n * s n⌋}` satisfies `(1 - ε) * (s n * log₂(s n)) ≤ log₂ |Gate|`. -/
theorem theorem1_dnnf_growing_gap_lower
    (C ε_gap : ℝ) (hε_gap : 0 < ε_gap)
    (ε : ℝ) (hε : 0 < ε)
    (s : ℕ → ℕ) (hns : ∀ n, n ≤ s n)
    (lam : ℕ → ℝ) (hlam_ge : ∀ n, 1 ≤ lam n) (hlam_le : ∀ n, lam n ≤ (s n : ℝ) ^ C)
    (ho : Tendsto (fun n => (s n : ℝ) * Real.logb 2 (s n) * (lam n) ^ (2 + ε_gap) / (2 : ℝ) ^ n)
      atTop (nhds 0)) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (Gate : Type) [Fintype Gate] (C_ckt : DNNF Gate (Fin (2 ^ n))),
      (∀ f : Wire (Fin (2 ^ n)), Cost (bitBank n) (s n) {f} → C_ckt.Accepts f) →
      (∀ f : Wire (Fin (2 ^ n)), C_ckt.Accepts f →
        Cost (bitBank n) ⌊lam n * (s n : ℝ)⌋₊ {f}) →
      (1 - ε) * ((s n : ℝ) * Real.logb 2 (s n)) ≤ Real.logb 2 (Fintype.card Gate : ℝ) := by
  let C_pos : ℝ := max C 1
  have hCpos_ge1 : 1 ≤ C_pos := le_max_right C 1
  let K_allow : ℝ := C_pos + 3
  have hK_allow : 4 ≤ K_allow := by dsimp only [K_allow]; linarith
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps4 : δ ≤ ε / 4 := min_le_right _ _
  let H : ℕ := Nat.ceil (4 / δ) + 4
  have hH4 : 4 ≤ H := by omega
  let C_K : ℝ := 16 * K_allow / δ + 17
  have hCK_ge1 : 1 ≤ C_K := by
    have : 0 ≤ 16 * K_allow / δ := by positivity
    dsimp only [C_K]; linarith
  let K_fun : ℕ → ℕ := fun n => Nat.ceil (16 * K_allow * lam n / δ) + 16
  let U : ℕ → ℕ := fun n => Nat.ceil (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1)) + 1
  let C_U : ℝ := 128 * (H : ℝ) ^ 2 * C_K + 16
  have hCU : 1 ≤ C_U := by
    have : 0 ≤ 128 * (H : ℝ) ^ 2 * C_K := by positivity
    dsimp only [C_U]; linarith
  have hU_pos : ∀ n, 1 ≤ U n := fun n => Nat.succ_le_succ (Nat.zero_le _)
  have hU_le : ∀ n, (U n : ℝ) ^ 2 ≤ C_U * lam n := fun n => by
    have hKn_le : (K_fun n : ℝ) ≤ C_K * lam n := by
      have hceil : (Nat.ceil (16 * K_allow * lam n / δ) : ℝ) < 16 * K_allow * lam n / δ + 1 :=
        Nat.ceil_lt_add_one (by have := hlam_ge n; positivity)
      have h1 : (K_fun n : ℝ) < (16 * K_allow / δ) * lam n + 17 := by
        dsimp only [K_fun]; rw [Nat.cast_add, Nat.cast_ofNat]
        have : 16 * K_allow * lam n / δ = (16 * K_allow / δ) * lam n := by ring
        linarith only [hceil, this]
      have hlam1 := hlam_ge n
      dsimp only [C_K]; nlinarith only [h1, hlam1]
    have hX_nn : 0 ≤ 32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1 := by positivity
    have hU_lt : (U n : ℝ) < Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) + 2 := by
      have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1))
      dsimp only [U]; rw [Nat.cast_add, Nat.cast_one]; linarith only [hceil]
    have hsq : (U n : ℝ) ^ 2 ≤ 2 * (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) + 8 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg (U n)) hU_lt.le 2
      have h2 : (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) + 2) ^ 2 ≤
          2 * (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1)) ^ 2 + 8 := by
        nlinarith [sq_nonneg (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1) - 2)]
      rw [Real.sq_sqrt hX_nn] at h2
      linarith only [h1, h2]
    have hlam1 := hlam_ge n
    have hH2_nn : 0 ≤ (H : ℝ) ^ 2 := by positivity
    dsimp only [C_U]; nlinarith only [hsq, hKn_le, hlam1, hH2_nn, hCK_ge1]
  obtain ⟨n_wit, hn_wit⟩ := exists_lemma3a_witness C ε_gap hε_gap δ hδ s hns lam hlam_ge hlam_le ho
    C_U hCU U hU_pos hU_le
  obtain ⟨n_allow, hn_allow⟩ := logb_allowed_le_bitBank_growing C s hns lam hlam_ge hlam_le
  let C_small : ℝ := max (8 * C_K ^ 2) (4 * (K_allow + 2) * C_K)
  have hCsmall_pos : 0 < C_small := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hev_ho : ∀ᶠ n in atTop,
      (s n : ℝ) * Real.logb 2 (s n) * (lam n) ^ (2 + ε_gap) / (2 : ℝ) ^ n < 1 / C_small :=
    ho.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev_ho
  obtain ⟨n_ho, hn_ho⟩ := hev_ho
  let M_poly : ℝ := max (5 * C_K ^ 2 * C_U) (max (4 * C_K) ((H : ℝ) * C_K))
  let C_over : ℝ := 10 * (1 + |Real.logb 2 M_poly| + 3 * C_pos)
  let K_n_log : ℕ := Nat.ceil (4 / δ) + 4
  let n_over : ℕ := max (2 ^ K_n_log) (Nat.ceil (4 * C_over / δ) + 2)
  refine ⟨max (max n_wit n_allow) (max n_ho n_over), fun n hn Gate _ C_ckt hcov hsound => ?_⟩
  have hn_wit' : n_wit ≤ n := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn
  have hn_allow' : n_allow ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn
  have hn_ho' : n_ho ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hn_over' : n_over ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  have hsn_ge_n : n ≤ s n := hns n
  have hsn_2K : 2 ^ K_n_log ≤ s n := (le_max_left _ _).trans (hn_over'.trans hsn_ge_n)
  have hsn_2 : 2 ≤ s n := by
    have : 2 ≤ 2 ^ K_n_log := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ K_n_log := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlog_ge_K : (K_n_log : ℝ) ≤ Real.logb 2 (s n : ℝ) := by
    have hlog : K_n_log ≤ Nat.log 2 (s n) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hsn_2K
    exact (Nat.cast_le.mpr hlog).trans (nat_log_le_logb (by omega))
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 (s n : ℝ) := by
    have : (1 : ℝ) ≤ (K_n_log : ℝ) := by exact_mod_cast (by omega : 1 ≤ K_n_log)
    linarith only [this, hlog_ge_K]
  have hE2 : (2 : ℝ) ≤ (s n : ℝ) * Real.logb 2 (s n : ℝ) := by
    have : (2 : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn_2
    nlinarith only [this, hlog2_ge1]
  obtain ⟨Z, hZ_ne, hZ_cost, hZ_coh, hZ_log⟩ := hn_wit n hn_wit'
  let a_cap : ℕ := ⌊lam n * (s n : ℝ)⌋₊
  let allowed : Finset (Wire (Fin (2 ^ n))) :=
    univ.filter (fun f => Cost (bitBank n) a_cap {f})
  have hallow_pos : 1 ≤ allowed.card := by
    refine Finset.card_pos.mpr ⟨fun _ => false, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact Cost.free (Set.singleton_subset_iff.mpr (false_mem_bitBank n))
  have hallow_eq : allowed.card = Fintype.card {f : Wire (Fin (2 ^ n)) // Cost (bitBank n) a_cap {f}} := by
    rw [← Fintype.card_coe allowed]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hlog_allow : Real.logb 2 (allowed.card : ℝ) ≤
      K_allow * lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
    rw [hallow_eq]; exact hn_allow n hn_allow'
  have hU_ge : Real.sqrt (32 * (H : ℝ) ^ 2 * ((K_fun n : ℕ) : ℝ) + 1) ≤ (U n : ℝ) := by
    have h1 := Nat.le_ceil (Real.sqrt (32 * (H : ℝ) ^ 2 * (K_fun n : ℝ) + 1))
    dsimp only [U]; push_cast; linarith only [h1]
  let K_n : ℕ := K_fun n
  let B : ℕ := 2 ^ n / K_n
  let q : ℕ := 2 * H * (K_n + 1)
  let O : ℕ := Nat.ceil ((K_allow + 1) * lam n * ((s n : ℝ) * Real.logb 2 (s n : ℝ))) + 1
  have hbp := growing_gap_block_params hK_allow hδ hε_gap (hlam_ge n) hE2 hH4 rfl
    hU_ge hallow_pos hlog_allow (hn_ho n hn_ho')
  obtain ⟨hK_16, hKn_le, _, hB_pos, hNB_eq, hO_le_B, h3BO_lt, hsmall, hlarge, hallow_lt⟩ := hbp
  change 16 ≤ K_n at hK_16
  change 1 ≤ B at hB_pos
  change 2 ^ n / B = K_n at hNB_eq
  change O ≤ B at hO_le_B
  change 3 * B + O < 2 ^ n at h3BO_lt
  change q ^ 2 * (3 * B + O) ≤ (U n) ^ 2 * 2 ^ n at hsmall
  change 2 * H * 2 ^ n < q * B at hlarge
  change allowed.card < 2 ^ (O + 1) at hallow_lt
  have hcard_fin : Fintype.card (Fin (2 ^ n)) = 2 ^ n := Fintype.card_fin (2 ^ n)
  -- Trim and binarize `C_ckt` into a binary-AND DNNF on `Gate × Fin (2 ^ n)`.
  let C_trim := C_ckt.trim
  have hW : ∀ v cs, C_trim.kind v = .andGate cs → cs.length ≤ 2 ^ n := by
    intro v cs hk
    simpa only [hcard_fin] using C_ckt.trim_and_length_le v cs hk
  let C_bin := C_trim.binarize (2 ^ n) Nat.one_le_two_pow hW
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hfin⟩ :=
    dnnf_lower_bound C_bin (C_trim.binarize_isBinaryAnd (2 ^ n) Nat.one_le_two_pow hW)
      Z allowed hZ_ne (hU_pos n) hB_pos
      (show 1 ≤ q from Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < H)) (Nat.succ_pos K_n))
      (by omega : 1 ≤ H)
      (by rw [hcard_fin]; exact h3BO_lt) (by rw [hcard_fin]; exact hsmall)
      (by rw [hcard_fin]; exact hlarge) hallow_lt
      (by intro f hf g hg hne; rw [hcard_fin]; exact hZ_coh f hf g hg hne)
      (fun f hf => mem_filter.mpr ⟨mem_univ _, hsound f
        ((C_ckt.trim_accepts_iff f).mp ((C_trim.binarize_accepts_iff (2 ^ n) Nat.one_le_two_pow hW f).mp hf))⟩)
      (fun f hf => (C_trim.binarize_accepts_iff (2 ^ n) Nat.one_le_two_pow hW f).mpr
        ((C_ckt.trim_accepts_iff f).mpr (hcov f (hZ_cost f hf))))
  rw [hcard_fin] at hm_lo hm_hi hfin
  rw [hNB_eq] at hm_hi hfin
  simp only [Fintype.card_prod, Fintype.card_fin] at hfin
  have hm_ge : K_n - 1 ≤ 3 * (m + 1) := by
    have h1 : (K_n - 1) * B ≤ 2 ^ n - O := by
      have hKB : K_n * B ≤ 2 ^ n := by dsimp only [B]; rw [mul_comm]; exact Nat.div_mul_le_self _ _
      have hsub : (K_n - 1) * B + B = K_n * B := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      omega
    have h2 : (K_n - 1) * B ≤ (3 * (m + 1)) * B := by
      have : (m + 1) * (3 * B) = (3 * (m + 1)) * B := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h2 hB_pos
  have hm_lb : 4 * K_allow * lam n / δ ≤ (m : ℝ) := by
    have h1 : 16 * K_allow * lam n / δ ≤ (3 * m : ℕ) := by
      have hc := Nat.le_ceil (16 * K_allow * lam n / δ)
      have h2 : (Nat.ceil (16 * K_allow * lam n / δ) : ℝ) ≤ ((3 * m : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.ceil (16 * K_allow * lam n / δ) ≤ 3 * m by
          dsimp only [K_n, K_fun] at hm_ge; omega)
      linarith only [hc, h2]
    push_cast at h1
    have hpos : 0 ≤ 4 * K_allow * lam n / δ := by have := hlam_ge n; positivity
    have h16 : 4 * (4 * K_allow * lam n / δ) = 16 * K_allow * lam n / δ := by ring
    linarith only [h1, hpos, h16]
  have hfin_u : Z.card ^ (m + 1 - (m + 1) / H) ≤
      (K_n * (2 * ((m + 1) * (2 * (U n) ^ 2)) + 1)) ^ (m + 1 - (m + 1) / H) *
      (4 * (m + 1) * (Fintype.card Gate * 2 ^ n)) ^ m *
      (2 * (m + 1) ^ m * allowed.card * (m + 1) ^ ((m + 1) / H) * (H * (m + 1)) ^ (m + 1)) := by
    have hre : 4 * (Fintype.card Gate * 2 ^ n * (m + 1)) =
        4 * (m + 1) * (Fintype.card Gate * 2 ^ n) := by ring
    rwa [hre] at hfin
  have hlam_sn : lam n ≤ (s n : ℝ) ^ C_pos :=
    (hlam_le n).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ s n)) (le_max_left C 1))
  have hH_ge : 4 / δ ≤ (H : ℝ) := by
    have h1 := Nat.le_ceil (4 / δ)
    have h2 : (Nat.ceil (4 / δ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ H)
    linarith only [h1, h2]
  have hsn_over : C_over ≤ (δ / 4) * (s n : ℝ) := by
    have h1 : 4 * C_over / δ ≤ (s n : ℝ) := by
      have hc := Nat.le_ceil (4 * C_over / δ)
      have h2 : (Nat.ceil (4 * C_over / δ) : ℝ) ≤ (s n : ℝ) := by
        have hnat : Nat.ceil (4 * C_over / δ) ≤ n_over := by
          have := le_max_right (2 ^ K_n_log) (Nat.ceil (4 * C_over / δ) + 2)
          omega
        exact_mod_cast (hnat.trans (hn_over'.trans hsn_ge_n))
      linarith only [hc, h2]
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith only [h2]
  have hGate_pos : 1 ≤ Fintype.card Gate := Fintype.card_pos_iff.mpr ⟨C_ckt.root⟩
  have hA_pos : 1 ≤ Fintype.card Gate * 2 ^ n := Nat.mul_pos hGate_pos (Nat.two_pow_pos n)
  have hres := growing_gap_log_extract hCpos_ge1 hδ hδ_quarter hCK_ge1 hCU (hlam_ge n)
    hlam_sn hH4 hH_ge hsn_2 hZ_ne.card_pos hallow_pos hA_pos hm_pos hm_hi hm_lb
    hKn_le (hU_le n) hZ_log hlog_allow hsn_over hfin_u
  have hlog_split : Real.logb 2 ((Fintype.card Gate * 2 ^ n : ℕ) : ℝ) =
      Real.logb 2 (Fintype.card Gate : ℝ) + (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_mul (Nat.cast_pos.mpr hGate_pos).ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog_split] at hres
  have hn_bound : (n : ℝ) ≤ (δ / 4) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) := by
    have h1 : 4 / δ ≤ Real.logb 2 (s n : ℝ) := by
      have hc := Nat.le_ceil (4 / δ)
      have h2 : (Nat.ceil (4 / δ) : ℝ) ≤ (K_n_log : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (4 / δ) ≤ K_n_log)
      linarith only [hc, h2, hlog_ge_K]
    have h2 : 1 ≤ (δ / 4) * Real.logb 2 (s n : ℝ) := by
      have h := (div_le_iff₀ hδ).mp h1
      linarith only [h]
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (s n))
    have hn_r : (n : ℝ) ≤ (s n : ℝ) := Nat.cast_le.mpr hsn_ge_n
    linarith only [hn_r, h3]
  have h1_eps : 1 - ε ≤ 1 - 2 * δ := by linarith only [hδ_eps4, hε]
  have hsub : (1 - 2 * δ) * ((s n : ℝ) * Real.logb 2 (s n : ℝ)) ≤
      Real.logb 2 (Fintype.card Gate : ℝ) := by
    linarith only [hres, hn_bound]
  exact (mul_le_mul_of_nonneg_right h1_eps (by linarith only [hE2])).trans hsub

#check lemma3a_charged_witness
#check exists_lemma3a_witness
#check nbp_lower_bound_sep
#check theorem1_nbp_growing_gap_lower
#check theorem1_dnnf_growing_gap_lower
#print axioms lemma3a_charged_witness
#print axioms exists_lemma3a_witness
#print axioms nbp_lower_bound_sep
#print axioms theorem1_nbp_growing_gap_lower
#print axioms theorem1_dnnf_growing_gap_lower

end
end AdaptiveMCSP
