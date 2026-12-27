module
public import CutValue
public import Excursion
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Lemma 4 for capped instruments. The value iteration on one side of a cut
depends only on the word on that side and on the observables at the single
position across the cut. This gives contractive linear maps on a boundary
space whose dimension does not depend on the word, and their compositions
compute the probability of the designated exit along runs made of boundedly
many bounded excursions. -/

@[expose] public section
namespace QuantumSpaceGap
open Matrix Finset ComplexOrder Module
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace CappedInstrument
variable {α : Type} {d q o k : ℕ} (C : CappedInstrument α d q o k)

/-! ## Value iteration on a region -/

/-- Values of the actions at a position of the region `inR`: continue inside
the region with `Z`, leave it to the boundary position `bd` with `B`, or take
the designated exit with value `e`. -/
def regLook (inR : ℕ → Prop) [DecidablePred inR] (bd : ℕ) (B : Fin d → Density q)
    (e : Density q) (Z : Obs d q) (i : ℕ) : Action d → Density q
  | .move m c' => (target i m).elim 0 fun t =>
      if inR t then Z t c' else if t = bd then B c' else 0
  | .exit => e
  | .halt => 0

/-- Value of the designated exit within `j` steps inside the region, or of
leaving it with the boundary values `B`. -/
def regionVal (v : List α) (inR : ℕ → Prop) [DecidablePred inR] (bd : ℕ)
    (B : Fin d → Density q) (e : Density q) : ℕ → Obs d q
  | 0 => 0
  | j+1 => fun i c =>
      if inR i then C.pull (Tape.symbol v i) c (regLook inR bd B e (regionVal v inR bd B e j) i)
      else 0

section Linear
variable (v : List α) (inR : ℕ → Prop) [DecidablePred inR] (bd : ℕ)

omit [DecidablePred inR] in
theorem regLook_add [DecidablePred inR] (B B' : Fin d → Density q) (e e' : Density q)
    (Z Z' : Obs d q) (i : ℕ) :
    regLook inR bd (B + B') (e + e') (Z + Z') i =
      regLook inR bd B e Z i + regLook inR bd B' e' Z' i := by
  funext r
  cases r with
  | move m c' =>
    cases h : target i m with
    | none => simp [regLook, h]
    | some t =>
      simp only [regLook, h, Option.elim_some, Pi.add_apply]
      split_ifs <;> simp
  | exit => rfl
  | halt => simp [regLook]

omit [DecidablePred inR] in
theorem regLook_smul [DecidablePred inR] (x : ℂ) (B : Fin d → Density q) (e : Density q)
    (Z : Obs d q) (i : ℕ) :
    regLook inR bd (x • B) (x • e) (x • Z) i = x • regLook inR bd B e Z i := by
  funext r
  cases r with
  | move m c' =>
    cases h : target i m with
    | none => simp [regLook, h]
    | some t =>
      simp only [regLook, h, Option.elim_some, Pi.smul_apply]
      split_ifs <;> simp
  | exit => rfl
  | halt => simp [regLook]

theorem regionVal_add (B B' : Fin d → Density q) (e e' : Density q) (j : ℕ) :
    C.regionVal v inR bd (B + B') (e + e') j =
      C.regionVal v inR bd B e j + C.regionVal v inR bd B' e' j := by
  induction j with
  | zero => simp [regionVal]
  | succ j ih =>
    funext i c
    simp only [regionVal, Pi.add_apply, ih, regLook_add, pull_add]
    split <;> simp

theorem regionVal_smul (x : ℂ) (B : Fin d → Density q) (e : Density q) (j : ℕ) :
    C.regionVal v inR bd (x • B) (x • e) j = x • C.regionVal v inR bd B e j := by
  induction j with
  | zero => simp [regionVal]
  | succ j ih =>
    funext i c
    simp only [regionVal, Pi.smul_apply, ih, regLook_smul, pull_smul]
    split <;> simp

theorem regionVal_norm_le (B : Fin d → Density q) (e : Density q) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ c, ‖B c‖ ≤ M) (he : ‖e‖ ≤ M) (j i : ℕ) (c : Fin d) :
    ‖C.regionVal v inR bd B e j i c‖ ≤ M := by
  induction j generalizing i c with
  | zero => simpa [regionVal] using hM
  | succ j ih =>
    change ‖if inR i then C.pull _ _ _ else 0‖ ≤ M
    split
    · refine C.pull_norm_le _ _ hM fun r => ?_
      cases r with
      | move m c' =>
        cases h : target i m with
        | none => simpa [regLook, h] using hM
        | some t =>
          simp only [regLook, h, Option.elim_some]
          split_ifs
          · exact ih t c'
          · exact hB c'
          · simpa using hM
      | exit => exact he
      | halt => simpa [regLook] using hM
    · simpa using hM

end Linear

/-- On a region of the word `u` that looks like the region `inR` of `v`
shifted by `off`, the excursion values of the full word are the region
values of `v`, with the values across the cut as boundary data. -/
theorem region_eq (u v : List α) (a : ℕ) (inR : ℕ → Prop) [DecidablePred inR] (bd off : ℕ)
    (Z : Obs d q)
    (hsym : ∀ i, inR i → Tape.symbol u (off + i) = Tape.symbol v i)
    (htgt : ∀ i m, inR i → target (off + i) m = (target i m).map (off + ·))
    (hstay : ∀ i m t, inR i → target i m = some t →
      (okStay a (u.length + 2) (off + i) (off + t) ↔ inR t))
    (hcross : ∀ i m t, inR i → target i m = some t →
      (okCross a (u.length + 2) (off + i) (off + t) ↔ ¬inR t ∧ t = bd))
    (b i : ℕ) (c : Fin d) (hi : inR i) :
    Renewal.N (C.moveOp u (okStay a (u.length + 2)))
        (C.exitObs u + C.moveOp u (okCross a (u.length + 2)) Z) b (off + i) c =
      C.regionVal v inR bd (Z (off + bd)) 1 b i c := by
  induction b generalizing i c with
  | zero => rfl
  | succ b ih =>
    change C.pull _ _ (exitVal 1) + C.pull _ _ (moveVal _ Z (off + i)) +
        C.pull _ _ (moveVal _ _ (off + i)) = if inR i then C.pull _ _ _ else 0
    simp only [hi, ↓reduceIte]
    rw [← pull_add, ← pull_add, hsym i hi]
    congr 1
    funext r
    cases r with
    | move m c' =>
      simp only [Pi.add_apply, exitVal, moveVal, regLook, htgt i m hi, zero_add]
      cases h : target i m with
      | none => simp
      | some t =>
        simp only [Option.map_some, Option.elim_some]
        have hs := hstay i m t hi h
        have hc := hcross i m t hi h
        by_cases ht : inR t
        · have nc : ¬okCross a (u.length + 2) (off + i) (off + t) := fun x => (hc.mp x).1 ht
          simp only [hs.mpr ht, nc, ht, ↓reduceIte, zero_add]
          exact ih t c' ht
        · have ns : ¬okStay a (u.length + 2) (off + i) (off + t) := fun x => ht (hs.mp x)
          by_cases hb : t = bd
          · have hx := hc.mpr ⟨ht, hb⟩
            subst hb
            simp [ns, ht, hx]
          · have nc : ¬okCross a (u.length + 2) (off + i) (off + t) := fun x => hb (hc.mp x).2
            simp [ns, nc, ht, hb]
    | exit => simp [exitVal, moveVal, regLook]
    | halt => simp [exitVal, moveVal, regLook]

/-! ## The two sides of a cut after the prefix `p` -/

variable (p z : List α)

theorem left_region (Z : Obs d q) (b i : ℕ) (c : Fin d) (hi : i ≤ p.length) :
    Renewal.N (C.moveOp (p ++ z) (okStay p.length ((p ++ z).length + 2)))
        (C.exitObs (p ++ z) + C.moveOp (p ++ z) (okCross p.length ((p ++ z).length + 2)) Z) b i c =
      C.regionVal p (fun i => i ≤ p.length) (p.length + 1) (Z (p.length + 1)) 1 b i c := by
  have h := C.region_eq (p ++ z) p p.length (fun i => i ≤ p.length) (p.length + 1) 0 Z
    (by
      intro i hi
      replace hi : i ≤ p.length := hi
      rw [Nat.zero_add]
      cases i with
      | zero => rfl
      | succ i =>
        simp only [Tape.symbol]
        rw [List.getElem?_append_left (by omega)])
    (by
      intro i m _
      rw [Nat.zero_add]
      cases target i m <;> simp)
    (by
      intro i m t hi ht
      replace hi : i ≤ p.length := hi
      have := target_near ht
      simp only [okStay, List.length_append, Nat.zero_add]
      omega)
    (by
      intro i m t hi ht
      replace hi : i ≤ p.length := hi
      have := target_near ht
      simp only [okCross, List.length_append, Nat.zero_add]
      omega)
    b i c hi
  simpa only [Nat.zero_add] using h

theorem right_region (Z : Obs d q) (b i : ℕ) (c : Fin d) (h1 : 1 ≤ i) (h2 : i ≤ z.length + 1) :
    Renewal.N (C.moveOp (p ++ z) (okStay p.length ((p ++ z).length + 2)))
        (C.exitObs (p ++ z) + C.moveOp (p ++ z) (okCross p.length ((p ++ z).length + 2)) Z) b
        (p.length + i) c =
      C.regionVal z (fun i => 1 ≤ i ∧ i ≤ z.length + 1) 0 (Z p.length) 1 b i c := by
  have h := C.region_eq (p ++ z) z p.length (fun i => 1 ≤ i ∧ i ≤ z.length + 1) 0 p.length Z
    (by
      intro i hi
      replace hi : 1 ≤ i ∧ i ≤ z.length + 1 := hi
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [show p.length + (i + 1) = (p.length + i) + 1 from rfl]
      simp only [Tape.symbol]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left])
    (by
      intro i m hi
      replace hi : 1 ≤ i ∧ i ≤ z.length + 1 := hi
      cases m
      · rw [target_left.mpr (show (p.length + i - 1) + 1 = p.length + i by omega),
          target_left.mpr (show (i - 1) + 1 = i by omega), Option.map_some]
        congr 1
        omega
      · rfl
      · rfl)
    (by
      intro i m t hi ht
      replace hi : 1 ≤ i ∧ i ≤ z.length + 1 := hi
      have := target_near ht
      simp only [okStay, List.length_append]
      omega)
    (by
      intro i m t hi ht
      replace hi : 1 ≤ i ∧ i ≤ z.length + 1 := hi
      have := target_near ht
      simp only [okCross, List.length_append]
      omega)
    b i c ⟨h1, h2⟩
  simpa only [Nat.add_zero] using h

/-! ## The boundary space -/

/-- Observables at the position across the cut, the value of the designated
exit, and the value at the start. -/
def Boundary (d q : ℕ) : Type := (Fin d → Density q) × ℝ × ℝ

instance : NormedAddCommGroup (Boundary d q) :=
  inferInstanceAs (NormedAddCommGroup ((Fin d → Density q) × ℝ × ℝ))

instance : NormedSpace ℝ (Boundary d q) :=
  inferInstanceAs (NormedSpace ℝ ((Fin d → Density q) × ℝ × ℝ))

instance : FiniteDimensional ℝ (Boundary d q) :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin d → Density q) × ℝ × ℝ))

namespace Boundary

def mk (B : Fin d → Density q) (c s : ℝ) : Boundary d q := (B, c, s)
def obs (x : Boundary d q) : Fin d → Density q := Prod.fst x
def exit (x : Boundary d q) : ℝ := (Prod.snd x).1
def init (x : Boundary d q) : ℝ := (Prod.snd x).2

theorem norm_mk_le {B : Fin d → Density q} {c s M : ℝ} (hB : ∀ i, ‖B i‖ ≤ M) (hc : |c| ≤ M)
    (hs : |s| ≤ M) (hM : 0 ≤ M) : ‖mk B c s‖ ≤ M :=
  (norm_prod_le_iff (x := ((B, c, s) : (Fin d → Density q) × ℝ × ℝ))).mpr
    ⟨(pi_norm_le_iff_of_nonneg hM).mpr hB, (norm_prod_le_iff (x := (c, s))).mpr ⟨hc, hs⟩⟩

theorem obs_le (x : Boundary d q) (i : Fin d) : ‖x.obs i‖ ≤ ‖x‖ :=
  (norm_le_pi_norm _ i).trans (norm_fst_le (x : (Fin d → Density q) × ℝ × ℝ))

theorem exit_le (x : Boundary d q) : |x.exit| ≤ ‖x‖ :=
  (norm_fst_le (Prod.snd x)).trans (norm_snd_le (x : (Fin d → Density q) × ℝ × ℝ))

theorem init_le (x : Boundary d q) : |x.init| ≤ ‖x‖ :=
  (norm_snd_le (Prod.snd x)).trans (norm_snd_le (x : (Fin d → Density q) × ℝ × ℝ))

end Boundary

open Boundary

/-- The left excursion in the Heisenberg picture: from values for crossing
to the right and for the exit, to values for entering the prefix at its last
position and for starting at the left marker. -/
def leftFun (b : ℕ) (x : Boundary d q) : Boundary d q :=
  let Zb := C.regionVal p (fun i => i ≤ p.length) (p.length + 1) x.obs ((x.exit : ℂ) • 1) b
  Boundary.mk (Zb p.length) x.exit (C.initial * Zb 0 C.start).trace.re

/-- The right excursion: from values for crossing back to the left and for
the exit, to values for entering the suffix at its first position. -/
def rightFun (b : ℕ) (x : Boundary d q) : Boundary d q :=
  Boundary.mk (C.regionVal z (fun i => 1 ≤ i ∧ i ≤ z.length + 1) 0 x.obs ((x.exit : ℂ) • 1) b 1)
    x.exit x.init

theorem obs_add (x y : Boundary d q) : (x + y).obs = x.obs + y.obs := rfl
theorem exit_add (x y : Boundary d q) : (x + y).exit = x.exit + y.exit := rfl
theorem init_add (x y : Boundary d q) : (x + y).init = x.init + y.init := rfl
theorem obs_smul (r : ℝ) (x : Boundary d q) : (r • x).obs = (r : ℂ) • x.obs := rfl
theorem exit_smul (r : ℝ) (x : Boundary d q) : (r • x).exit = r * x.exit := rfl
theorem init_smul (r : ℝ) (x : Boundary d q) : (r • x).init = r * x.init := rfl
theorem mk_add (B B' : Fin d → Density q) (c c' s s' : ℝ) :
    Boundary.mk B c s + Boundary.mk B' c' s' = Boundary.mk (B + B') (c + c') (s + s') := rfl
theorem mk_smul (r : ℝ) (B : Fin d → Density q) (c s : ℝ) :
    r • Boundary.mk B c s = Boundary.mk ((r : ℂ) • B) (r * c) (r * s) := rfl

theorem obs_mk (B : Fin d → Density q) (c s : ℝ) : (Boundary.mk B c s).obs = B := rfl
theorem exit_mk (B : Fin d → Density q) (c s : ℝ) : (Boundary.mk B c s).exit = c := rfl
theorem init_mk (B : Fin d → Density q) (c s : ℝ) : (Boundary.mk B c s).init = s := rfl

theorem leftFun_add (b : ℕ) (x y : Boundary d q) :
    C.leftFun p b (x + y) = C.leftFun p b x + C.leftFun p b y := by
  unfold leftFun
  simp only [obs_add, exit_add, Complex.ofReal_add, add_smul, regionVal_add, mk_add, Pi.add_apply,
    Matrix.mul_add, trace_add, Complex.add_re]

theorem leftFun_smul (b : ℕ) (r : ℝ) (x : Boundary d q) :
    C.leftFun p b (r • x) = r • C.leftFun p b x := by
  unfold leftFun
  simp only [obs_smul, exit_smul, Complex.ofReal_mul, mul_smul, regionVal_smul, mk_smul,
    Pi.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem rightFun_add (b : ℕ) (x y : Boundary d q) :
    C.rightFun z b (x + y) = C.rightFun z b x + C.rightFun z b y := by
  unfold rightFun
  simp only [obs_add, exit_add, init_add, Complex.ofReal_add, add_smul, regionVal_add, mk_add,
    Pi.add_apply]

theorem rightFun_smul (b : ℕ) (r : ℝ) (x : Boundary d q) :
    C.rightFun z b (r • x) = r • C.rightFun z b x := by
  unfold rightFun
  simp only [obs_smul, exit_smul, init_smul, Complex.ofReal_mul, mul_smul, regionVal_smul,
    mk_smul, Pi.smul_apply]

def leftCLM (b : ℕ) : Boundary d q →L[ℝ] Boundary d q :=
  LinearMap.toContinuousLinearMap
    { toFun := C.leftFun p b, map_add' := C.leftFun_add p b, map_smul' := C.leftFun_smul p b }

def rightCLM (b : ℕ) : Boundary d q →L[ℝ] Boundary d q :=
  LinearMap.toContinuousLinearMap
    { toFun := C.rightFun z b, map_add' := C.rightFun_add z b, map_smul' := C.rightFun_smul z b }

/-- Exit has value one, nothing else has a value yet. -/
def startVec (d q : ℕ) : Boundary d q := Boundary.mk 0 1 0

def initCLM (d q : ℕ) : Boundary d q →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Boundary.init, map_add' := init_add, map_smul' := init_smul }

theorem startVec_norm : ‖startVec d q‖ ≤ 1 :=
  norm_mk_le (fun _ => by simp) (by simp) (by simp) zero_le_one

theorem initCLM_norm : ‖initCLM d q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact init_le x

private theorem exit_value_le (x : Boundary d q) : ‖((x.exit : ℂ) • (1 : Density q))‖ ≤ ‖x‖ := by
  refine (norm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) norm_one_matrix_le).trans (exit_le x)

theorem rightCLM_norm (b : ℕ) : ‖C.rightCLM z b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_mk_le (fun c => C.regionVal_norm_le z _ _ x.obs _ (norm_nonneg x) (obs_le x)
      (exit_value_le x) b 1 c) (exit_le x) (init_le x) (norm_nonneg x)

/-! ## Pure initial states -/

section Pure
variable {ψ : Fin q → ℂ} (hψ : C.initial = vecMulVec ψ (star ψ))
include hψ

theorem pure_trace (Y : Density q) : (C.initial * Y).trace = star ψ ⬝ᵥ (Y *ᵥ ψ) := by
  rw [hψ, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]

theorem pure_unit : star ψ ⬝ᵥ ψ = 1 := by
  have h := C.normalized
  rwa [hψ, trace_vecMulVec, dotProduct_comm] at h

theorem pure_le (Y : Density q) : |(C.initial * Y).trace.re| ≤ ‖Y‖ := by
  rw [C.pure_trace hψ]
  exact (Complex.abs_re_le_norm _).trans (pure_pairing_le ψ (C.pure_unit hψ) Y)

theorem pure_mono {Y Y' : Obs d q} (h : Y - Y' ∈ psd d q) :
    (C.initial * Y' 0 C.start).trace.re ≤ (C.initial * Y 0 C.start).trace.re := by
  have nn := (h 0 C.start).re_dotProduct_nonneg ψ
  rw [← C.pure_trace hψ] at nn
  have e : (C.initial * (Y - Y') 0 C.start).trace.re =
      (C.initial * Y 0 C.start).trace.re - (C.initial * Y' 0 C.start).trace.re := by
    simp [Matrix.mul_sub, trace_sub]
  have nn' : 0 ≤ (C.initial * (Y - Y') 0 C.start).trace.re := nn
  linarith

theorem leftCLM_norm (b : ℕ) : ‖C.leftCLM p b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    have hZ := C.regionVal_norm_le p (fun i => i ≤ p.length) (p.length + 1) x.obs _
      (norm_nonneg x) (obs_le x) (exit_value_le x) b
    exact norm_mk_le (fun c => hZ _ c) (exit_le x)
      ((C.pure_le hψ _).trans (hZ 0 C.start)) (norm_nonneg x)

end Pure

/-! ## Excursions computed on the boundary space -/

/-- Value of exiting along at most `m` excursions of fewer than `b` steps. -/
abbrev excursionValue (b m : ℕ) : Obs d q :=
  Renewal.Q (C.moveOp (p ++ z) (okStay p.length ((p ++ z).length + 2)))
    (C.moveOp (p ++ z) (okCross p.length ((p ++ z).length + 2))) b (C.exitObs (p ++ z)) m

theorem iterate_eq (b K : ℕ) :
    ((C.leftCLM p b * C.rightCLM z b) ^ K) (startVec d q) =
      Boundary.mk (C.excursionValue p z b (2 * K) p.length) 1
        (C.initial * C.excursionValue p z b (2 * K) 0 C.start).trace.re := by
  induction K with
  | zero => simp [startVec, excursionValue, Renewal.Q]
  | succ K ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change C.leftFun p b (C.rightFun z b _) = _
    have right : C.rightFun z b (Boundary.mk (C.excursionValue p z b (2 * K) p.length) 1
          (C.initial * C.excursionValue p z b (2 * K) 0 C.start).trace.re) =
        Boundary.mk (C.excursionValue p z b (2 * K + 1) (p.length + 1)) 1
          (C.initial * C.excursionValue p z b (2 * K) 0 C.start).trace.re := by
      unfold rightFun
      congr 1
      funext c
      have h := C.right_region p z (C.excursionValue p z b (2 * K)) b 1 c le_rfl (by omega)
      change C.regionVal z _ 0 (C.excursionValue p z b (2 * K) p.length) (((1 : ℝ) : ℂ) • 1) b 1 c = _
      rw [Complex.ofReal_one, one_smul]
      exact h.symm
    rw [right]
    have left (i : ℕ) (hi : i ≤ p.length) :
        C.regionVal p (fun i => i ≤ p.length) (p.length + 1)
          (C.excursionValue p z b (2 * K + 1) (p.length + 1)) (((1 : ℝ) : ℂ) • 1) b i =
        C.excursionValue p z b (2 * (K + 1)) i := by
      funext c
      rw [Complex.ofReal_one, one_smul]
      exact (C.left_region p z (C.excursionValue p z b (2 * K + 1)) b i c hi).symm
    unfold leftFun
    simp only [obs_mk, exit_mk]
    rw [left p.length le_rfl, left 0 (Nat.zero_le _)]

theorem score_eq (b K : ℕ) :
    excursionScore (startVec d q) (initCLM d q) K (C.rightCLM z b) (C.leftCLM p b) =
      (C.initial * C.excursionValue p z b (2 * K) 0 C.start).trace.re := by
  unfold excursionScore
  rw [iterate_eq]
  rfl

/-- **Lemma 4 for instruments** (few cheap diagonal inputs at a cut). Let the
initial state be pure. Suppose every diagonal word `p i ++ z i` has the
designated exit within `T` steps with probability at least `ε + η`, and no
crossed word `p i ++ z j` ever exits with probability more than `ε`. Then the
number of indices is bounded in terms of `T / η` and the dimension of the
boundary space alone. -/
theorem cut_packing {ι : Type*} [Fintype ι] {ψ : Fin q → ℂ}
    (hψ : C.initial = vecMulVec ψ (star ψ)) (p z : ι → List α) {T : ℕ} (hT : 0 < T)
    {ε η : ℝ} (hη : 0 < η)
    (diag : ∀ i, ε + η ≤ ∑ t ∈ range T, C.exitMass (p i ++ z i) t)
    (cross : ∀ i j, i ≠ j → ∀ T', ∑ t ∈ range T', C.exitMass (p i ++ z j) t ≤ ε) :
    (Fintype.card ι : ℝ) ≤ (1 + 2 * T / η) ^ (finrank ℝ (Boundary d q) ^ 2) := by
  have hD (u : List α) (ok : ℕ → ℕ → Prop) [DecidableRel ok] :
      ∀ v ∈ psd d q, C.moveOp u ok v ∈ psd d q := fun v hv => C.moveOp_mem u ok hv
  have key := excursion_packing (fun i => C.rightCLM (z i) T) (fun i => C.leftCLM (p i) T)
    (startVec d q) (initCLM d q) (K := T) (ε := ε) (η := 2 * η) hT (by positivity)
    (fun i => C.rightCLM_norm (z i) T) (fun i => C.leftCLM_norm (p i) hψ T) startVec_norm
    initCLM_norm ?_ ?_
  · convert key using 2
    field_simp
    ring
  · intro i
    rw [score_eq, mul_div_cancel_left₀ _ (two_ne_zero)]
    refine (diag i).trans ?_
    rw [C.cumulative_exit (p i ++ z i) (p i).length T]
    exact C.pure_mono hψ (Renewal.steps_le_excursions (hD _ _) (hD _ _)
      (C.exitObs_mem _) T (2 * T) le_rfl (by omega))
  · intro i j ne
    rw [score_eq]
    refine le_trans ?_ (cross j i ne.symm (2 * T * T))
    rw [C.cumulative_exit (p j ++ z i) (p j).length (2 * T * T)]
    exact C.pure_mono hψ (Renewal.excursions_le_steps (hD _ _) (hD _ _) (C.exitObs_mem _) T (2 * T))

end CappedInstrument
end
end QuantumSpaceGap
