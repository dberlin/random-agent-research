import Wiring

/-!
# From a threshold to a product of sixth-root tables

Group *all* heavy incidences by their source before applying a character.
Consequently the read of the resulting product counts ports of the original
tables, not ports times fan-out. The estimate needed below has no threshold,
collision, decoder, test-count or row-law parameters.
-/

namespace WiredThresholds
open Finset Real
open scoped BigOperators
noncomputable section

def rootLog (n : ℝ) := √(log (n + 2))

def portRead {Y : Type} [Fintype Y] {T d : ℕ} (P : Fin T → Fin d → Y → ZMod 2) : ℕ :=
  ∑ y, ∑ t, ∑ p, if P t p y = 0 then 0 else 1

def productPhase {Y : Type} [Fintype Y] {T d : ℕ} (P : Fin T → Fin d → Y → ZMod 2)
    (F : Fin T → (Fin d → ZMod 2) → ℂ) (y : Y → ZMod 2) : ℂ :=
  ∏ t, F t (fun p => ∑ i, P t p i * y i)

/-- Analytic target, in the special case of Theorem 6 needed here. Each
factor takes values among sixth roots; its ports are charged just once. -/
def FifthEstimate (d : ℕ) (C c a : ℝ) : Prop :=
  ∀ {Y L : Type} [Fintype Y] [DecidableEq Y] [Fintype L] {T : ℕ}
    (P : Fin T → Fin d → Y → ZMod 2) (F : Fin T → (Fin d → ZMod 2) → ℂ),
    (∀ t v, F t v ^ 6 = 1) → 0 < Fintype.card Y →
    4 * Fintype.card L ≤ Fintype.card Y →
    ∀ (A : (Y → ZMod 2) →+ (L → ZMod 2)) (w : (L → ZMod 2) → ℂ),
    (∀ z, ‖w z‖ ≤ 1) →
    ‖𝔼 y, w (A y) * (ZMod.stdAddChar (weight y) * productPhase P F y)‖ ≤
      C * exp (-(c * exp (-a * rootLog (Fintype.card Y)) * (Fintype.card Y : ℝ) ^ 2 /
        (Fintype.card Y + (portRead P : ℝ))))

private lemma char_sum {I R : Type} [AddCommGroup R] (χ : AddChar R ℂ)
    (s : Finset I) (f : I → R) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, χ.map_zero_eq_one]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, χ.map_add_eq_mul, ih]

private lemma char_six {I : Type} (χ : AddChar (I → ZMod 6) ℂ) (u : I → ZMod 6) :
    χ u ^ 6 = 1 := by
  have h (n : ℕ) : χ (n • u) = χ u ^ n := by
    induction n with
    | zero => rw [zero_smul, pow_zero, χ.map_zero_eq_one]
    | succ n ih => rw [succ_nsmul, χ.map_add_eq_mul, ih, pow_succ]
  have hu : (6 : ℕ) • u = 0 := by
    funext i
    rw [Pi.smul_apply, Pi.zero_apply]
    exact (show ∀ a : ZMod 6, (6 : ℕ) • a = 0 by decide) (u i)
  rw [← h, hu, χ.map_zero_eq_one]

namespace Wiring
variable {X : Type} [Fintype X] [DecidableEq X] {d : ℕ} (W : Wiring X d)
  (s : Finset X) (b : ℕ)

def restricted (t : Fin W.tables) (p : Fin d) (v : Col s) := W.port t p v

lemma restricted_read : portRead (W.restricted s) ≤ W.cost := by
  change (∑ v : Col s, W.load v) ≤ _
  have h := Fintype.sum_subtype_add_sum_subtype (· ∈ s) W.load
  unfold cost
  rw [← h]
  exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

private def profile (t : Fin W.tables) (z : Fin d → ZMod 2) (i : W.Heavy b) : ZMod 6 :=
  ∑ e, if W.source i e = t then
    if 0 < W.rowCharge s t then 0 else W.coeff i e * W.value t z else 0

lemma joint_mode (χ : AddChar (W.Heavy b → ZMod 6) ℂ) :
    ∃ F : Fin W.tables → (Fin d → ZMod 2) → ℂ,
      (∀ t z, F t z ^ 6 = 1) ∧
      ∀ y, χ (W.residue s b y) = productPhase (W.restricted s) F y := by
  refine ⟨fun t z => χ (W.profile s b t z), fun _ _ => char_six _ _, fun y => ?_⟩
  have group : W.residue s b y = ∑ t, W.profile s b t (W.cols s y t) := by
    funext i
    simp only [residue, Finset.sum_apply, profile]
    rw [sum_comm]
    simp
  rw [group, char_sum]
  rfl

/-- Exact counting consequence of a representation, with the only analytic
input being a bound on a single product of wired sixth roots. -/
theorem count (hw : W.Computes) {J : ℕ} (hJ : 0 < J) (hk : J * 12 ≤ s.card)
    (h : W.tests * 2 ^ b * 80 ^ J < 81 ^ J) (hm : 0 < Fintype.card (Col s))
    (hL : 4 * Fintype.card (W.Touched s × Fin d) ≤ Fintype.card (Col s))
    {C c a : ℝ} (estimate : FifthEstimate d C c a) :
    1 ≤ (6 : ℝ) ^ Fintype.card (W.Heavy b) *
      (C * exp (-(c * exp (-a * rootLog (Fintype.card (Col s))) * (Fintype.card (Col s) : ℝ) ^ 2 /
        (Fintype.card (Col s) + (portRead (W.restricted s) : ℝ))))) := by
  classical
  let phase (y : Col s → ZMod 2) := ZMod.stdAddChar (weight y)
  obtain ⟨decode, hd, hc⟩ := bounded_decoder (fun y => (W.sketch s y, W.residue s b y)) phase
    (fun _ => AddChar.norm_apply _ _) (fun y z hyz => congrArg ZMod.stdAddChar
      (W.determines s b hw hJ hk h y z (Prod.mk.inj hyz).1 (Prod.mk.inj hyz).2))
  have cardinal : (Fintype.card (W.Heavy b → ZMod 6) : ℝ) = (6 : ℝ) ^ Fintype.card (W.Heavy b) := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← cardinal]
  apply decoder_count (W.sketch s) (W.residue s b) phase (fun u v => decode (u,v))
    (fun _ _ => hd _) hc
  intro χ w hw'
  obtain ⟨F, hF, eq⟩ := W.joint_mode s b χ
  simp_rw [eq]
  exact estimate _ F hF hm hL (W.sketch s) w hw'

end Wiring
end
end WiredThresholds
