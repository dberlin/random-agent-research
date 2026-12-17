module

public import Prices

@[expose] public section

/-! Ranks are real-valued to allow fractional prices; every strict increase costs at least one. -/
namespace AffineOrders
open Separate
open scoped Classical
noncomputable section
variable {L : Type} [Lattice L] [OrderBot L]

structure Rank (L : Type) [Lattice L] [OrderBot L] where
  d : L → ℝ
  zero : d ⊥ = 0
  gap : ∀ {x y}, x < y → d x + 1 ≤ d y
  modular : ∀ x y, d (x ⊓ y) + d (x ⊔ y) = d x + d y

namespace Rank
variable (r : Rank L) {F A B U : L}

theorem mono : Monotone r.d := by
  intro a b h
  rcases h.eq_or_lt with e|l
  · exact le_of_eq (congrArg _ e)
  · linarith [r.gap l]

def inc (F A : L) := r.d (F ⊔ A) - r.d F

def loss (F A B : L) := r.inc F A + r.inc F B - r.inc F (A ⊔ B)

theorem nn (F A : L) : 0 ≤ r.inc F A := sub_nonneg.mpr (r.mono le_sup_left)

theorem bounded (F A : L) : r.inc F A ≤ r.d A := by
  have h := r.mono (bot_le : ⊥ ≤ F ⊓ A)
  rw [r.zero] at h
  unfold inc; linarith [r.modular F A]

theorem unit (h : ¬ A ≤ F) : 1 ≤ r.inc F A := by
  have l : F < F ⊔ A := lt_of_le_of_ne le_sup_left fun e => h (le_sup_right.trans e.ge)
  unfold inc; linarith [r.gap l]

theorem intersection (F A B : L) : r.loss F A B = r.d ((F ⊔ A) ⊓ (F ⊔ B)) - r.d F := by
  have h := r.modular (F ⊔ A) (F ⊔ B)
  rw [sup_sup_sup_comm, sup_idem] at h
  unfold loss inc; linarith

theorem nonneg (F A B : L) : 0 ≤ r.loss F A B := by
  rw [r.intersection]; exact sub_nonneg.mpr (r.mono (le_inf le_sup_left le_sup_left))

theorem loss_mono (F A : L) (h : B ≤ U) : r.loss F A B ≤ r.loss F A U := by
  rw [r.intersection, r.intersection]
  exact sub_le_sub (r.mono (inf_le_inf le_rfl (sup_le_sup le_rfl h))) le_rfl

theorem loss_unit (h : r.loss F A B ≠ 0) : 1 ≤ r.loss F A B := by
  rw [r.intersection] at h ⊢
  have l : F < (F ⊔ A) ⊓ (F ⊔ B) := lt_of_le_of_ne (le_inf le_sup_left le_sup_left)
    (fun e => h (sub_eq_zero.mpr (congrArg _ e.symm)))
  linarith [r.gap l]

theorem loss_symm (F A B : L) : r.loss F A B = r.loss F B A := by
  rw [r.intersection, r.intersection, inf_comm]

theorem loss_drop (h : F ≤ B) (A : L) : r.loss F A B = r.inc F A - r.inc B A := by
  unfold loss inc
  rw [sup_comm A B, ← sup_assoc, sup_eq_right.mpr h]; ring

def scale (t : ℕ) (F U : L) := 20 * (t : ℝ) / max 1 (r.inc F U)

def charge (t : ℕ) (F A U : L) := r.scale t F U * r.loss F A U

theorem scale_nn (t : ℕ) (F U : L) : 0 ≤ r.scale t F U := by
  unfold scale; positivity

theorem cost (t : ℕ) (F A U : L) : r.charge t F A U ≤ 20 * t := by
  have h : r.loss F A U ≤ r.inc F U := by
    rw [r.intersection]
    exact sub_le_sub (r.mono inf_le_right) le_rfl
  unfold charge scale
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < max 1 (r.inc F U))).mpr
    (mul_le_mul_of_nonneg_left (h.trans (le_max_right _ _)) (by positivity))

/-- Supermodularity on the interval above the current flat. -/
def Super (F : L) (p : L → ℝ) := ∀ A B, F ≤ A → F ≤ B →
  p A + p B ≤ p (A ⊓ B) + p (A ⊔ B)

theorem super_charge (t : ℕ) (F U : L) : Super F (fun A => r.charge t F A U) := by
  intro A B a b
  have ab := le_inf a b
  have aj : F ≤ A ⊔ B := a.trans le_sup_left
  unfold charge
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (r.scale_nn t F U)
  simp only [intersection, sup_eq_right.mpr a, sup_eq_right.mpr b, sup_eq_right.mpr ab,
    sup_eq_right.mpr aj]
  have h := r.modular (A ⊓ (F ⊔ U)) (B ⊓ (F ⊔ U))
  have e : (A ⊓ (F ⊔ U)) ⊓ (B ⊓ (F ⊔ U)) = (A ⊓ B) ⊓ (F ⊔ U) := by
    rw [inf_inf_inf_comm, inf_idem]
  rw [e] at h
  have l : (A ⊓ (F ⊔ U)) ⊔ (B ⊓ (F ⊔ U)) ≤ (A ⊔ B) ⊓ (F ⊔ U) :=
    sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  linarith [r.mono l]

variable [Fintype L]

def price (t : ℕ) (F : L) (p : Law L) (A : L) := p.avg (r.charge t F A)

theorem price_mono (t : ℕ) (F : L) (p : Law L) : Monotone (r.price t F p) := by
  intro A B h
  apply p.mono; intro U
  unfold charge
  rw [r.loss_symm F A, r.loss_symm F B]
  exact mul_le_mul_of_nonneg_left (r.loss_mono F U h) (r.scale_nn t F U)

theorem price_above (t : ℕ) (F : L) (p : Law L) (A : L) : r.price t F p A ≤ 20*t :=
  (p.mono (r.cost t F A)).trans_eq (p.const _)

theorem super_price (t : ℕ) (F : L) (p : Law L) : Super F (r.price t F p) := by
  intro A B a b
  unfold price
  rw [← Law.add, ← Law.add]
  exact p.mono fun U => r.super_charge t F U A B a b

/-- No quotient types are needed: potentials are differences of one accumulated function. -/
structure Good (F : L) (g : L → ℝ) (t k : ℕ) : Prop where
  supermod : Super F g
  mono : Monotone g
  cap : ∀ A, F ≤ A → g A - g F ≤ r.d A - r.d F
  paid : ∀ B, r.d F + g B - g F ≤ 21 * t * k

def energy (F : L) (g : L → ℝ) (W : L) := 2 * r.inc F W - (g (F ⊔ W) - g F)

variable {r} {t k : ℕ} {g : L → ℝ}

omit [Fintype L] in
theorem Good.lower (h : r.Good F g t k) (W : L) : r.inc F W ≤ r.energy F g W := by
  unfold energy inc; linarith [h.cap _ (le_sup_left : F ≤ F ⊔ W)]

theorem Good.freeze (h : r.Good F g t k) (p : Law L) (V : L) (v : r.inc F V ≤ t) :
    ∃ A, F ⊔ V ≤ A ∧ r.Good A (fun B => g B + r.price t F p B) t (k+1) := by
  let H := fun B => g B + r.price t F p B
  let s := Finset.univ.filter (fun A => F ⊔ V ≤ A)
  obtain ⟨A,ha,best⟩ := Finset.exists_max_image s (fun B => H B - r.d B)
    ⟨F ⊔ V, by simp [s]⟩
  have fv : F ⊔ V ≤ A := (Finset.mem_filter.mp ha).2
  have fa := le_trans le_sup_left fv
  have m := r.price_mono t F p
  refine ⟨A, fv, ?_, ?_, ?_, ?_⟩
  · intro B C b c
    dsimp
    linarith [h.supermod B C (fa.trans b) (fa.trans c),
      r.super_price t F p B C (fa.trans b) (fa.trans c)]
  · exact fun _ _ l => add_le_add (h.mono l) (m l)
  · intro B b
    have z := best B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fv.trans b⟩)
    dsimp [H] at z ⊢; linarith
  · intro B
    have z := best (F ⊔ V) (by simp [s])
    dsimp [H] at z ⊢; push_cast
    unfold inc at v
    have n : 0 ≤ r.price t F p (F ⊔ V) := (p.const 0).symm.le.trans
      (p.mono fun U => mul_nonneg (r.scale_nn t F U) (r.nonneg F (F ⊔ V) U))
    linarith [h.paid B, h.mono (le_sup_left : F ≤ F ⊔ V), r.price_above t F p B]

theorem Good.drop (h : r.Good F g t k) (p : Law L) (fa : F ≤ A) (W : L)
    (pay : r.loss F W A = 0 → 1 ≤ r.price t F p W) :
    r.energy A (fun B => g B + r.price t F p B) W + 1 ≤ r.energy F g W := by
  have i := h.cap _ (le_inf (le_sup_left : F ≤ F ⊔ W) fa)
  have j := h.supermod (F ⊔ W) A le_sup_left fa
  have e : (F ⊔ W) ⊔ A = A ⊔ W := by rw [sup_comm F W, sup_assoc, sup_eq_right.mpr fa, sup_comm]
  rw [e] at j
  have l := r.intersection F W A
  rw [sup_eq_right.mpr fa] at l
  have d := r.loss_drop fa W
  unfold energy; dsimp
  by_cases z : r.loss F W A = 0
  · have meet : (F ⊔ W) ⊓ A = F := by
      by_contra ne
      have lt := lt_of_le_of_ne (le_inf (le_sup_left : F ≤ F ⊔ W) fa) (Ne.symm ne)
      linarith [r.gap lt]
    have a := r.super_price t F p (F ⊔ W) A le_sup_left fa
    rw [meet, e] at a
    have b : r.price t F p F = 0 := by
      unfold price
      have ee : r.charge t F F = fun _ => 0 := by
        funext U; simp [charge, intersection]
      rw [ee, p.const]
    linarith [pay z, r.price_mono t F p (le_sup_right : W ≤ F ⊔ W)]
  · linarith [r.loss_unit z, r.price_mono t F p (le_sup_left : A ≤ A ⊔ W)]

#print axioms Good.freeze
#print axioms Good.drop
end Rank
end
end AffineOrders
