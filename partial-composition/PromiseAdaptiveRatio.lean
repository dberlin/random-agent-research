module

public import PromiseAdaptivePhysical

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open Weighted ProductLaw FractionalPacking ParityReset
open WeightedRounding (tensor)
variable {I : Type} [Fintype I] {w : I → ℕ} {D j : ℕ} {p : Cube I → ℝ}


variable {b : I → ℕ} {H : ℝ} {h : ℕ → ℝ}

structure Ratios (w b : I → ℕ) (p : Cube I → ℝ) (H : ℝ) (h : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ H
  band : ∀ j ∈ bands w p, 0 ≤ h j ∧ h j ≤ H
  covers : ∀ i ∈ used p, (b i:ℝ) ≤ h (slot w i)*w i

/-- The empty maximum convention includes constant and empty promises. -/
def maxZero {A : Type} (s : Finset A) (u : A → ℝ) :=
  (insert 0 (s.image u)).max' (insert_nonempty ..)

lemma maxZero_nn {A : Type} (s : Finset A) (u : A → ℝ) : 0 ≤ maxZero s u :=
  le_max' _ _ (mem_insert_self ..)

lemma maxZero_hit {A : Type} (s : Finset A) (u : A → ℝ) {a : A} (e : a ∈ s) : u a ≤ maxZero s u :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem u e))

def ratio (w b : I → ℕ) (p : Cube I → ℝ) (j : ℕ) :=
  maxZero (band w (used p) j) fun i => (b i:ℝ)/w i

def height (w b : I → ℕ) (p : Cube I → ℝ) := maxZero (bands w p) (ratio w b p)

theorem exact_ratios (hw : ∀ i, 0 < w i) (p : Cube I → ℝ) (b : I → ℕ) :
    Ratios w b p (height w b p) (ratio w b p) := by
  refine ⟨maxZero_nn ..,fun j hj => ⟨maxZero_nn ..,maxZero_hit _ _ hj⟩,?_⟩
  intro i hi
  apply (div_le_iff₀ (Nat.cast_pos.mpr (hw i))).mp
  exact maxZero_hit (Adaptive.band w (used p) (slot w i)) (fun a => (b a:ℝ)/w a)
    (a:=i) (mem_filter.mpr ⟨hi,rfl⟩)

lemma Ratios.base (r : Ratios w b p H h) (hp : Budget w bit D p) : (baseCost p b:ℝ) ≤ H*D := by
  have h0 := r.nonneg
  by_cases e : (active p).Nonempty
  · obtain ⟨S,hS,v⟩ := exists_mem_eq_sup _ e (fun S => ∑ i ∈ S, b i)
    rw [baseCost,v,Nat.cast_sum]
    calc
      _ ≤ ∑ i ∈ S, H*(w i:ℝ) := by
        apply sum_le_sum
        intro i hi
        exact (r.covers i (in_used hS hi)).trans (mul_le_mul_of_nonneg_right
          (r.band _ (participates w hS i hi)).2 (Nat.cast_nonneg _))
      _ ≤ H*D := by
        rw [← mul_sum,← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (JointProfile.support_cost hp hS)) h0
  have z : baseCost p b = 0 := by simp [baseCost,not_nonempty_iff_eq_empty.mp e]
  rw [z,Nat.cast_zero]
  positivity

lemma Ratios.peak_bound (r : Ratios w b p H h) (hj : j ∈ bands w p) :
    (peak w p b j:ℝ) ≤ h j*(2*2^j) := by
  obtain ⟨i,hi,eq⟩ := mem_image.mp hj
  have e : (Adaptive.band w (used p) j).Nonempty := ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
  obtain ⟨a,ha,v⟩ := exists_mem_eq_sup _ e b
  obtain ⟨live,at_j⟩ := mem_filter.mp ha
  rw [peak,v]
  have t := r.covers a live
  rw [at_j] at t
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ (r.band j (mem_image.mpr ⟨i,hi,eq⟩)).1
  have u := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w a)
  change w a < 2^(slot w a+1) at u
  rw [at_j,pow_succ'] at u
  exact_mod_cast u.le

end PartialComposition.Adaptive
