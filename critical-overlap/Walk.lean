module
public import Packing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical

/-- Positive steps mean more headroom below the upper barrier. -/
structure Walk (α : Type) [Fintype α] where
  w : α → ℝ
  z : α → ℝ
  nonneg : ∀ x, 0 ≤ w x
  norm : ∑ x, w x = 1
  centered : ∑ x, w x * z x = 0
  spread : 0 < ∑ x, w x * z x ^ 2

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

def mean (f : α → ℝ) : ℝ := ∑ x, p.w x * f x

def avg (n : ℕ) (f : (Fin n → α) → ℝ) : ℝ := ∑ x, (∏ i, p.w (x i)) * f x

def pos (n : ℕ) (x : Fin n → α) := ∑ i, p.z (x i)

def above (n : ℕ) (h : ℝ) (x : Fin n → α) :=
  ∀ t : Fin (n+1), 0 ≤ h + ∑ i : Fin n with i.val < t.val, p.z (x i)

def alive (n : ℕ) (h : ℝ) (x : Fin n → α) : ℝ := if p.above n h x then 1 else 0

def survive (n : ℕ) (h : ℝ) := p.avg n (p.alive n h)

def killed (n : ℕ) (h : ℝ) (k : ℕ) :=
  p.avg n fun x => p.alive n h x * (h + p.pos n x)^k

lemma avg_mono {n : ℕ} {f g : (Fin n → α) → ℝ} (hf : ∀ x, f x ≤ g x) :
    p.avg n f ≤ p.avg n g := sum_le_sum fun x _ =>
  mul_le_mul_of_nonneg_left (hf x) (prod_nonneg fun _ _ => p.nonneg _)

@[simp] lemma avg_const (n : ℕ) (c : ℝ) : p.avg n (fun _ => c) = c := by
  rw [avg,← sum_mul,← Fintype.prod_sum (fun _ : Fin n => p.w)]
  simp [p.norm]

lemma avg_add (n : ℕ) (f g : (Fin n → α) → ℝ) :
    p.avg n (fun x => f x + g x) = p.avg n f + p.avg n g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_mul (n : ℕ) (c : ℝ) (f : (Fin n → α) → ℝ) :
    p.avg n (fun x => c * f x) = c * p.avg n f := by
  unfold avg; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma avg_succ (n : ℕ) (f : (Fin (n+1) → α) → ℝ) : p.avg (n+1) f =
    p.mean (fun a => p.avg n (fun x => f (Fin.cons a x))) := by
  unfold avg mean
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
  change (∏ i, p.w ((Fin.cons a x : Fin (n+1) → α) i)) * f (Fin.cons a x) = _
  rw [Fin.prod_univ_succ]; simp [mul_assoc]

@[simp] lemma pos_cons (n : ℕ) (a : α) (x : Fin n → α) :
    p.pos (n+1) (Fin.cons a x) = p.z a + p.pos n x := by
  rw [pos,Fin.sum_univ_succ]; simp [pos]

lemma above_cons (n : ℕ) (h : ℝ) (a : α) (x : Fin n → α) :
    p.above (n+1) h (Fin.cons a x) ↔ 0 ≤ h ∧ p.above n (h + p.z a) x := by
  unfold above
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero,Nat.not_lt_zero,filter_false,sum_empty,add_zero]
  apply and_congr_right; intro _
  refine forall_congr' fun t => ?_
  rw [sum_filter,Fin.sum_univ_succ,sum_filter]
  simp [add_assoc]

lemma alive_cons (n : ℕ) {h : ℝ} (hh : 0 ≤ h) (a : α) (x : Fin n → α) :
    p.alive (n+1) h (Fin.cons a x) = p.alive n (h + p.z a) x := by
  simp [alive,above_cons,hh]

end Walk
end
end CriticalOverlap
