module

public import Binary
public import Witness
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace VC
noncomputable section
open Finset Real

private theorem pair_sum {I : Type} [Fintype I] {k a b : ℝ} (hk : 4 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : I → ℝ)
    (hf : ∑ i, (f i)^2 ≤ a^2) (hg : ∑ i, (g i)^2 ≤ b^2) :
    ∑ i, pair k (f i) (g i) ≤ pair k a b := by
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  have hu : (∑ i, f i * g i) ≤ a*b := by
    have h' := h.trans (mul_le_mul hf hg (by positivity) (by positivity))
    rw [← mul_pow] at h'
    exact le_of_sq_le_sq h' (by positivity)
  have eq (x y : ℝ) : pair k x y = (k+4)*(x^2+y^2)+2*(k-4)*(x*y) := by unfold pair; ring
  simp only [eq, sum_add_distrib, ← mul_sum]
  have hc : 0 ≤ k-4 := by linarith
  gcongr

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Columns (k n : ℕ) := Fin n → Option (Fin k)

def tile {k : ℕ} (x : Bool) (y : Option (Fin k)) : ℝ :=
  match y with
  | none => if x then -2 else 2
  | some _ => 1

def legal {k : ℕ} (x : Bool) (y : Option (Fin k)) : ℝ :=
  match y with
  | none => if x then 0 else 2
  | some _ => 1

def Apart {k n : ℕ} (x : Cube n) (y : Columns k n) := ∀ i, y i = none → x i = false

def cons {n : ℕ} {I : Type} (a : I) (x : Fin n → I) : Fin (n+1) → I :=
  Fin.cons (α := fun _ => I) a x

theorem sum_cube {n : ℕ} {I : Type} [Fintype I] (f : (Fin (n+1) → I) → ℝ) :
    ∑ x, f x = ∑ a, ∑ x : Fin n → I, f (cons a x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp f, Fintype.sum_prod_type]; rfl

variable {k n : ℕ} {q δ : ℝ}

def mass (s : Cube n → Bool) := ∑ x, if s x then (1:ℝ) else 0

def row (s : Cube n → Bool) (y : Columns k n) :=
  ∑ x, if s x then tensor n tile x y else 0

def half (s : Cube (n+1) → Bool) (a : Bool) (x : Cube n) := s (cons a x)

theorem split_row (s : Cube (n+1) → Bool) (b : Option (Fin k)) (y : Columns k n) :
    row s (cons b y) = tile true b * row (half s true) y + tile false b * row (half s false) y := by
  unfold row
  rw [sum_cube, Fintype.sum_bool, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun x _ => ?_ <;>
    simp only [half, tensor, Fin.prod_univ_succ, cons, Fin.cons_zero, Fin.cons_succ] <;>
    split <;> simp [*]

theorem split_energy (s : Cube (n+1) → Bool) :
    (∑ y : Columns k (n+1), (row s y)^2) =
    ∑ y : Columns k n, pair k (row (half s true) y) (row (half s false) y) := by
  rw [sum_cube, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_option]
  simp [split_row, tile, pair]; ring

def base (k : ℕ) (δ : ℝ) := (k:ℝ) * ((2:ℝ)^δ)^2

theorem disj_energy (hd : 0 ≤ δ) (ht : q+δ = 1) (hd' : 2*δ ≤ 1)
    (hk : 4 ≤ (k:ℝ)) (hkd : 16 ≤ (k:ℝ)*δ) (s : Cube n → Bool) :
    (∑ y : Columns k n, (row s y)^2) ≤ base k δ ^ n * ((mass s)^q)^2 := by
  induction n with
  | zero =>
    have hq : 0 < q := by linarith
    simp only [row, mass, tensor, Fintype.sum_unique, prod_empty, univ_eq_empty, pow_zero, one_mul]
    split <;> simp [Real.zero_rpow hq.ne']
  | succ n ih =>
    let t := √(base k δ ^ n)
    let a := mass (half s true)
    let b := mass (half s false)
    have hp : 0 ≤ base k δ ^ n := by unfold base; positivity
    have te : t^2 = base k δ ^ n := sq_sqrt hp
    have ha : 0 ≤ a := by unfold a mass; exact sum_nonneg fun _ _ => by split <;> norm_num
    have hb : 0 ≤ b := by unfold b mass; exact sum_nonneg fun _ _ => by split <;> norm_num
    have he : mass s = a+b := by unfold mass; rw [sum_cube, Fintype.sum_bool]; rfl
    rw [split_energy, he]
    have h := pair_sum hk (show 0 ≤ a^q*t by unfold t; positivity) (show 0 ≤ b^q*t by unfold t; positivity)
      (fun y : Columns k n => row (half s true) y) (fun y => row (half s false) y)
      (by rw [mul_pow, te, mul_comm]; exact ih _) (by rw [mul_pow, te, mul_comm]; exact ih _)
    rw [pair_scale, te] at h
    refine h.trans ((mul_le_mul_of_nonneg_right (binary_energy ha hb hd ht hd' hk hkd) hp).trans_eq ?_)
    rw [pow_succ]; unfold base; ring

theorem disj_bound (n : ℕ) (hd : 0 ≤ δ) (ht : q+δ = 1) (hd' : 2*δ ≤ 1)
    (hk : 4 ≤ (k:ℝ)) (hkd : 16 ≤ (k:ℝ)*δ) :
    Bound (tensor n (tile (k := k))) q (√(base k δ ^ n)) := by
  apply energy_bound (sqrt_nonneg _)
  intro A
  rw [sq_sqrt (by unfold base; positivity)]
  have h := disj_energy hd ht hd' hk hkd (fun x => decide (x ∈ A))
  simpa only [row, mass, decide_eq_true_eq, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, mul_one] using h

theorem legal_mass (n k : ℕ) :
    rect univ univ (tensor n (legal (k := k))) = (2*((k:ℝ)+1))^n := by
  induction n with
  | zero => simp [rect, tensor]
  | succ n ih =>
    have ev (a : Bool) (x : Cube n) (b : Option (Fin k)) (y : Columns k n) :
        tensor (n+1) legal (cons a x) (cons b y) = legal a b * tensor n legal x y := by
      simp [tensor, cons, Fin.prod_univ_succ]
    unfold rect at *
    rw [sum_cube]
    simp_rw [sum_cube (n := n) (I := Option (Fin k)), ev, ← mul_sum]
    simp only [Fintype.sum_bool, Fintype.sum_option, legal, ite_true, Bool.false_eq_true, ite_false,
      zero_mul, zero_add, one_mul, sum_const, card_univ, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_ofNat, nsmul_eq_mul,
      sum_add_distrib, ← mul_sum, ih]
    rw [pow_succ]; ring
end
end VC
