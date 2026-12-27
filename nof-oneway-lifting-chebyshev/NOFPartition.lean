module

public import NOFCore

@[expose] public section
noncomputable section
open Finset Classical
namespace NOF

/-- Standard strong duality for a finite feasible LP with unit costs,
equality rows and lower-bound rows. Boundedness follows from nonnegativity. -/
def FiniteLPDuality : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    (A : I → K → ℝ) (B : J → K → ℝ) (b : J → ℝ),
    let feasible := fun w : K → ℝ => (∀ k, 0 ≤ w k) ∧
      (∀ i, ∑ k, w k * A i k = 1) ∧ (∀ j, b j ≤ ∑ k, w k * B j k)
    (∃ w, feasible w) → ∃ (w : K → ℝ) (ψ : I → ℝ) (μ : J → ℝ), feasible w ∧ (∀ j, 0 ≤ μ j) ∧
      (∀ k, (∑ i, ψ i * A i k) + ∑ j, μ j * B j k ≤ 1) ∧
      (∑ k, w k) = (∑ i, ψ i) + ∑ j, μ j * b j

variable {Y X I : Type} {ε V : ℝ} {c : ℕ}
abbrev Col (Y X : Type) := (X → Bool) × (Y → Bool)

/-- The box formulation from the paper. -/
structure Box [Fintype X] (f : Task Y X) (ε : ℝ) where
  W : (X → Bool) → ℝ
  w : (X → Bool) → Y → ℝ
  pos : ∀ h, 0 ≤ W h
  range_w : ∀ h y, 0 ≤ w h y ∧ w h y ≤ W h
  total : ∀ y, ∑ h, w h y = 1
  good : ∀ y x, f.dom y x = true → 1 - ε ≤ ∑ h, w h y * hit (h x) (f.bit y x)

def prt [Fintype X] (f : Task Y X) (ε : ℝ) := sInf (Set.range fun p : Box f ε => ∑ h, p.W h)

theorem prt_le [Fintype X] {f : Task Y X} (p : Box f ε) : prt f ε ≤ ∑ h, p.W h := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_range_self p)
  rintro _ ⟨q,rfl⟩
  exact sum_nonneg fun i _ => q.pos i

/-- A weighted list of partial answers. Splitting the same answer into
several columns does not change its price. -/
structure Columns [Fintype I] (f : Task Y X) (ε : ℝ) (a : I → Col Y X) (w : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  total : ∀ y, ∑ i, w i * ind ((a i).2 y) = 1
  good : ∀ y x, f.dom y x = true →
    1 - ε ≤ ∑ i, w i * ind ((a i).2 y) * hit ((a i).1 x) (f.bit y x)

variable [Fintype X] {f : Task Y X}

theorem Columns.box [Fintype I] {a : I → Col Y X} {w : I → ℝ} (p : Columns f ε a w) :
    ∃ P : Box f ε, (∑ h, P.W h) = ∑ i, w i := by
  let P : Box f ε := {
    W := fun h => ∑ i, if (a i).1 = h then w i else 0
    w := fun h y => ∑ i, if (a i).1 = h then w i * ind ((a i).2 y) else 0
    pos := fun _ => sum_nonneg fun i _ => by split; exact p.pos i; exact le_rfl
    range_w := fun _ _ => ⟨sum_nonneg fun i _ => by
      split; exact mul_nonneg (p.pos _) (ind_nonneg _); exact le_rfl,
      sum_le_sum fun i _ => by split; exact mul_le_of_le_one_right (p.pos _) (ind_le _); exact le_rfl⟩
    total := fun y => by rw [sum_comm]; simpa using p.total y
    good := fun y x hy => by
      simp only [sum_mul, ite_mul, zero_mul]; rw [sum_comm]; simpa using p.good y x hy }
  refine ⟨P, ?_⟩
  dsimp [P]
  rw [sum_comm]; simp

theorem Columns.bound [Fintype I] {a : I → Col Y X} {w : I → ℝ} (p : Columns f ε a w) :
    prt f ε ≤ ∑ i, w i := by
  obtain ⟨P,hP⟩ := p.box
  exact (prt_le P).trans_eq hP

theorem alice_bound (p : Alice f ε c) : prt f ε ≤ 2^c := by
  obtain ⟨I,i,d,π,good⟩ := p
  let a : I × Fin (2^c) → Col Y X := fun z =>
    ((π z.1).reply z.2, fun y => decide ((π z.1).send y = z.2))
  have h : Columns f ε a (fun z => d.p z.1) := by
    refine ⟨fun _ => d.pos _, fun y => ?_, fun y x hy => ?_⟩
    · simp [a, Fintype.sum_prod_type, ind, d.total]
    · simpa [a, Fintype.sum_prod_type, ind, mul_ite, ite_mul, Law.E, One.out] using good y x hy
  simpa [Fintype.sum_prod_type, ← mul_sum, d.total] using h.bound

variable [Fintype Y]

theorem sender_bound (f : Task Y X) (hε : 0 ≤ ε) : prt f ε ≤ Fintype.card Y := by
  have h : Columns f ε (fun y => (f.bit y,fun z => decide (z = y))) (fun _ : Y => 1) := by
    refine ⟨by simp, fun _ => by simp [ind], fun y x _ => ?_⟩
    simpa [ind, ite_mul] using sub_le_self (1 : ℝ) hε
  simpa using h.bound

/-- Dual variables extended by zero on undefined inputs, displayed with
receiver-major summation to make the lifting calculation transparent. -/
structure Dual (f : Task Y X) where
  ψ : Y → ℝ
  μ : X → Y → ℝ
  pos : ∀ x y, 0 ≤ μ x y
  off : ∀ x y, f.dom y x = false → μ x y = 0
  test : ∀ (s : Y → Bool) (h : X → Bool),
    (∑ y, ψ y * ind (s y)) + ∑ x, ∑ y, μ x y * ind (s y) * hit (h x) (f.bit y x) ≤ 1

namespace Dual
variable (d : Dual f)

def mass := ∑ x, ∑ y, d.μ x y
def value (ε : ℝ) := (∑ y, d.ψ y) + (1 - ε) * d.mass

theorem mass_nn : 0 ≤ d.mass := sum_nonneg fun _ _ => sum_nonneg fun _ _ => d.pos _ _

theorem positive_parts (h : X → Bool) :
    ∑ y, max 0 (d.ψ y + ∑ x, d.μ x y * hit (h x) (f.bit y x)) ≤ 1 := by
  let t := fun y => d.ψ y + ∑ x, d.μ x y * hit (h x) (f.bit y x)
  apply le_trans _ (d.test (fun y => decide (0 ≤ t y)) h)
  rw [sum_comm (f := fun x y => d.μ x y * _ * _), ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases ht : 0 ≤ t y
  · simp [ind, ht, max_eq_right (show 0 ≤ d.ψ y + _ from ht)]
  · simp [ind, ht, max_eq_left (show d.ψ y + _ ≤ 0 from (not_le.mp ht).le)]

theorem weak (p : Box f ε) : d.value ε ≤ ∑ h, p.W h := by
  calc
    _ ≤ (∑ y, d.ψ y * ∑ h, p.w h y) +
        ∑ x, ∑ y, d.μ x y * ∑ h, p.w h y * hit (h x) (f.bit y x) := by
      simp only [value, mass, p.total, mul_one, mul_sum]
      gcongr with x _ y _
      rw [mul_comm]
      cases he : f.dom y x with
      | false => simp [d.off x y he]
      | true => simpa only [mul_sum] using mul_le_mul_of_nonneg_left (p.good y x he) (d.pos x y)
    _ = ∑ h, ∑ y, (d.ψ y + ∑ x, d.μ x y * hit (h x) (f.bit y x)) * p.w h y := by
      simp only [mul_sum, sum_mul, add_mul, sum_add_distrib]
      congr 1
      · rw [sum_comm]
      · rw [sum_comm, sum_comm (f := fun h y => ∑ x, d.μ x y * hit (h x) (f.bit y x) * p.w h y)]
        apply sum_congr rfl; intro y _
        rw [sum_comm]
        apply sum_congr rfl; intro h _
        apply sum_congr rfl; intro x _; ring
    _ ≤ ∑ h, p.W h := by
      apply sum_le_sum; intro h _
      apply le_trans _ (mul_le_of_le_one_left (p.pos h) (d.positive_parts h))
      rw [sum_mul]
      exact sum_le_sum fun y _ => mul_le_mul (le_max_right _ _) (p.range_w h y).2
        (p.range_w h y).1 (le_max_left _ _)
end Dual

/-- Applying finite strong duality to the incidence matrix of the columns.
Weak duality for the original box LP proves equality, without any assumed
relationship between the two formulations. -/
theorem optimum (lp : FiniteLPDuality) (f : Task Y X) (hε : 0 ≤ ε) :
    ∃ (w : Col Y X → ℝ) (d : Dual f), Columns f ε id w ∧
      (∑ a, w a) = prt f ε ∧ d.value ε = prt f ε := by
  let A := fun (y : Y) (a : Col Y X) => ind (a.2 y)
  let B := fun (z : X × Y) (a : Col Y X) => ind (f.dom z.2 z.1) *
    (A z.2 a * hit (a.1 z.1) (f.bit z.2 z.1))
  let b := fun z : X × Y => ind (f.dom z.2 z.1) * (1 - ε)
  let row := fun y : Y => (f.bit y, fun z : Y => decide (z = y))
  let w₀ := fun a : Col Y X => ∑ y, if row y = a then (1 : ℝ) else 0
  have ev (t : Col Y X → ℝ) : ∑ a, w₀ a * t a = ∑ y, t (row y) := by
    simp only [w₀, sum_mul, ite_mul, one_mul, zero_mul]; rw [sum_comm]; simp
  have H := lp Y (X × Y) (Col Y X) A B b
  obtain ⟨w,ψ,μ,⟨hw,hw₁,hw₂⟩,hμ,test,eq⟩ := H (by
    refine ⟨w₀, fun _ => sum_nonneg fun _ _ => by split <;> norm_num, fun y => ?_, ?_⟩
    · rw [ev]; simp [row, A, ind]
    · rintro ⟨x,y⟩
      rw [ev]
      cases he : f.dom y x <;> simp [row, b, A, B, ind, he, ite_mul, hε])
  have col : Columns f ε id w := by
    refine ⟨hw, hw₁, fun y x he => ?_⟩
    simpa [b, B, A, he, ind, mul_assoc] using hw₂ (x,y)
  let d : Dual f := {
    ψ := ψ
    μ := fun x y => μ (x,y) * ind (f.dom y x)
    pos := fun _ _ => mul_nonneg (hμ _) (ind_nonneg _)
    off := fun _ _ he => by simp [he, ind]
    test := fun s h => by simpa [Fintype.sum_prod_type, A, B, mul_assoc] using test (h,s) }
  have v : (∑ a, w a) = d.value ε := by
    rw [eq, Dual.value, Dual.mass, Fintype.sum_prod_type, mul_comm (1 - ε)]
    simp only [d, b, sum_mul, mul_assoc]
  have e : (∑ a, w a) = prt f ε := by
    refine le_antisymm (le_csInf ?_ ?_) col.bound
    · obtain ⟨p,_⟩ := col.box
      exact ⟨_, Set.mem_range_self p⟩
    · rintro _ ⟨p,rfl⟩; rw [v]; exact d.weak p
  exact ⟨w,d,col,e,v.symm.trans e⟩

theorem one_le_prt [Nonempty Y] (lp : FiniteLPDuality) (f : Task Y X) (hε : 0 ≤ ε) :
    1 ≤ prt f ε := by
  obtain ⟨w,_,p,e,_⟩ := optimum lp f hε
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [← e, ← p.total y]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (p.pos i) (ind_le _)

/-- One public proposal, followed on rejection by the old protocol. -/
def propose {n : ℕ} (a : Col Y X) (p : One Y X n) : One Y X (n+1) where
  send y := if a.2 y then 0 else (p.send y).succ
  reply m := Fin.cases a.1 p.reply m

omit [Fintype X] [Fintype Y] in
theorem propose_eval {n : ℕ} (a : Col Y X) (p : One Y X n) (y : Y) (x : X) (b : Bool) :
    hit ((propose a p).out y x) b = ind (a.2 y) * hit (a.1 x) b +
      (1 - ind (a.2 y)) * hit (p.out y x) b := by
  cases h : a.2 y <;> simp [propose, One.out, h, ind]

theorem sample [Nonempty Y] (lp : FiniteLPDuality) (f : Task Y X) (hε : 0 ≤ ε) (n : ℕ) :
    Public (One Y X (n+1)) One.out f (ε + (1 - 1 / prt f ε)^n) := by
  let V := prt f ε
  have hv : 1 ≤ V := one_le_prt lp f hε
  have hv' : 0 < V := by linarith
  obtain ⟨w,_,p,ew,_⟩ := optimum lp f hε
  let d : Law (Col Y X) := ⟨fun a => w a / V, fun _ => div_nonneg (p.pos _) hv'.le,
    by rw [← sum_div, ew]; exact div_self hv'.ne'⟩
  have scale (t : Col Y X → ℝ) : d.E t = (∑ a, w a * t a) / V := by
    simp only [d, Law.E, div_mul_eq_mul_div, sum_div]
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, Law.point, fun _ => ⟨fun _ => 0,fun _ _ => false⟩, ?_⟩
    intro y x _
    rw [Law.const, pow_zero]
    exact le_trans (by linarith : 1 - (ε + 1) ≤ 0) (ind_nonneg _)
  | succ n ih =>
    obtain ⟨I,i,e,π,good⟩ := ih
    refine ⟨Col Y X × I,inferInstance,d.prod e,fun z => propose z.1 (π z.2), ?_⟩
    intro y x hy
    have ha : d.E (fun a => ind (a.2 y)) = 1 / V := by rw [scale]; exact congrArg (· / V) (p.total y)
    have hb : (1 - ε) / V ≤ d.E (fun a => ind (a.2 y) * hit (a.1 x) (f.bit y x)) := by
      rw [scale]; apply div_le_div_of_nonneg_right _ hv'.le
      simpa only [id, mul_assoc] using p.good y x hy
    have hc : 0 ≤ 1 - 1 / V := sub_nonneg.mpr ((div_le_one hv').mpr hv)
    have he := mul_le_mul_of_nonneg_left (good y x hy) hc
    rw [Law.E_prod]
    simp only [propose_eval, Law.add, Law.const, Law.scale]
    conv_rhs =>
      arg 2
      arg 2
      ext a
      rw [mul_comm]
    rw [Law.scale, Law.sub, Law.const, ha]
    change 1 - (ε + (1 - 1 / V) ^ (n+1)) ≤ _
    rw [pow_succ]
    have eq : (1 - ε) / V = (1 - ε) * (1 / V) := by ring
    rw [eq] at hb
    change (1 - 1 / V) * (1 - (ε + (1 - 1 / V)^n)) ≤ _ at he
    linarith only [he, hb]

omit [Fintype X] [Fintype Y] in
theorem reindex {n m : ℕ} {e : ℝ} (p : Public (One Y X n) One.out f ε)
    (h : n ≤ m) (he : ε ≤ e) : Public (One Y X m) One.out f e := by
  obtain ⟨I,i,d,π,good⟩ := p
  let q : I → One Y X m := fun j => ⟨fun y => Fin.castLE h ((π j).send y),
    fun a => if h' : a.val < n then (π j).reply ⟨a.val,h'⟩ else fun _ => false⟩
  refine ⟨I,i,d,q,fun y x hx => le_trans (sub_le_sub_left he 1) ?_⟩
  simpa [q,One.out] using good y x hx

theorem sample_cost [Nonempty Y] (lp : FiniteLPDuality) (f : Task Y X) (hε : 0 ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (ht : prt f ε * Real.log (1 / δ) ≤ n)
    (hc : n + 1 ≤ 2^c) : R f (ε + δ) ≤ c := by
  have hv := one_le_prt lp f hε
  have hv' : 0 < prt f ε := by linarith
  refine cost_le (P := Alice f (ε + δ)) (reindex (sample lp f hε n) hc ?_)
  apply add_le_add_right
  calc
    _ ≤ Real.exp (-(1 / prt f ε)) ^ n := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hv').mpr hv))
      linarith [Real.add_one_le_exp (-(1 / prt f ε))]
    _ ≤ δ := by
      rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le hδ]
      rw [one_div, Real.log_inv] at ht
      rw [show (n : ℝ) * -(1 / prt f ε) = -(n : ℝ) / prt f ε by ring, div_le_iff₀ hv']
      linarith

end NOF
