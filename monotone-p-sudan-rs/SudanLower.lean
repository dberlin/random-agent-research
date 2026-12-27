module
public import SudanRestrict
public import SudanTail

@[expose] public section
noncomputable section
open Finset Real Sudan.Binary
open scoped Classical
namespace Sudan

def sizeFloor (ℓ : ℕ) : ℝ := (16:ℝ)^ℓ/10
def tuning (δ : ℝ) : ℝ := max 16 (⌈2/δ⌉₊ : ℝ)
def trunc (ℓ : ℕ) (B : ℝ) := ⌊16*ℓ/B⌋₊
def threshold (ℓ : ℕ) (δ : ℝ) := δ/2 * (tuning δ)^(trunc ℓ (tuning δ))
def tail (Q : ℕ) := 2*exp (-((Q:ℝ)*log Q)/8)

variable {C N : ℕ}
namespace Large
variable (h : Large C N)
include h

theorem balanced {B : ℝ} (lo : 16 ≤ B) (hi : B ≤ 16*width C N) :
    Balance C (order N) (width C N) (trunc (width C N) B) B := by
  have b : 0 < B := by linarith
  have one : 1 ≤ 16*(width C N:ℝ)/B := (one_le_div b).mpr hi
  exact ⟨h.c,lo,hi,by have := h.room; omega,
    (Nat.le_floor (by simpa using one : ((1:ℕ):ℝ) ≤ _)),
    (le_div_iff₀ b).mp (Nat.floor_le (by positivity)),h.scale⟩

theorem primary : Balance C (order N) (width C N) (width C N) 16 := by
  have i := h.wide
  have r : (16:ℝ) ≤ width C N := by exact_mod_cast i
  exact ⟨h.c,le_rfl,by linarith,by have := h.room; omega,by omega,by rw [mul_comm],h.scale⟩

theorem bias_exists : ∃ D : Law (Finset (Grid (F N))), ProductLaw (bias (width C N)) D :=
  product_exists h.primary.range_bias.1.le h.primary.range_bias.2.le

theorem small_no {D : Law (Finset (Grid (F N)))} (hy : ProductLaw (bias (width C N)) D) :
    (D.map (pad h.n)).pr (fGS C) ≤ tail (order N) := by
  rw [negatives h.active]
  refine rare (Binary.size h.n) (by have := h.wide; omega) (by have := h.room; omega) h.cap ?_ hy
  have hc : (1:ℝ) ≤ C := by exact_mod_cast h.c.le
  have l : 0 ≤ log (order N) := by linarith [h.logQ.1]
  refine le_trans ?_ h.scale
  gcongr
  linarith

theorem sparse : tail (order N) ≤ 1/16 := by
  have i : (16:ℝ) ≤ width C N := by exact_mod_cast h.wide
  exact h.rare_le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))

theorem rate_pos : 0 < rate N := by
  have hn := h.n
  have hl : 0 < log N := lt_of_lt_of_le (by have := h.w; positivity) h.logN
  unfold rate; positivity

theorem exp_rate : exp (rate N / factor C) ≤ sizeFloor (width C N) := by
  have hc := h.c
  have fp : 0 < factor C := by unfold factor; positivity
  have hl : (16:ℝ) ≤ width C N := by exact_mod_cast h.wide
  have h16 : 2 ≤ log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num; linarith [log_two_gt_d9]
  have a : rate N / factor C ≤ width C N := (div_le_iff₀ fp).mpr (by rw [mul_comm]; exact h.rate_le)
  rw [sizeFloor,← log_le_log_iff (exp_pos _) (by positivity), log_exp,log_div (by positivity) (by norm_num),log_pow]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

end Large

variable {D : Law (Finset (Grid (F N)))} {s : ℝ}

def Computes (n : ℕ) (P : Table (Fin N)) := Realizes n P

/-- Worst-case lower bound, with all padding bits and arbitrary output threshold. -/
theorem worst_case (rob : RobustSunflower C) (h : Large C N) {n : ℕ} (c : Computes n (fGS C (N := N))) :
    sizeFloor (width C N) ≤ n := by
  obtain ⟨Y,hy⟩ := h.bias_exists
  obtain ⟨f,c,τ,e⟩ := c
  have g := deterministic_gap h.primary rob h.active hy c τ
  rw [← e,positives_all h.active] at g
  have m := (h.small_no hy).trans h.sparse
  rw [sizeFloor,div_le_iff₀ (by norm_num : (0:ℝ)<10)]
  have a : 1/10 ≤ (n:ℝ)*(1/16^width C N) := by linarith
  rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at a
  linarith

theorem worst_boolean (rob : RobustSunflower C) (h : Large C N) {n : ℕ} {f : Signal (Fin N)}
    (c : BoolCircuit n f) (eq : ∀ x, fGS C x ↔ 1 ≤ f x) : sizeFloor (width C N) ≤ n :=
  worst_case rob h ⟨f,c.real,1,funext fun x => propext (eq x)⟩

/-- Theorem 2(1), including a concrete upper bound on the o(1) remainder. -/
theorem randomized (rob : RobustSunflower C) (h : Large C N) (hy : ProductLaw (bias (width C N)) D)
    (R : Randomized (Fin N) s) (small : s < sizeFloor (width C N)) :
    R.avg (positives h.active) - R.avg (D.map (pad h.n)) ≤ 1/6 ∧
    (¬∀ x, (fGS C x → 2/3 ≤ R.accept x) ∧ (¬fGS C x → R.accept x ≤ 1/3)) ∧
    R.agreement (fGS C) (positives h.active) (D.map (pad h.n)) ≤ 1/2+1/12+tail (order N)/2 := by
  have e := h.small_no hy
  have a : s*(1/16^width C N) ≤ 1/10 := by
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    unfold sizeFloor at small
    linarith
  have g := randomized_gap h.primary rob h.active hy R
  refine ⟨by linarith,?_,?_⟩
  · intro correct
    have r := R.error_gap (fGS C) _ (D.map (pad h.n)) (positives_all h.active) correct
    linarith [h.sparse]
  · linarith [R.score (fGS C) _ (D.map (pad h.n)) (positives_all h.active)]

theorem tuning_bounds {δ : ℝ} (hδ : 0 < δ) (hi : δ ≤ 1/2) :
    16 ≤ tuning δ ∧ 2/δ ≤ tuning δ ∧ tuning δ ≤ 8/δ := by
  refine ⟨le_max_left _ _,(Nat.le_ceil _).trans (le_max_right _ _),max_le ?_ ?_⟩
  · rw [le_div_iff₀ hδ]; linarith
  · have t := Nat.ceil_lt_add_one (show 0 ≤ 2/δ by positivity)
    refine t.le.trans ?_
    field_simp; linarith

theorem tune_at {δ : ℝ} {m : ℕ} (hm : 16 ≤ m) (h : 2/δ ≤ m) : tuning δ ≤ m := by
  apply max_le (by exact_mod_cast hm)
  exact_mod_cast Nat.ceil_le.mpr h

/-- Theorem 2(2), simultaneously for the whole stated interval of advantages. -/
theorem small_advantage (rob : RobustSunflower C) (h : Large C N)
    (hy : ProductLaw (bias (width C N)) D) (R : Randomized (Fin N) s)
    {δ : ℝ} (lo : 1/(8*width C N) ≤ δ) (hi : δ ≤ 1/2)
    (small : s ≤ threshold (width C N) δ) :
    R.agreement (fGS C) (positives h.active) (D.map (pad h.n)) ≤ 1/2+δ := by
  have w := h.wide
  have i : 0 < δ := lt_of_lt_of_le (by positivity) lo
  obtain ⟨a,b,_⟩ := tuning_bounds i hi
  have top : tuning δ ≤ 16 * width C N := by
    have e : 2/δ ≤ ((16*width C N:ℕ):ℝ) := by
      rw [div_le_iff₀ i]; push_cast
      rw [div_le_iff₀ (by positivity)] at lo
      linarith
    exact_mod_cast tune_at (by omega) e
  have ba := h.balanced a top
  have g := randomized_gap ba rob h.active hy R
  have r : s * (1/(tuning δ)^trunc (width C N) (tuning δ)) ≤ δ/2 := by
    rw [← div_eq_mul_one_div,div_le_iff₀ (by have := ba.bp; positivity)]; exact small
  have t : 1/(tuning δ-1) ≤ 2/3*δ := by
    rw [div_le_iff₀ (by linarith : 0 < tuning δ-1)]
    rw [div_le_iff₀ i] at b
    nlinarith
  have y := (h.small_no hy).trans h.rare_le
  have smallY : 1/(16*width C N:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity)] at lo ⊢; linarith
  linarith [R.score (fGS C) _ (D.map (pad h.n)) (positives_all h.active)]

end Sudan
