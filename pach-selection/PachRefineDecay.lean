module

public import PachBrunn

/-! A scalar tail outside the central strip of a convex body. Midpoint
Brunn–Minkowski on successive closed caps propagates the first factor two. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Module MeasureTheory Set
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {Q : Set W} {r : ℝ}

theorem midpoint_volume {K L T : Set W} (hd : 0 < finrank ℝ W)
    (hk : IsCompact K) (hl : IsCompact L) (ht : IsCompact T)
    (ck : Convex ℝ K) (cl : Convex ℝ L)
    (mix : ∀ x ∈ K, ∀ y ∈ L, (1/2:ℝ) • x + (1/2:ℝ) • y ∈ T) :
    volume.real K*volume.real L ≤ (volume.real T)^2 := by
  rcases (measureReal_nonneg (μ:=volume) (s:=K)).eq_or_lt with eq|kp
  · rw [← eq,zero_mul]; exact sq_nonneg _
  rcases (measureReal_nonneg (μ:=volume) (s:=L)).eq_or_lt with eq|lp
  · rw [← eq,mul_zero]; exact sq_nonneg _
  obtain ⟨tp,mid⟩ := sectionRadius_concave hd hk hl ck cl kp lp ht
    (by norm_num) (by norm_num) (by norm_num) mix
  have h : sectionRadius K*sectionRadius L ≤ (sectionRadius T)^2 := by
    have hp := sectionRadius_pos K
    have hq := sectionRadius_pos L
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) mid 2)
    nlinarith only [sq_nonneg (sectionRadius K - sectionRadius L)]
  rw [← sectionRadius_volume hd kp,← sectionRadius_volume hd lp,← sectionRadius_volume hd tp,
    mul_mul_mul_comm,mul_pow,← mul_pow,← sq,← pow_mul,mul_comm (finrank ℝ W),pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_pos (sectionRadius_pos K) (sectionRadius_pos L)).le h _) (sq_nonneg _)

theorem geometric_decay (V : ℕ → ℝ) (nn : ∀ n, 0 ≤ V n) (down : ∀ n, V (n+1) ≤ V n)
    (conc : ∀ n, V n*V (n+2) ≤ V (n+1)^2) (init : 2*V 1 ≤ V 0) (n : ℕ) :
    2^n * V n ≤ V 0 := by
  have halve (m : ℕ) : 2*V (m+1) ≤ V m := by
    induction m with
    | zero => exact init
    | succ m ih =>
      rcases (nn (m+1)).eq_or_lt with e|p
      · linarith only [e,down (m+1)]
      apply le_of_mul_le_mul_left _ p
      linarith only [conc m,mul_le_mul_of_nonneg_right ih (nn (m+2))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (halve n) (by positivity)).trans ih

def capAt (Q : Set W) (f : W →ₗ[ℝ] ℝ) (r : ℝ) (n : ℕ) :=
  {z ∈ Q | (2*n-1:ℝ)*r ≤ f z}

theorem cap_decay (hd : 0 < finrank ℝ W) (hq : IsCompact Q) (cq : Convex ℝ Q)
    (f : W →ₗ[ℝ] ℝ) (hr : 0 ≤ r)
    (start : 2*volume.real (capAt Q f r 1) ≤ volume.real (capAt Q f r 0)) (n : ℕ) :
    2^n*volume.real (capAt Q f r n) ≤ volume.real Q := by
  have compact (m) : IsCompact (capAt Q f r m) :=
    hq.inter_right (isClosed_le continuous_const f.continuous_of_finiteDimensional)
  have conv (m) : Convex ℝ (capAt Q f r m) := by
    intro x hx y hy a b ha hb sum
    refine ⟨cq hx.1 hy.1 ha hb sum,?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb))
    rw [← add_mul,sum,one_mul]
  have down (m) : capAt Q f r (m+1) ⊆ capAt Q f r m := by
    intro x hx
    refine ⟨hx.1,le_trans ?_ hx.2⟩
    push_cast
    linarith only [hr]
  have mid (m) : volume.real (capAt Q f r m)*volume.real (capAt Q f r (m+2)) ≤
      (volume.real (capAt Q f r (m+1)))^2 := by
    apply midpoint_volume hd (compact _) (compact _) (compact _) (conv _) (conv _)
    intro x hx y hy
    refine ⟨cq hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num),?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have left := hx.2
    have right := hy.2
    push_cast at right ⊢
    linarith only [left,right]
  exact (geometric_decay (fun m => volume.real (capAt Q f r m)) (fun _ => measureReal_nonneg)
    (fun m => measureReal_mono (down m) (compact m).measure_lt_top.ne) mid start n).trans
    (measureReal_mono (fun _ hx => hx.1) hq.measure_lt_top.ne)

end PachSelection.Refine
