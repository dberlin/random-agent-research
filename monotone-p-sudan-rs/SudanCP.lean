module
public import SudanPrint

@[expose] public section
noncomputable section
open Real
open scoped Classical
namespace Sudan.CP

/-- A convenient power comparison, uniform for all large N. -/
theorem length_rate {C N : ℕ} (h : Large C N) : (N:ℝ) ≤ 256 * rate N ^ 8 := by
  have n : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.n; omega)
  have lp : 0 < log N := lt_of_lt_of_le (by have := h.w; positivity) h.logN
  have a : log N ≤ 4*exp (log N/4) := by linarith [add_one_le_exp (log N/4)]
  have b := pow_le_pow_left₀ lp.le a 4
  rw [mul_pow,← exp_nat_mul,show ((4:ℕ):ℝ)*(log N/4) = log N by push_cast; ring,exp_log n] at b
  have e : (√(√(N:ℝ)))^8 = (N:ℝ)^2 := by
    rw [show 8 = 2*(2*2) by decide,pow_mul,sq_sqrt (sqrt_nonneg _),pow_mul,sq_sqrt n.le]
  rw [rate,div_pow,e,show (√(log N))^8 = log N^4 by
    rw [show 8=2*4 by decide,pow_mul,sq_sqrt lp.le],← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left b n.le).trans (by apply le_of_eq; ring)

/-- Remove the constant loss in feasible interpolation. -/
theorem refutation_rate {C N c L : ℕ} (h : Large C N) (hc : 1 ≤ c) (hbig : c ≤ bits N)
    (raw : sizeFloor (width C N) ≤ (c:ℝ)*L) :
    1 ≤ log L ∧ rate N ≤ 2 * factor C * log L := by
  have w := h.wide
  have cp : 0 < (c:ℝ) := by positivity
  have f : 0 < factor C := by have := h.c; unfold factor; positivity
  have ll : 0 < (L:ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by unfold sizeFloor; positivity) raw) cp.le
  have he := log_le_log (by unfold sizeFloor; positivity) raw
  rw [sizeFloor,log_div (by positivity) (by norm_num),log_pow,log_mul cp.ne' ll.ne'] at he
  have lo : 2 ≤ log 16 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]; norm_num; linarith [log_two_gt_d9]
  have big : (c:ℝ) ≤ width C N := by exact_mod_cast hbig.trans h.lb
  have m : (16:ℝ) ≤ width C N := by exact_mod_cast w
  have k : (width C N:ℝ) ≤ 2 * log L := by
    nlinarith [log_le_sub_one_of_pos cp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),log_two_gt_d9,
      show 5/2 ≤ log 16 by rw [show (16:ℝ)=2^4 by norm_num,log_pow]; norm_num; linarith [log_two_gt_d9]]
  exact ⟨by linarith,h.rate_le.trans ((mul_le_mul_of_nonneg_left k f.le).trans_eq (by ring))⟩

/-- Theorem 3. The second rate is written in the equivalent power form
M ≤ A (ln L)^t, with one constant and exponent for the whole family. -/
theorem lower {C : ℕ} (rob : RobustSunflower C) (sim : UniformSimulation) (pu : Pudlak) :
    ∃ (G : Printer) (d N₀ t : ℕ) (A : ℝ), 0 < t ∧ 0 < A ∧ ∀ N ≥ N₀,
      ∃ D : Dag N, G.Writes D ((N+1)^d) ∧ Generated G D (61*(N+1)^(d+1)) ∧ D.Computes (fGS C) ∧
        size D.formula ≤ 30*(N+1)^(d+1) ∧ Unsat D.formula ∧
        (∀ x, (Side D.formula true x ↔ fGS C x) ∧ (Side D.formula false x ↔ ¬fGS C x)) ∧
        ∀ L, Refutes D.formula L → exp (rate N / (2*factor C)) ≤ L ∧
          (size D.formula:ℝ) ≤ A * log L ^ t := by
  obtain ⟨c,cp,p⟩ := pu
  obtain ⟨G,d,gen⟩ := uniform sim C
  have fp : 0 < factor C := by have := rob.1; unfold factor; positivity
  let A := 30 * (512*(2*factor C)^8)^(d+1)
  refine ⟨G,d,max (start C) (4^c),8*(d+1),A,by positivity,by unfold A; positivity,?_⟩
  intro N hn
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  have h := eventually_large rob.1 a
  have big : c ≤ bits N := (Nat.le_log_iff_pow_le (by decide : 1 < 4)
    (show N ≠ 0 by have := h.n; omega)).mpr b
  obtain ⟨D,g,s,r⟩ := gen N h.n
  have uns := D.unsat r (monotone C N)
  have bound := size_bound s
  refine ⟨D,g,generate g bound,r,bound,uns,D.sides r (monotone C N),?_⟩
  intro L ref
  have raw := transfer rob h D r (p D.formula uns) ref
  obtain ⟨ll,rt⟩ := refutation_rate h cp big raw
  have lp : 0 < (L:ℝ) := pos_of_mul_pos_right (lt_of_lt_of_le (by unfold sizeFloor; positivity) raw)
    (Nat.cast_nonneg _)
  refine ⟨(le_log_iff_exp_le lp).mp ((div_le_iff₀ (by positivity)).mpr (by linarith)),?_⟩
  have nr : (N:ℝ)+1 ≤ 512*(2*factor C*log L)^8 := by
    have n : (4:ℝ) ≤ N := by exact_mod_cast h.n
    have q := pow_le_pow_left₀ h.rate_pos.le rt 8
    linarith [length_rate h]
  calc
    _ ≤ 30*((N:ℝ)+1)^(d+1) := by exact_mod_cast bound
    _ ≤ 30*(512*(2*factor C*log L)^8)^(d+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) nr _) (by norm_num)
    _ = _ := by
      unfold A
      rw [mul_pow (2*factor C),← mul_assoc 512,mul_pow _ (log L ^ 8),pow_mul,mul_assoc]

end Sudan.CP
