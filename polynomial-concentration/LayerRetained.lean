module

public import LayerUpper

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge RadiusCascade StablePack

variable {I E G : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {F : Cube I → E} {W : Cube I → G}
  {h : ℝ} {d k j s : ℕ}

theorem load_second (hs : 0 < s) (hp : 0 < L F s) :
    L F s ^ 2 / Real.sqrt (coverSize F s) ≤
      4 * Real.sqrt (∑ i, load (level I s) (w F) i ^ 2) := by
  obtain ⟨U,hu,hh⟩ := cover_exists F hs
  let v := load (level I s) (w F)
  have hl : L F s ^ 2 / 4 ≤ ∑ i ∈ U, v i := by
    refine hh.trans ?_
    simp only [hit,v,load,sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro S _
    have nn (i) (_ : i ∈ U) : 0 ≤ if i ∈ S then w F S else 0 := by
      split; exact w_nn _ _; exact le_rfl
    split
    · rename_i h
      obtain ⟨i,hi,hs⟩ := h
      simpa only [ite_eq_left hs] using single_le_sum nn hi
    exact sum_nonneg nn
  have hr : (0:ℝ) < coverSize F s := by exact_mod_cast cover_pos hs hp
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) v
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hu] at hc
  have hb := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ L F s ^ 2 / 4).trans hl)).mpr hl
  have ht := hb.trans (hc.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)) hr.le))
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hr)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hr.le,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  unfold v at ht
  linarith only [ht]

def fixedCost (d k : ℕ) : ℝ :=
  10 ^ 5 * (d : ℝ) ^ 3 * 45 ^ d * Real.sqrt ((k : ℝ) + d) *
    (1+B d k)^(2*d) * ((d:ℝ)+1)

def massCost (F : Cube I → E) (h : ℝ) (s : ℕ) := L F s ^ 2 * direct (L F) (coverSize F) h s

theorem cost_zero (F : Cube I → E) (hh : 0 ≤ h) : massCost F h 0 ≤ 4*h^2 := by
  simp only [massCost,direct,ite_true]
  split
  · rename_i he
    nlinarith [show 0 ≤ L F 0 from Real.sqrt_nonneg _]
  rw [mul_zero]; positivity

/-- Summing the pointwise estimates without selecting a largest layer.
    There is no positivity hypothesis on the tail, nor on any layer. -/
theorem retained_weighted (hf : Poly univ d F) (hd : 0 < d) (hw : Poly univ k W)
    (hh : 0 ≤ h) (j : ℕ) :
    tail F j d ^ 2 * prob F h W ≤ fixedCost d k * ∑ l ∈ Icc j d, massCost F h l := by
  let A := 10 ^ 5 * (d : ℝ) ^ 3 * 45 ^ d * Real.sqrt ((k : ℝ) + d)
  let T := (1+B d k)^(2*d)
  let Z := ∑ l ∈ Icc j d, massCost F h l
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B d k := by unfold B; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  have nn (l : ℕ) : 0 ≤ direct (L F) (coverSize F) h l := by
    unfold direct L; split_ifs <;> positivity
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (nn _)
  have step (s) (hs : s ∈ Icc j d) : L F s ^ 2 * prob F h W ≤ A*T*Z := by
    obtain ⟨hjs,hsd⟩ := mem_Icc.mp hs
    rcases (show 0 ≤ L F s from Real.sqrt_nonneg _).eq_or_lt with hs|hs
    · rw [← hs]; simp; positivity
    have hm : prob F h W ≤ A * ∑ l ∈ Icc s d,
        transition d k (L F) s l * direct (L F) (coverSize F) h l :=
      layers_closed (E := env G F) (fun _ _ => Real.sqrt_nonneg _) hh hsd hs
        (fun _ _ _ _ => env_nn ..) (fun _ he => recurrence G hf hd (hh.trans_lt he) k)
        (fun _ he => (prob_mono F W he.le).trans (le_env _ _ (hw.mono (Nat.le_add_right k s))))
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
    rw [mul_left_comm, mul_assoc A T]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold Z
    rw [mul_sum,mul_sum]
    refine le_trans (b := ∑ l ∈ Icc s d, T * massCost F h l) ?_ ?_
    · refine sum_le_sum fun l hl => ?_
      rw [← mul_assoc,massCost,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (nn _)
      rw [transition_eq]
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans ?_
      rw [mul_div_cancel₀ _ (by positivity)]
      have hld := (mem_Icc.mp hl).2
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hb (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega : 2*(l-s) ≤ 2*d))) (sq_nonneg _)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => mul_nonneg ht (mul_nonneg (sq_nonneg _) (nn _)))
    exact fun l hl => mem_Icc.mpr ⟨hjs.trans (mem_Icc.mp hl).1,(mem_Icc.mp hl).2⟩
  rw [tail,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),sum_mul]
  refine (sum_le_sum step).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hc : (↑(d+1-j):ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast Nat.sub_le (d+1) j
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by change _ = A*T*((d:ℝ)+1)*Z; ring)

end Layer
#print axioms Layer.retained_weighted
#print axioms Layer.load_second
