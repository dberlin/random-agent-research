module

public import LayerBins
public import LayerEscape
public import LayerLive

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin RadiusCascade
open scoped BigOperators

variable {I E G : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {F : Cube I → E} {V : Cube I → G}
  {h : ℝ} {d k m s l : ℕ} {H U : Finset I} {A : Finset (Finset I)}

def fail (s l : ℕ) (Q : Cube I → ℝ) (x : Cube I) : ℝ :=
  if 1 / 2^(l-s+1) ≤ |Q x| then 1 else 0

def rest (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : Cube I → E) (h : ℝ) (d k s : ℕ) :=
  ∑ l ∈ Ico (s+1) (d+1), transition d k (L F) s l * env G F h (k+l)

theorem rest_nn (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : Cube I → E) (h : ℝ) (d k s : ℕ) : 0 ≤ rest G F h d k s :=
  sum_nonneg fun _ _ => mul_nonneg (le_min zero_le_one (sq_nonneg _)) (env_nn ..)

theorem failed (hv : Poly univ (k+s) V) (hl : l ∈ Ico (s+1) (d+1))
    {Q : Cube I → ℝ} (hq : Poly univ (l-s) Q)
    (hr : rmsSq Q ≤ amp s l * L F l ^ 2 / L F s ^ 2) (h : ℝ) :
    (𝔼 x, ‖V x‖^2 * ball F h x * fail s l Q x) ≤
    transition d k (L F) s l * env G F h (k+l) * rmsSq V := by
  obtain ⟨hs,hl'⟩ := mem_Ico.mp hl
  have hld : l ≤ d := by omega
  have hm := env_nn G F h (k+l)
  have hp := rmsSq_nonneg V
  rw [transition_eq,min_mul_of_nonneg _ _ hm,min_mul_of_nonneg _ _ hp]
  apply le_min
  · rw [one_mul]
    refine le_trans ?_ (num_env F h (hv.mono (by omega : k+s ≤ k+l)))
    apply expect_le_expect
    intro x _
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (ball_nn ..)) (by unfold fail; split <;> norm_num)
  let c : ℝ := 2^(l-s+1)
  have hc : 0 < c := by unfold c; positivity
  have hw : Poly univ (k+l) (fun x => Q x • V x) := (scalarWeight hv hq).mono (by omega)
  have hp' : rmsSq (fun x => Q x • V x) ≤ 9*(3*((k:ℝ)+d))^(l-s)*rmsSq V*rmsSq Q := by
    have he := product (hv.mono (by omega : k+s ≤ k+d)) hq (by omega)
    push_cast at he
    conv_lhs => simp only [rmsSq,norm_smul,mul_pow,mul_comm (‖Q _‖^2)]
    exact he
  calc
    _ ≤ c^2 * numerator F h (fun x => Q x • V x) := by
      rw [numerator,mul_expect]
      apply expect_le_expect
      intro x _
      have h₁ : fail s l Q x ≤ c^2 * ‖Q x‖^2 := by
        unfold fail; split
        · rename_i h₀
          rw [← mul_pow,Real.norm_eq_abs]
          exact one_le_pow₀ ((div_le_iff₀' hc).mp h₀)
        positivity
      rw [norm_smul,mul_pow]
      exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg _) (ball_nn ..))).trans_eq (by ring)
    _ ≤ c^2 * (env G F h (k+l) * (9*(3*((k:ℝ)+d))^(l-s)*rmsSq V*
        (amp s l * L F l ^ 2 / L F s ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (num_env F h hw).trans (mul_le_mul_of_nonneg_left (hp'.trans
        (mul_le_mul_of_nonneg_left hr (by positivity))) hm)
    _ = (c^2 * (9*(3*((k:ℝ)+d))^(l-s)) * amp s l) * L F l ^ 2 / L F s ^ 2 *
        env G F h (k+l) * rmsSq V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (tr_cost k hs hld) (sq_nonneg _))
        (sq_nonneg _)) hm) hp

/-- Common calculation for all layers. The bad-assignment sum keeps the
    original ball, and only the witness changes. -/
theorem fiber (hv : Poly univ (k+s) V) (hvu : ∀ x z, V (overwrite x U z) = V x)
    (ha : A ⊆ level I s) (hst : ∀ S ∈ A, Stable F s d S)
    (hm : 0 < ∑ S ∈ A, w F S) (hp : 0 < L F s)
    {g : Cube I → ℝ} (hg : ∀ x, 0 ≤ g x)
    (good : ∀ x, (∀ l ∈ Ico (s+1) (d+1), |project F A U l x| < 1/2^(l-s+1)) →
      (𝔼 y, ball F h (overwrite x U y)) ≤ g x) :
    numerator F h V ≤ (𝔼 x, ‖V x‖^2 * g x) + rest G F h d k s * rmsSq V := by
  let bad (l : ℕ) (x : Cube I) := ‖V x‖^2 * ball F h x * fail s l (project F A U l) x
  let J := Ico (s+1) (d+1)
  have he : numerator F h V ≤ (𝔼 x, ‖V x‖^2*g x) + ∑ l ∈ J, 𝔼 x, bad l x := by
    rw [numerator,← resample U, ← expect_sum_comm,← resample U (fun x => ∑ l ∈ J, bad l x),
      ← expect_add_distrib]
    apply expect_le_expect
    intro x _
    by_cases hgood : ∀ l ∈ J, |project F A U l x| < 1/2^(l-s+1)
    · simp only [hvu,← mul_expect]
      refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (good x hgood) (sq_nonneg _)) ?_
      exact expect_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
        (mul_nonneg (sq_nonneg _) (ball_nn ..)) (by unfold fail; split <;> norm_num)
    push Not at hgood
    obtain ⟨l,hl,hbad⟩ := hgood
    refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (hg x)) ?_
    apply expect_le_expect
    intro y _
    have hz (i) (_ : i ∈ J) : 0 ≤ bad i (overwrite x U y) := mul_nonneg
      (mul_nonneg (sq_nonneg _) (ball_nn ..)) (by unfold fail; split <;> norm_num)
    refine le_trans ?_ (single_le_sum hz hl)
    simp only [bad,fail,project_outside F U ha,ite_eq_left hbad,mul_one,le_refl]
  unfold rest
  rw [sum_mul]
  exact he.trans (add_le_add le_rfl (sum_le_sum fun l hl => failed hv hl (project_poly F U ha l)
    (project_rms U hst hm hp hl) h))

omit [Fintype I] [DecidableEq I] in
private theorem widen {H : Finset I} (hv : Poly H k V) (J : Finset I) (hh : H ⊆ J) : Poly J k V := by
  induction hv with
  | term T ht h a => exact .term _ (ht.trans hh) h a
  | add _ _ ih ig => exact .add ih ig

theorem grouped (hf : Poly univ d F) (hh : 0 < h) (hp : 0 < L F s) (hsd : s ≤ d)
    (hv : Poly Hᶜ (k+s) V) (ha : A ⊆ level I s) (hst : ∀ S ∈ A, Stable F s d S)
    (U : Fin m → Finset I) (hm : 0 < m) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hu : ∀ i, U i ⊆ H ∧ 64*h^2 ≤ StablePack.inside A (w F) (U i)) :
    numerator F h V ≤ (20 * 9^d * (2 * (d:ℝ) / Real.sqrt m) + rest G F h d k s) * rmsSq V := by
  have : NeZero m := ⟨hm.ne'⟩
  have step (i : Fin m) : numerator F h V ≤
      20 * 9^d * (𝔼 x, ‖V x‖^2 * variance (testBall F h) (U i) x) + rest G F h d k s * rmsSq V := by
    let C := A.filter (· ⊆ U i)
    have hm' : 0 < ∑ S ∈ C, w F S := lt_of_lt_of_le (by positivity) (hu i).2
    have hv' := widen hv univ (subset_univ _)
    have hu' (x z) : V (overwrite x (U i) z) = V x := outside hv (disjoint_compl_left.mono_right (hu i).1) x z
    have he (x) (good : ∀ l ∈ Ico (s+1) (d+1), |project F C (U i) l x| < 1/2^(l-s+1)) :
        (𝔼 y, ball F h (overwrite x (U i) y)) ≤ 20 * 9^d * variance (testBall F h) (U i) x := by
      apply escape hf hh
      refine le_trans ?_ (cancellation hf hsd ((filter_subset _ _).trans ha)
        (fun _ hS => (mem_filter.mp hS).2) hm' x good)
      have hn : 64*h^2 ≤ ∑ S ∈ C, w F S := (hu i).2
      linarith
    have hstep := fiber hv' hu' ((filter_subset _ _).trans ha) (fun S hS => hst S (mem_filter.mp hS).1)
      hm' hp (g := fun x => 20 * 9^d * variance (testBall F h) (U i) x)
      (fun x => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) he
    simpa only [mul_left_comm (‖V _‖^2),← mul_expect] using hstep
  have hev := expect_le_expect (s := univ) fun i _ => step i
  rw [expect_const univ_nonempty,expect_add_distrib,← mul_expect,expect_const univ_nonempty] at hev
  rw [add_mul,mul_assoc]
  refine hev.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (weightedNoise hf hh hv U hm hd (fun i => (hu i).1))
    (by positivity : 0 ≤ 20*(9:ℝ)^d)).trans_eq (by ring)

theorem zero_fiber (hf : Poly univ d F) (hh : 0 < h) (hp : 2*h < L F 0) (hv : Poly univ (k+0) V) :
    numerator F h V ≤ rest G F h d k 0 * rmsSq V := by
  have hl : 0 < L F 0 := by linarith
  have ha : level I 0 = {∅} := by ext; simp [level]
  have hc : L F 0 ^ 2 = w F ∅ := by rw [L_sq,ha,sum_singleton]
  have hst (S) (hs : S ∈ level I 0) : Stable F 0 d S := by
    rw [ha,mem_singleton] at hs; subst S
    intro l _
    have he : above F l ∅ = L F l ^ 2 := by simp [above,L_sq]
    rw [he,← hc,amp,Nat.choose_zero_right,Nat.cast_one,mul_one,mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hm : 0 < ∑ S ∈ level I 0, w F S := by rw [← L_sq]; positivity
  have he (x) (good : ∀ l ∈ Ico (0+1) (d+1), |project F (level I 0) ∅ l x| < 1/2^(l-0+1)) :
      (𝔼 y, ball F h (overwrite x ∅ y)) ≤ 0 := by
    have hn := cancellation hf (Nat.zero_le d) (Subset.refl _) (by simp [ha]) hm x good
    have hz (y) : overwrite x ∅ y = x := by funext i; simp [overwrite]
    simp only [hz,rmsSq,expect_const univ_nonempty,← L_sq] at hn ⊢
    have hl' : h < ‖F x‖ := by nlinarith [norm_nonneg (F x)]
    simp [ball,hl'.not_ge]
  simpa only [mul_zero,expect_const univ_nonempty,zero_add] using
    (fiber hv (U := ∅) (fun x z => outside hv (by simp) x z) (Subset.refl _) hst hm hl
      (g := fun _ => 0) (fun _ => le_rfl) he)

theorem recurrence (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (hf : Poly univ d F) (hd : 0 < d) (hh : 0 < h) (k : ℕ) :
    OneStep d k (L F) (coverSize F) h (fun s => env G F h (k+s)) := by
  intro s hsd hp
  change _ ≤ fee F d k s h + 4 * rest G F h d k s
  have hn := rest_nn G F h d k s
  have hn' := fee_nn F d k s hh.le
  apply env_le (by positivity)
  intro V hv
  have hV := rmsSq_nonneg V
  by_cases hsm : fee F d k s h < 1
  · by_cases hs : s = 0
    · subst s
      have hl : 2*h < L F 0 := by
        by_contra! h
        simp only [fee,direct,ite_true,ite_eq_left h,mul_one] at hsm
        exact hsm.not_ge (pre_ge hd k)
      exact (zero_fiber hf hh hl hv).trans (mul_le_mul_of_nonneg_right (by linarith) hV)
    obtain ⟨m,hm,hb,A,ha,hst,U,H,hdis,hu,hmiss⟩ := pack (Nat.pos_of_ne_zero hs) hsd hp hh k hsm
    have : NeZero (2*(k+d+1)) := ⟨by omega⟩
    refine le_trans (outside_groups H hmiss hv (C := 20 * 9^d * (2 * (d:ℝ) / Real.sqrt m) +
      rest G F h d k s) (by positivity) (fun i W hw => grouped hf hh hp hsd hw ha hst (U i) hm
        (hdis i) (hu i))) ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hb]) hV
  exact (num_le ..).trans (le_mul_of_one_le_left hV (by linarith))

end Layer
#print axioms Layer.recurrence
