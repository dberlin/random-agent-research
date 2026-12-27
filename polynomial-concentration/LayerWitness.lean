module

public import LayerNoise

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators RealInnerProductSpace

variable {I E G : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E]
  [NormedAddCommGroup G] {F : Cube I → E} {V : Cube I → G} {h : ℝ} {k d : ℕ}

def ball (F : Cube I → E) (h : ℝ) (x : Cube I) : ℝ := if ‖F x‖ ≤ h then 1 else 0

def numerator (F : Cube I → E) (h : ℝ) (V : Cube I → G) := 𝔼 x, ‖V x‖^2 * ball F h x

def prob (F : Cube I → E) (h : ℝ) (V : Cube I → G) := numerator F h V / rmsSq V

omit [Fintype I] [DecidableEq I] in
theorem ball_nn (F : Cube I → E) (h : ℝ) (x : Cube I) : 0 ≤ ball F h x := by
  unfold ball; split <;> norm_num

theorem prob_nn (F : Cube I → E) (h : ℝ) (V : Cube I → G) : 0 ≤ prob F h V :=
  div_nonneg (expect_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (ball_nn ..)) (rmsSq_nonneg _)

theorem num_le (F : Cube I → E) (h : ℝ) (V : Cube I → G) : numerator F h V ≤ rmsSq V :=
  expect_le_expect fun _ _ => mul_le_of_le_one_right (sq_nonneg _) (by unfold ball; split <;> norm_num)

theorem prob_le (F : Cube I → E) (h : ℝ) (V : Cube I → G) : prob F h V ≤ 1 :=
  div_le_one_of_le₀ (num_le ..) (rmsSq_nonneg _)

theorem prob_mono (F : Cube I → E) (V : Cube I → G) {t : ℝ} (hle : h ≤ t) :
    prob F h V ≤ prob F t V := by
  apply div_le_div_of_nonneg_right _ (rmsSq_nonneg _)
  apply expect_le_expect
  intro x _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold ball; split_ifs <;> first | norm_num1; done | linarith

variable [InnerProductSpace ℝ G]

def env (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : Cube I → E) (h : ℝ) (k : ℕ) :=
  sSup {p : ℝ | ∃ V : Cube I → G, Poly univ k V ∧ p = prob F h V}

theorem le_env (F : Cube I → E) (h : ℝ) (hv : Poly univ k V) : prob F h V ≤ env G F h k := by
  unfold env
  refine le_csSup ?_ ⟨V,hv,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨W,_,rfl⟩
  exact prob_le ..

theorem env_nn (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : Cube I → E) (h : ℝ) (k : ℕ) : 0 ≤ env G F h k :=
  (prob_nn ..).trans (le_env F h (.const univ k (0:G)))

theorem env_le {C : ℝ} (hc : 0 ≤ C) (hv : ∀ V : Cube I → G, Poly univ k V →
    numerator F h V ≤ C * rmsSq V) : env G F h k ≤ C := by
  unfold env
  refine csSup_le ⟨_,fun _ => (0:G),.const _ _ _,rfl⟩ ?_
  rintro _ ⟨W,hw,rfl⟩
  rcases (rmsSq_nonneg W).eq_or_lt with hz|hp
  · simpa [prob,← hz] using hc
  exact (div_le_iff₀ hp).mpr (hv W hw)

theorem num_env (F : Cube I → E) (h : ℝ) (hv : Poly univ k V) :
    numerator F h V ≤ env G F h k * rmsSq V := by
  rcases (rmsSq_nonneg V).eq_or_lt with hz|hp
  · simpa only [← hz,mul_zero] using num_le F h V
  exact (div_le_iff₀ hp).mp (le_env F h hv)

theorem scalarWeight {Q : Cube I → ℝ} {q : ℕ} (hv : Poly univ k V) (hq : Poly univ q Q) :
    Poly univ (k+q) (fun x => Q x • V x) := by
  apply polyOfCoeff
  intro S hs
  exact ((asDegree hq).mulVec (asDegree hv)).vanish (by omega)

private theorem average_sq {J : Type*} [Fintype J] [Nonempty J] (v : J → G) (a : G)
    (he : (Fintype.card J : ℝ)⁻¹ • ∑ i, v i = a) : ‖a‖^2 ≤ 𝔼 i, ‖v i‖^2 := by
  have ha : (𝔼 i, ⟪v i,a⟫) = ‖a‖^2 := by
    rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,← sum_inner,← real_inner_smul_left,he,
      real_inner_self_eq_norm_sq]
  have h := expect_nonneg (s := univ) fun i _ => sq_nonneg ‖v i - a‖
  simp only [norm_sub_sq_real,expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,
    ← mul_expect,ha] at h
  linarith

/-- Replace the witness by an average of witnesses missing entire groups.
    The coefficient multiplier is the reciprocal miss probability. -/
theorem outside_groups {J : Type*} [Fintype J] [Nonempty J] (B : J → Finset I)
    (miss : ∀ S : Finset I, S.card ≤ k → Fintype.card J ≤ 2 * (univ.filter fun i => Disjoint S (B i)).card)
    (hv : Poly univ k V) {C : ℝ} (hc : 0 ≤ C)
    (group : ∀ i, ∀ W : Cube I → G, Poly (B i)ᶜ k W → numerator F h W ≤ C * rmsSq W) :
    numerator F h V ≤ 4 * C * rmsSq V := by
  classical
  let M (S : Finset I) := univ.filter fun i => Disjoint S (B i)
  let c (S : Finset I) := (Fintype.card J : ℝ) / (M S).card
  let a (i : J) (S : Finset I) := if i ∈ M S then c S • coeff V S else 0
  let W (i : J) (x : Cube I) := ∑ S, walsh S x • a i S
  have hn (S : Finset I) (hs : S.card ≤ k) : (Fintype.card J:ℝ) ≤ 2 * (M S).card := by
    exact_mod_cast miss S hs
  have hw (i) : Poly (B i)ᶜ k (W i) := by
    unfold W
    apply polySum
    intro S _
    by_cases he : i ∈ M S ∧ S.card ≤ k
    · exact .term _ (fun _ hj => mem_compl.mpr (disjoint_left.mp (mem_filter.mp he.1).2 hj)) he.2 _
    have hz : a i S = 0 := by
      unfold a; split
      · rename_i hi
        rw [coeff_degree hv S (by exact lt_of_not_ge fun hs => he ⟨hi,hs⟩),smul_zero]
      rfl
    simp only [hz,smul_zero]; exact .const _ _ _
  have ha (S : Finset I) : (Fintype.card J:ℝ)⁻¹ • ∑ i, a i S = coeff V S := by
    by_cases hs : S.card ≤ k
    · have hpos : (0:ℝ) < (M S).card := by
        linarith [hn S hs,show (0:ℝ) < Fintype.card J by positivity]
      simp only [a,← sum_filter,show univ.filter (· ∈ M S) = M S by ext; simp,sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
      rw [show (Fintype.card J:ℝ)⁻¹ * ((M S).card * c S) = 1 by unfold c; field_simp,one_smul]
    simp [a,coeff_degree hv S (lt_of_not_ge hs)]
  have hmean (x) : (Fintype.card J:ℝ)⁻¹ • ∑ i, W i x = V x := by
    unfold W
    rw [sum_comm,smul_sum]
    simp only [← smul_sum,smul_comm (Fintype.card J:ℝ)⁻¹,ha,expansion hv]
  have hr (i) : rmsSq (W i) ≤ 4 * rmsSq V := by
    have he (S) : coeff (W i) S = a i S := by
      unfold W coeff
      simp only [smul_sum]
      rw [sum_comm]
      conv_lhs => arg 2; ext T; rw [← smul_sum]
      change (∑ T, coeff (fun x => walsh T x • a i T) S) = _
      simp [coeff_term]
    have hp (f : Cube I → G) : rmsSq f = ∑ S, ‖coeff f S‖^2 := (RationalWalsh.parseval f).symm
    rw [hp,hp,mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [he]
    unfold a
    split
    · by_cases hs : S.card ≤ k
      · have hc' : c S ≤ 2 := div_le_of_le_mul₀ (by positivity) (by norm_num) (hn _ hs)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold c; positivity),mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ c S by unfold c; positivity]) (sq_nonneg _)
      simp [coeff_degree hv S (lt_of_not_ge hs)]
    simp
  have hj : numerator F h V ≤ 𝔼 i, numerator F h (W i) := by
    unfold numerator
    rw [expect_comm]
    apply expect_le_expect
    intro x _
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (average_sq _ _ (hmean x)) (ball_nn ..)
  refine hj.trans ?_
  conv_rhs => rw [← expect_const (univ_nonempty (α := J)) (4*C*rmsSq V)]
  apply expect_le_expect
  intro i _
  exact (group i _ (hw i)).trans ((mul_le_mul_of_nonneg_left (hr i) hc).trans_eq (by ring))

end Layer
#print axioms Layer.outside_groups
