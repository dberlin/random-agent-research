module

public import LayerStable
public import LayerWitness

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators RealInnerProductSpace

variable {I E : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cube I → E} {s d l : ℕ} {A : Finset (Finset I)} {U S : Finset I}

/-- For a given live Walsh coefficient, the contribution of level `l`. -/
def piece (F : Cube I → E) (U S : Finset I) (l : ℕ) (x : Cube I) :=
  ∑ T ∈ level I l with T \ Uᶜ = S, walsh (T ∩ Uᶜ) x • coeff F T

def project (F : Cube I → E) (A : Finset (Finset I)) (U : Finset I) (l : ℕ) (x : Cube I) :=
  (∑ S ∈ A, ⟪piece F U S l x,coeff F S⟫) / (∑ S ∈ A, w F S)

theorem piece_poly (F : Cube I → E) (U : Finset I) (hS : S.card = s) (l : ℕ) :
    Poly Uᶜ (l-s) (piece F U S l) := by
  unfold piece
  apply polySum
  intro T hT
  obtain ⟨ht,he⟩ := mem_filter.mp hT
  apply Poly.term _ inter_subset_right
  have hc := card_sdiff_add_card_inter T Uᶜ
  rw [he,hS,(mem_filter.mp ht).2] at hc
  omega

theorem project_poly (F : Cube I → E) (U : Finset I) (ha : A ⊆ level I s) (l : ℕ) :
    Poly univ (l-s) (project F A U l) := by
  apply polyOfCoeff
  intro T ht
  have hp : RationalWalsh.Degree (l-s) (project F A U l) := by
    unfold project
    simp only [div_eq_inv_mul,← smul_eq_mul]
    apply RationalWalsh.Degree.scale
    apply RationalWalsh.Degree.sum
    intro S hs
    exact polyInner (piece_poly F U ((mem_filter.mp (ha hs)).2) l) (.const Uᶜ 0 _)
  exact hp.vanish ht

theorem project_outside (F : Cube I → E) (U : Finset I) (ha : A ⊆ level I s) (l : ℕ)
    (x z : Cube I) : project F A U l (overwrite x U z) = project F A U l x := by
  unfold project
  congr 1
  apply sum_congr rfl
  intro S hs
  rw [outside (piece_poly F U (mem_filter.mp (ha hs)).2 l) disjoint_compl_left]

theorem piece_rms (F : Cube I → E) (U S : Finset I) (l : ℕ) : rmsSq (piece F U S l) ≤ above F l S := by
  let c (T : Finset I) := if T ∈ level I l then coeff F T else 0
  have he (x) : piece F U S l x = SpectralThinning.coeff univ c Uᶜ x S := by
    simp only [piece,SpectralThinning.coeff,powerset_univ,c,smul_ite,smul_zero,sum_filter,level,
      mem_filter,mem_univ,true_and]
    apply sum_congr rfl
    intro T _
    split_ifs <;> rfl
  have hp := SpectralThinning.coeff_parseval univ c Uᶜ S
  simp only [rmsSq,he,SpectralThinning.energy,powerset_univ] at hp ⊢
  rw [hp]
  unfold above
  simp only [sum_filter,c,level,mem_filter,mem_univ,true_and]
  refine sum_le_sum fun T _ => ?_
  by_cases he : T \ Uᶜ = S ∧ T.card = l
  · have hs : S ⊆ T := he.1 ▸ sdiff_subset
    simp [he.1,he.2,hs,w]
  by_cases h : T \ Uᶜ = S
  · have hn : T.card ≠ l := fun e => he ⟨h,e⟩
    simp [h,hn]
  simp only [ite_eq_right h]
  split_ifs <;> first | exact w_nn _ _ | exact le_rfl

theorem projection_cs (F : Cube I → E) (A : Finset (Finset I)) (v : Finset I → E) :
    (∑ S ∈ A, ⟪v S,coeff F S⟫)^2 ≤ (∑ S ∈ A, ‖v S‖^2) * (∑ S ∈ A, w F S) := by
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq A (fun S => ‖v S‖) (fun S => ‖coeff F S‖))
  exact sq_le_sq.mpr ((abs_sum_le_sum_abs ..).trans ((sum_le_sum fun S _ =>
    abs_real_inner_le_norm (v S) (coeff F S)).trans (le_abs_self _)))

theorem project_rms (U : Finset I) (hst : ∀ S ∈ A, Stable F s d S)
    (hm : 0 < ∑ S ∈ A, w F S) (hL : 0 < L F s) (hl : l ∈ Ico (s+1) (d+1)) :
    rmsSq (project F A U l) ≤ amp s l * L F l ^ 2 / L F s ^ 2 := by
  let M := ∑ S ∈ A, w F S
  have hp (x) : ‖project F A U l x‖^2 * M ≤ ∑ S ∈ A, ‖piece F U S l x‖^2 := by
    rw [project, Real.norm_eq_abs,sq_abs,div_pow]
    change _ / M^2 * M ≤ _
    rw [sq M,div_mul_eq_div_div,div_mul_cancel₀ _ hm.ne']
    exact (div_le_iff₀ hm).mpr (projection_cs F A (fun S => piece F U S l x))
  have he := expect_le_expect (s := univ) fun x _ => hp x
  rw [← expect_mul,expect_sum_comm] at he
  apply (le_div_iff₀ (by positivity : 0 < L F s ^ 2)).mpr
  apply le_of_mul_le_mul_right _ hm
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun S hs => (mul_le_mul_of_nonneg_right (piece_rms F U S l)
    (sq_nonneg _)).trans (hst S hs l hl)

theorem live_expand (hf : Poly univ d F) (hsd : s ≤ d) (hs : S.card = s) (hu : S ⊆ U) (x : Cube I) :
    conditional F U x S = coeff F S + ∑ l ∈ Ico (s+1) (d+1), piece F U S l x := by
  have he : piece F U S s x = coeff F S := by
    have h : (level I s).filter (fun T => T \ Uᶜ = S) = {S} := by
      ext T
      simp only [mem_filter,level,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨hc,he⟩
        exact (eq_of_subset_of_card_le (show S ⊆ T by rw [← he]; exact sdiff_subset) (hc.trans hs.symm).le).symm
      intro hT
      subst T
      exact ⟨hs, by ext i; simp; exact fun hi => hu hi⟩
    have h' : S ∩ Uᶜ = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hu)
    rw [piece,h,sum_singleton,h']
    simp [walsh]
  rw [← he,← sum_eq_sum_Ico_succ_bot (f := fun l => piece F U S l x) (by omega : s < d+1),conditional_eq hf]
  simp only [SpectralThinning.coeff,powerset_univ,piece,level,sum_filter]
  rw [sum_comm (s := Ico s (d+1))]
  apply sum_congr rfl
  intro T _
  rw [sum_ite_eq]
  by_cases ht : T \ Uᶜ = S
  · have hl : s ≤ T.card := by rw [← hs,← ht]; exact card_le_card sdiff_subset
    by_cases hd : T.card ≤ d
    · simp [ht,hl,hd]
    simp [coeff_degree hf T (lt_of_not_ge hd)]
  simp only [ite_eq_right ht,ite_self]

theorem cancellation (hf : Poly univ d F) (hsd : s ≤ d) (ha : A ⊆ level I s)
    (hu : ∀ S ∈ A, S ⊆ U) (hm : 0 < ∑ S ∈ A, w F S) (x : Cube I)
    (good : ∀ l ∈ Ico (s+1) (d+1), |project F A U l x| < 1 / 2^(l-s+1)) :
    (∑ S ∈ A, w F S) / 4 ≤ rmsSq (fun y => F (overwrite x U y)) := by
  let M := ∑ S ∈ A, w F S
  have he : (∑ S ∈ A, ⟪conditional F U x S,coeff F S⟫) = M +
      (∑ l ∈ Ico (s+1) (d+1), project F A U l x) * M := by
    rw [sum_mul]
    have hmul (l) : project F A U l x * M = ∑ S ∈ A, ⟪piece F U S l x,coeff F S⟫ :=
      div_mul_cancel₀ _ hm.ne'
    simp only [hmul]; rw [sum_comm (s := Ico (s+1) (d+1))]
    unfold M
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S hs => by rw [live_expand hf hsd (mem_filter.mp (ha hs)).2 (hu S hs),
      inner_add_left,real_inner_self_eq_norm_sq,sum_inner]; rfl
  have hb : |∑ l ∈ Ico (s+1) (d+1), project F A U l x| ≤ 1/2 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun l hl => (good l hl).le).trans ?_)
    simp only [pow_succ,div_mul_eq_div_div,← sum_div]
    exact div_le_div_of_nonneg_right (geometric s d hsd) (by norm_num)
  have hh : M/2 ≤ ∑ S ∈ A, ⟪conditional F U x S,coeff F S⟫ := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hm.le]
  have hh' := (sq_le_sq₀ (by positivity : 0 ≤ M/2) ((by positivity : 0 ≤ M/2).trans hh)).mpr hh
  have hc := hh'.trans (projection_cs F A (conditional F U x))
  have hp : rmsSq (fun y => F (overwrite x U y)) = ∑ S, ‖conditional F U x S‖^2 :=
    (RationalWalsh.parseval _).symm
  rw [hp]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_right _ hm
  unfold M at hc
  linarith only [hc]

end Layer
#print axioms Layer.cancellation
#print axioms Layer.project_rms
