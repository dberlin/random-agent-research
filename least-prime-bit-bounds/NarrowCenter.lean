module
public import NarrowCovariance

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real GrowingBudget GrowingBudget.FreqModel AdaptiveDivisorBounds SieveModel
open scoped Classical
variable {Q V U R : Finset ℕ} {I : Type} [Fintype I] [Nonempty I] {m a b q : ℕ} {D C : ℝ}

lemma drop_coordinate (pq : ∀ p ∈ Q, Nat.Prime p) (hq : q ∈ Q) (B : ℕ → ℝ)
    (pb : Period (periodOf (Q.erase q)) B) (a : ℕ) :
    avg (periodOf Q) (fun x => (1/(q:ℝ) - hit q (x+a)) * B (x+a)) = 0 := by
  let T (x : ℕ) := 1/(q:ℝ)-hit q (x+a)
  have hp := (pq q hq).pos
  have pt : Period q T := by intro x y e; simp only [T,period_hit q (e.add_right a)]
  have et : avg q T = 0 := by
    have h := (avg_shift hp (period_hit q) a).trans (avg_hit hp)
    unfold avg at h
    unfold T avg
    rw [sum_sub_distrib,sub_div,show (∑ _ ∈ range q, 1/(q:ℝ)) / q = _ from avg_const hp (1/(q:ℝ)),h]
    exact sub_self _
  rw [period_split pq hq pt (pb.shift a),et,zero_mul]

def GrowthControl (N : ℕ) (Q : Finset ℕ) (C : ℝ) (f : Finset ℕ → ℝ) :=
  ∀ S ⊆ Q, |f S| ≤ C * exp (-harmonic Q) * env N S

set_option maxHeartbeats 900000 in
theorem cov_bound (s : I → ℕ) (i : I) (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ U)
    (hc : 0 < C) (F : Finset ℕ → ℝ) (hf : GrowthControl (Fintype.card I) Q C F)
    (R : Finset ℕ) (hr : R ⊆ Q) (f : Finset ℕ → ℝ) (hb : GrowthControl (Fintype.card I) R C f)
    (hc0 : avg (periodOf Q) (fun x => f (active R (x+s i))) = 0) :
    |avg (periodOf Q) (fun x => f (active R (x+s i)) * ∏ j ∈ univ.erase i, F (active Q (x+s j)))| ≤
      2 * (∑ q ∈ R, ∑ j ∈ univ.erase i, collision (s i) (s j) q) * fog (Fintype.card I) (4*C) U := by
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  let G (x : ℕ) := ∏ j ∈ univ.erase i, F (active Q (x+s j))
  induction R using Finset.induction_on generalizing f with
  | empty =>
    simp only [active,filter_empty,avg_const (period_pos pq)] at hc0
    simp [active,hc0,avg_const (period_pos pq)]
  | @insert p R hne ih =>
    have hp := hr (mem_insert_self p R)
    have pp : (1:ℝ) ≤ p := by exact_mod_cast (pq p hp).pos
    have rsub : R ⊆ Q.erase p := by
      intro q h;exact mem_erase.mpr ⟨fun e => hne (e ▸ h),hr (mem_insert_of_mem h)⟩
    let H (S : Finset ℕ) := f S - f (insert p S)
    let B (x : ℕ) := H (active R x)
    let g (S : Finset ℕ) := (1-1/(p:ℝ))*f S + 1/(p:ℝ)*f (insert p S)
    let T (x : ℕ) := 1/(p:ℝ)-hit p (x+s i)
    have pb : Period (periodOf (Q.erase p)) B := by
      intro x y e
      have h : periodOf R ∣ periodOf (Q.erase p) := prod_dvd_prod_of_subset _ _ _ rsub
      exact congrArg H (active_period (e.of_dvd h))
    have eq (x) : f (active (insert p R) (x+s i)) = T x * B (x+s i) + g (active R (x+s i)) := by
      rw [active_insert];unfold T B H g hit;split <;> ring
    have hg0 : avg (periodOf Q) (fun x => g (active R (x+s i))) = 0 := by
      have e : avg (periodOf Q) (fun x => T x * B (x+s i)) = 0 := drop_coordinate pq hp B pb _
      simp only [eq,avg,sum_add_distrib,add_div] at hc0
      unfold avg at e ⊢;linarith
    let W := C * exp (-harmonic (insert p R))
    have wp : 0 < W := by unfold W;positivity
    have h1 (S) (h : S ⊆ R) : |f S| ≤ W*env N S ∧ |f (insert p S)| ≤ W*(2*env N S) :=
      ⟨hb _ (h.trans (subset_insert ..)),(hb _ (insert_subset_insert p h)).trans
        (mul_le_mul_of_nonneg_left (env_insert _ _ _ hn) wp.le)⟩
    have hg : GrowthControl N R C g := by
      intro S h
      obtain ⟨h0,h2⟩ := h1 S h
      apply (abs_add_le ..).trans
      have hp' : 1/(p:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num) pp |>.trans (by norm_num)
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp'),abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ))]
      apply (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left h2 (by positivity))).trans
      have e : W*exp (1/(p:ℝ)) = C*exp (-harmonic R) := by
        unfold W harmonic;rw [sum_insert hne,mul_assoc,← exp_add];congr 2;ring
      rw [← e]
      linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (1/(p:ℝ))) (mul_pos wp (env_pos N S)).le]
    have leC (U : Finset ℕ) : C*exp (-harmonic U) ≤ C := mul_le_of_le_one_right hc.le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold harmonic;positivity)))
    have hl (x) : |B x| ≤ 4*C * env N (active (Q.erase p) x) := by
      obtain ⟨h1,h2⟩ := h1 _ (active_sub (Q:=R) (x:=x))
      apply (abs_sub ..).trans
      have a : W*env N (active R x) ≤ C*env N (active (Q.erase p) x) :=
        mul_le_mul (leC _) (env_mono (active_mono rsub x) N) (env_pos ..).le hc.le
      linarith only [h1,h2,a,mul_pos hc (env_pos N (active (Q.erase p) x))]
    have e1 := term_bound s i pq hp hs hc F (fun S h => (hf S h).trans
      (mul_le_mul_of_nonneg_right (leC _) (env_pos ..).le)) B pb hl
    have e2 := ih (rsub.trans (erase_subset ..)) g hg hg0
    have e3 : avg (periodOf Q) (fun x => f (active (insert p R) (x+s i))*G x) =
        avg (periodOf Q) (fun x => T x*B (x+s i)*G x) + avg (periodOf Q) (fun x => g (active R (x+s i))*G x) := by
      simp only [eq,avg,add_mul,sum_add_distrib,add_div]
    change |avg (periodOf Q) (fun x => f (active (insert p R) (x+s i))*G x)| ≤ _
    rw [e3,sum_insert hne,mul_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add e1 e2)

lemma active_average_bound (s : I → ℕ) (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ U)
    (hc : 0 < C) (F : Finset ℕ → ℝ) (hf : GrowthControl (Fintype.card I) Q C F) :
    |avg (periodOf Q) (fun x => ∏ j, F (active Q (x+s j)))| ≤ fog (Fintype.card I) (4*C) U := by
  apply (abs_avg_le ..).trans
  apply le_trans _ (env_product s pq hs (by positivity : 0 ≤ 4*C))
  apply avg_mono;intro x;rw [abs_prod]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _);intro j _
  apply (hf _ active_sub).trans
  have h : exp (-harmonic Q) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold harmonic;positivity))
  exact mul_le_mul_of_nonneg_right (by nlinarith) (env_pos ..).le

lemma unique_cov (s : I → ℕ) (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ U)
    (hc : 0 < C) (F : Finset ℕ → ℝ) (hf : GrowthControl (Fintype.card I) Q C F)
    (hc0 : avg (periodOf Q) (fun x => F (active Q x)) = 0) (hd : 0 < D) (hD : ∀ p ∈ Q, D ≤ p)
    (hm : 0 < m) (hl : ∀ j, s j < 2^m) (i : I) (hi : UniqueAt s i) :
    |avg (periodOf Q) (fun x => ∏ j, F (active Q (x+s j)))| ≤
      2*(1+harmonic U)*fog (Fintype.card I) (4*C) U * (Fintype.card I * (m:ℝ)/D) := by
  let S := univ.erase i
  have h0 := (avg_shift (period_pos pq) (f:=fun x => F (active Q x))
    (fun _ _ h => congrArg F (active_period h)) (s i)).trans hc0
  have h := cov_bound s i pq hs hc F hf Q Subset.rfl F hf h0
  have e (x) := (mul_prod_erase univ (fun j => F (active Q (x+s j))) (mem_univ i)).symm
  simp_rw [e]
  apply h.trans
  rw [sum_comm]
  have hb : (∑ j ∈ S, ∑ q ∈ Q, collision (s i) (s j) q) ≤ Fintype.card I *((1+harmonic U)*(m:ℝ)/D) := by
    have hn : 0 ≤ harmonic U := by unfold harmonic;positivity
    apply (sum_le_sum (fun j hj => collide_sum pq hs hd hD (hl i) (hl j)
      (fun e => (mem_erase.mp hj).1 (hi j e).symm) hm)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  have hp : 0 ≤ fog (Fintype.card I) (4*C) U := by unfold fog;positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) hp).trans_eq (by ring)
#print axioms unique_cov
end LeastPrimeBitBounds.Narrow
