module
public import AdaptiveGroups
@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds.Forest
open Finset GrowingBudget Real
open scoped Classical
variable {m r w k l : ℕ} (F : Forest m r w)

lemma variance (x : Input m) (b : Bool) (hk : 8 ≤ k) (h : Peak (F.deg x) k l) :
    ∑ c : Paint r, wt (bias k l) c * (F.mainSize c b x l - mass (F.deg x) k l)^2 ≤
      mass (F.deg x) k l * (k*w:ℝ) := by
  let p := bias k l
  let D := univ.filter (fun i => F.deg x i = l)
  let R := F.readers x
  let M := mass (F.deg x) k l
  let X := fun c => F.mainSize c b x l
  have hp : 0 ≤ p := pow_nonneg (q_pos hk).le _
  have hu : p ≤ 1 := (bias_le hk h.small).trans (pow_le_one₀ (q_pos hk).le (q_le hk))
  have mean : ∑ c : Paint r, wt p c * X c = M := by
    unfold X mainSize
    simp only [mul_sum]
    rw [sum_comm]
    change ∑ i ∈ D, ∑ c, wt p c * flag c b (R i) = _
    rw [sum_congr (s₁:=D) rfl (g:=fun _ => p^l) (fun i hi => (flag_mean p b (R i)).trans
      (congrArg (p^·) (show (R i).card = l from (mem_filter.mp hi).2))),sum_const,nsmul_eq_mul]
    rfl
  have row (i) (hi : i ∈ D) :
      ∑ j ∈ D, ∑ c, wt p c * (flag c b (R i) * flag c b (R j)) ≤
        p^l * (M + k*w:ℝ) := by
    let S := (R i).biUnion (F.read x)
    have ri : (R i).card = l := (mem_filter.mp hi).2
    have sc : (D.filter fun j => j ∈ S).card ≤ k*w := by
      apply (card_le_card (show D.filter (· ∈ S) ⊆ S from fun _ hj => (mem_filter.mp hj).2)).trans
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => F.width x j)).trans
      simpa [ri] using Nat.mul_le_mul_right w h.small.le
    have pair (j) (hj : j ∈ D) :
        ∑ c, wt p c * (flag c b (R i) * flag c b (R j)) ≤
          p^l * (p^l + if j ∈ S then 1 else 0) := by
      have e (c) : flag c b (R i) * flag c b (R j) = flag c b (R i ∪ R j) := by
        have iff : allRead c b (R i ∪ R j) ↔ allRead c b (R i) ∧ allRead c b (R j) := by
          simp [allRead]; grind
        simp only [flag,iff]; split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
      simp_rw [e]
      rw [flag_mean]
      split
      · have hle := card_le_card (subset_union_left (s₁:=R i) (s₂:=R j))
        apply (pow_le_pow_of_le_one hp hu (ri ▸ hle : l ≤ (R i ∪ R j).card)).trans
        nlinarith [sq_nonneg (p^l)]
      · rename_i hh
        have hd : Disjoint (R i) (R j) := by
          apply disjoint_left.mpr; intro a ha ha'
          exact hh (mem_biUnion.mpr ⟨a,ha,(mem_filter.mp ha').2⟩)
        rw [card_union_of_disjoint hd,ri,show (R j).card = l from (mem_filter.mp hj).2,pow_add,add_zero]
    apply (sum_le_sum pair).trans
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp l)
    exact add_le_add le_rfl (by exact_mod_cast sc)
  have second : ∑ c : Paint r, wt p c * (X c)^2 ≤ M * (M + k*w) := by
    unfold X mainSize
    simp only [sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    apply le_trans (b:=∑ _ ∈ D, p^l * (M+k*w))
    · apply sum_le_sum; intro i hi; rw [sum_comm]; exact row i hi
    · rw [sum_const,nsmul_eq_mul,← mul_assoc]; exact le_rfl
  change ∑ c : Paint r, wt p c * (X c - M)^2 ≤ M * (k*w:ℝ)
  have e (c) : wt p c * (X c - M)^2 = wt p c * X c^2 - 2*M*(wt p c * X c) + M^2 * wt p c := by ring
  rw [sum_congr rfl (fun c _ => e c),sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,mean,norm]
  linarith

def Good (k l : ℕ) (c : Paint r) (x : Input m) (b : Bool) :=
  let M := mass (F.deg x) k l
  M/2 ≤ F.mainSize c b x l ∧ F.mainSize c b x l ≤ 3*M/2 ∧
    ((F.errors c b x l).card:ℝ) ≤ 1024*k*q k*M

def Regular (k l : ℕ) (c : Paint r) (x : Input m) := ∀ b, F.Good k l c x b

lemma failure (x : Input m) (hk : 8 ≤ k) (hm : 0 < m) (hw : 128*(k:ℝ)*w ≤ m*unitRate k)
    (h : Peak (F.deg x) k l) (b : Bool) :
    (∑ c : Paint r, wt (bias k l) c * (if F.Good k l c x b then 0 else 1)) ≤ 1/8 := by
  let p := bias k l
  let M := mass (F.deg x) k l
  let X := fun c => F.mainSize c b x l
  let E := fun c => ((F.errors c b x l).card:ℝ)
  have hM : 0 < M := (mul_pos (Nat.cast_pos.mpr hm) (rate_pos hk)).trans_le h.large
  have hp : 0 ≤ p := pow_nonneg (q_pos hk).le _
  have hu : p ≤ 1/2 := (bias_le hk h.small).trans (by nlinarith [q_tiny hk,q_pos hk])
  have hq := q_pos hk
  have hk' : 0 < k := by omega
  let Y := 1024*k*q k*M
  have hy : 0 < Y := by unfold Y; positivity
  have bnd (c : Paint r) : (if F.Good k l c x b then (0:ℝ) else 1) ≤
      4*(X c - M)^2/M^2 + E c/Y := by
    have e : 0 ≤ E c := by unfold E; positivity
    have h₁ : 0 ≤ 4*(X c - M)^2/M^2 := by positivity
    have h₂ : 0 ≤ E c/Y := by positivity
    split
    · positivity
    · rename_i hh
      change ¬ (M/2 ≤ X c ∧ X c ≤ 3*M/2 ∧ E c ≤ Y) at hh
      by_cases t : Y ≤ E c
      · exact ((one_le_div hy).mpr t).trans (le_add_of_nonneg_left h₁)
      apply le_trans _ (le_add_of_nonneg_right h₂)
      rw [le_div_iff₀ (by positivity)]
      rcases lt_or_ge (X c) (M/2) with h|h
      · nlinarith [mul_nonneg (show 0 ≤ M-2*X c by linarith) (show 0 ≤ 3*M-2*X c by linarith)]
      · have h' : 3*M/2 < X c := lt_of_not_ge fun u => hh ⟨h,u,(not_le.mp t).le⟩
        nlinarith [mul_nonneg (show 0 ≤ 2*X c-M by linarith) (show 0 ≤ 2*X c-3*M by linarith)]
  apply le_trans (b:=∑ c : Paint r, (4 * (wt p c * (X c - M)^2)/M^2 + (wt p c * E c)/Y))
  · apply sum_le_sum; intro c _
    apply (mul_le_mul_of_nonneg_left (bnd c) (wt_nonneg hp hu c)).trans_eq; ring
  have divsum (f : Paint r → ℝ) (z : ℝ) : ∑ i, f i / z = (∑ i, f i) / z := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib,divsum,divsum,← mul_sum]
  apply le_trans (b:=1/16+1/16) _ (by norm_num)
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    have hh : 128*(k:ℝ)*w ≤ M := hw.trans h.large
    have hv : ∑ c : Paint r, wt p c * (X c - M)^2 ≤ M * (k*w:ℝ) := F.variance x b hk h
    nlinarith only [hv,mul_le_mul_of_nonneg_left hh hM.le,sq_nonneg M]
  · rw [div_le_iff₀ hy]
    apply (F.errors_mean x hk h b).trans
    unfold Y M
    linarith only [show 0 ≤ (k:ℝ)*q k*mass (F.deg x) k l from mul_nonneg (by positivity) hM.le]

theorem choose_paint (H : Finset (Input m)) (hk : 8 ≤ k) (hl : l < k) (hm : 0 < m)
    (hw : 128*(k:ℝ)*w ≤ m*unitRate k) (h : ∀ x ∈ H, Peak (F.deg x) k l) :
    ∃ c : Paint r, 3*H.card ≤ 4*(H.filter (F.Regular k l c)).card := by
  let p := bias k l
  have hp : 0 ≤ p := pow_nonneg (q_pos hk).le _
  have hu : p ≤ 1/2 := (bias_le hk hl).trans (by nlinarith [q_tiny hk,q_pos hk])
  have h₁ (x) (hx : x ∈ H) : (3/4:ℝ) ≤ ∑ c : Paint r, wt p c * (if F.Regular k l c x then 1 else 0) := by
    have f (b) := F.failure x hk hm hw (h x hx) b
    have h₂ : ∑ c : Paint r, wt p c ≤ ∑ c : Paint r,
        (wt p c * (if F.Regular k l c x then 1 else 0) + wt p c * (if F.Good k l c x true then 0 else 1) +
        wt p c * (if F.Good k l c x false then 0 else 1)) := by
      apply sum_le_sum; intro c _
      simp only [Regular,Bool.forall_bool]
      have := wt_nonneg hp hu c
      by_cases a : F.Good k l c x true <;> by_cases b : F.Good k l c x false <;> simp [a,b]
      linarith
    rw [norm,sum_add_distrib,sum_add_distrib] at h₂
    unfold p at *; linarith only [h₂,f true,f false]
  obtain ⟨c,_,hc⟩ := exists_max_image (univ : Finset (Paint r))
    (fun c => (H.filter (F.Regular k l c)).card) univ_nonempty
  refine ⟨c,?_⟩
  have he := sum_le_sum h₁
  rw [sum_const,nsmul_eq_mul,sum_comm] at he
  simp only [← mul_sum,sum_boole] at he
  have up : (H.card:ℝ) * (3/4) ≤ ∑ d : Paint r, wt p d * (H.filter (F.Regular k l c)).card := by
    apply he.trans; apply sum_le_sum; intro d hd
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc d hd)) (wt_nonneg hp hu d)
  rw [← sum_mul,norm,one_mul] at up
  exact_mod_cast (show 3*(H.card:ℝ) ≤ 4*(H.filter (F.Regular k l c)).card by linarith)

end AdaptiveDivisorBounds.Forest
