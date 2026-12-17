module
public import AdaptiveScale

@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real
open scoped Classical

abbrev Paint (r : ℕ) := Fin r → Option Bool
variable {m r w k l : ℕ}

def atom (p : ℝ) (b : Option Bool) := if b = none then 1-2*p else p
def wt (p : ℝ) (c : Paint r) := ∏ j, atom p (c j)
lemma wt_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (c : Paint r) : 0 ≤ wt p c := by
  apply prod_nonneg; intro i _; unfold atom; split <;> linarith
lemma norm (p : ℝ) : ∑ c : Paint r, wt p c = 1 := by
  unfold wt; rw [← Fintype.prod_sum (fun _ : Fin r => atom p)]
  apply prod_eq_one; intro i _; simp [Fintype.sum_option,atom]

lemma expectation (p : ℝ) (R : Finset (Fin r)) (g : Option Bool → ℝ) :
    ∑ c : Paint r, wt p c * ∏ j ∈ R, g (c j) = (∑ b, atom p b * g b)^R.card := by
  let f := fun (j : Fin r) b => atom p b * (if j ∈ R then g b else 1)
  have eq (c : Paint r) : wt p c * ∏ j ∈ R, g (c j) = ∏ j, f j (c j) := by
    simp only [wt,f,prod_mul_distrib,Fintype.prod_ite_mem]
  rw [sum_congr rfl (fun c _ => eq c), ← Fintype.prod_sum f]
  have h (i : Fin r) : ∑ b, f i b = if i ∈ R then ∑ b, atom p b * g b else 1 := by
    by_cases hi : i ∈ R
    · simp [f,hi]
    · simp [f,hi,Fintype.sum_option,atom]
  rw [prod_congr rfl (fun i _ => h i),Fintype.prod_ite_mem,prod_const]

def allRead (c : Paint r) (b : Bool) (R : Finset (Fin r)) := ∀ j ∈ R, c j = some b
def flag (c : Paint r) (b : Bool) (R : Finset (Fin r)) : ℝ := if allRead c b R then 1 else 0

def outside (c : Paint r) (b : Bool) (R : Finset (Fin r)) := R.filter fun j => c j ≠ some (!b)
def predict (c : Paint r) (b : Bool) (R : Finset (Fin r)) (l : ℕ) :=
  (outside c b R).card = l ∧ allRead c b (outside c b R)
def mistake (c : Paint r) (b : Bool) (R : Finset (Fin r)) (l : ℕ) :=
  ¬ (allRead c b R ↔ predict c b R l)

theorem flag_mean (p : ℝ) (b : Bool) (R : Finset (Fin r)) :
    ∑ c : Paint r, wt p c * flag c b R = p^R.card := by
  have e (c : Paint r) : flag c b R = ∏ j ∈ R, if c j = some b then (1:ℝ) else 0 := by
    unfold flag; split
    · rename_i h; exact (prod_eq_one fun i hi => ite_eq_left (h i hi)).symm
    · rename_i h; unfold allRead at h; push Not at h
      obtain ⟨j,hj,h⟩ := h
      exact (prod_eq_zero hj (ite_eq_right h)).symm
  simp_rw [e]
  rw [expectation p R (fun v => if v = some b then 1 else 0)]
  simp [atom]

lemma mistake_upper (hk : 8 ≤ k) (hl : l < k) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (b : Bool) (R : Finset (Fin r)) :
    (∑ c : Paint r, wt p c * (if mistake c b R l then 1 else 0)) ≤
      if R.card = l then 0 else p^R.card * 3 * (2*k:ℝ)^gap R.card l := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : 0 < (k:ℝ) := by linarith
  have good (c : Paint r) (h : mistake c b R l) : R.card ≠ l ∧
      (allRead c b R ∨ predict c b R l) := by
    unfold mistake at h
    by_cases ha : allRead c b R
    · have eq : outside c b R = R := filter_true_of_mem (by intro i hi; simp [ha i hi])
      refine ⟨fun e => h (iff_of_true ha ?_),Or.inl ha⟩
      exact ⟨by rw [eq,e], by rw [eq]; exact ha⟩
    · have he : predict c b R l := by tauto
      refine ⟨fun e => ha ?_,Or.inr he⟩
      have eq := eq_of_subset_of_card_le (show outside c b R ⊆ R from filter_subset _ _) (e.trans he.1.symm).le
      exact eq ▸ he.2
  split
  · rename_i h; exact le_of_eq (sum_eq_zero fun c _ => by simp [show ¬mistake c b R l from fun h' => (good _ h').1 h])
  let g := fun v : Option Bool => if v = some b then (1:ℝ) else if v = some (!b) then (k:ℝ)⁻¹ else 0
  have major (c : Paint r) : (if mistake c b R l then (1:ℝ) else 0) ≤
      (k:ℝ)^(R.card-l) * ∏ j ∈ R, g (c j) := by
    split
    · rename_i h; rcases (good c h).2 with h|h
      · rw [prod_eq_one (f:=fun j => g (c j)) (fun i hi => by simp [g,h i hi]),mul_one]
        exact one_le_pow₀ hk'
      · have eq : ∏ j ∈ R, g (c j) = ((k:ℝ)⁻¹)^(R.card-l) := by
          rw [← prod_sdiff (filter_subset (fun j => c j ≠ some (!b)) R)]
          change (∏ j ∈ R \ outside c b R, g (c j)) * (∏ j ∈ outside c b R, g (c j)) = _
          rw [prod_eq_one (s:=outside c b R) (fun i hi => by simp [g,h.2 i hi]),mul_one]
          have sub : outside c b R ⊆ R := filter_subset _ _
          rw [← h.1,← card_sdiff_of_subset sub,← prod_const]
          apply prod_congr rfl
          intro j hj
          have he : c j = some (!b) := by simp [outside,mem_sdiff] at hj; tauto
          simp [g,he]
        rw [eq,← mul_pow,mul_inv_cancel₀ hk0.ne',one_pow]
    · apply mul_nonneg (by positivity); apply prod_nonneg
      intro i _; unfold g; split_ifs <;> positivity
  have avg : ∑ v, atom p v * g v = p * (1+(k:ℝ)⁻¹) := by
    cases b <;> simp [Fintype.sum_option,atom,g] <;> ring
  calc
    _ ≤ ∑ c : Paint r, (k:ℝ)^(R.card-l) * (wt p c * ∏ j ∈ R, g (c j)) := by
      apply sum_le_sum; intro c _; rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (major c) (wt_nonneg hp hp' c)
    _ = (k:ℝ)^(R.card-l) * (p * (1+(k:ℝ)⁻¹))^R.card := by rw [← mul_sum,expectation,avg]
    _ ≤ _ := by
      let z := 1+(k:ℝ)⁻¹
      have hz : z ≤ 2 := by unfold z; linarith [inv_le_one_of_one_le₀ hk']
      have hz' : 0 ≤ z := by unfold z; positivity
      have hz1 : 1 ≤ z := by unfold z; simp
      have he : z^k ≤ 3 := by
        have h : z ≤ exp ((k:ℝ)⁻¹) := by unfold z; linarith [add_one_le_exp ((k:ℝ)⁻¹)]
        apply (pow_le_pow_left₀ hz' h k).trans
        rw [← exp_nat_mul,mul_inv_cancel₀ hk0.ne']; exact exp_one_lt_three.le
      have hr : z^R.card ≤ 3*2^(R.card-l) := by
        apply le_trans (pow_le_pow_right₀ hz1 (show R.card ≤ k+(R.card-l) by omega))
        rw [pow_add]; gcongr
      rw [mul_pow]
      apply le_trans (b:= (k:ℝ)^(R.card-l) * (p^R.card * (3*2^(R.card-l))))
      · gcongr
      rw [show (k:ℝ)^(R.card-l) * (p^R.card * (3*2^(R.card-l))) =
          p^R.card * 3 * (2*k:ℝ)^(R.card-l) by rw [mul_pow]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by unfold gap; omega)) (by positivity)

namespace Forest
variable (F : Forest m r w)

def deg (x : Input m) (i : Fin m) := (F.readers x i).card
def core (c : Paint r) (b : Bool) (x : Input m) := univ.filter fun i => allRead c b (F.readers x i)
def errors (c : Paint r) (b : Bool) (x : Input m) (l : ℕ) := univ.filter fun i => mistake c b (F.readers x i) l
def mainSize (c : Paint r) (b : Bool) (x : Input m) (l : ℕ) :=
  ∑ i ∈ univ.filter (fun i => F.deg x i = l), flag c b (F.readers x i)

lemma errors_mean (x : Input m) (hk : 8 ≤ k) (h : Peak (F.deg x) k l) (b : Bool) :
    ∑ c : Paint r, wt (bias k l) c * ((F.errors c b x l).card:ℝ) ≤ 24*k*q k * mass (F.deg x) k l := by
  have hp := q_pos hk
  have hb : 0 ≤ bias k l := pow_nonneg hp.le _
  have hu : bias k l ≤ 1/2 := (bias_le hk h.small).trans (by nlinarith [q_tiny hk])
  let S := univ.image (F.deg x)
  let a := (2*k:ℝ)*q k
  let M := mass (F.deg x) k l
  have hm : 0 ≤ M := by unfold M mass freq; positivity
  have hv : 0 ≤ a := by unfold a; positivity
  have hu' : a ≤ 1/2 := by unfold a; linarith [kq_bound hk]
  simp only [errors, ← sum_boole (R:=ℝ),mul_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun i _ => mistake_upper hk h.small hb hu b (F.readers x i)))
  rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=F.deg x) (fun i hi => mem_image_of_mem _ hi)]
  apply le_trans (b:=∑ j ∈ S, 3*M * (if j = l then 0 else a^gap j l))
  · apply sum_le_sum; intro j _
    change (∑ i ∈ univ.filter (fun i => F.deg x i = j), if F.deg x i = l then (0:ℝ) else
      bias k l ^ F.deg x i * 3 * (2*k:ℝ)^gap (F.deg x i) l) ≤ _
    rw [sum_congr rfl (g:=fun _ => if j = l then (0:ℝ) else bias k l ^ j * 3 * (2*k:ℝ)^gap j l)
      (fun i hi => by rw [(mem_filter.mp hi).2]),sum_const,nsmul_eq_mul]
    by_cases e : j = l
    · simp [e]
    simp only [ite_eq_right e]
    unfold a M
    rw [mul_pow (2*k:ℝ) (q k)]
    have z := mul_le_mul_of_nonneg_right (h.decay j) (show 0 ≤ (2*k:ℝ)^gap j l by positivity)
    unfold freq at z
    linarith only [z]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (geometric a hv hu' S l) (by positivity : 0 ≤ 3*M)).trans
  unfold M a; exact le_of_eq (by ring)
end Forest
end AdaptiveDivisorBounds
