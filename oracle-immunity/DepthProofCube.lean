module
public import Endpoint

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Word Finset
open scoped Classical

/-- Product of finite weights; the factors need not be normalized. -/
def wt {ι α : Type} [Fintype ι] (p : ι → α → ℝ) (x : ι → α) := ∏ i, p i (x i)

theorem total {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → ℝ) :
    ∑ x, wt p x = ∏ i, ∑ a, p i a := (Fintype.prod_sum p).symm

theorem norm {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → ℝ)
    (h : ∀ i, ∑ a, p i a = 1) : ∑ x, wt p x = 1 := by rw [total]; simp [h]

theorem pos {ι α : Type} [Fintype ι] (p : ι → α → ℝ) (h : ∀ i a, 0 ≤ p i a)
    (x : ι → α) : 0 ≤ wt p x := prod_nonneg (fun i _ => h i _)

theorem factor {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (p g : ι → α → ℝ) :
    ∑ x, wt p x * ∏ i, g i (x i) = ∏ i, ∑ a, p i a * g i a := by
  rw [Fintype.prod_sum]; simp only [wt,prod_mul_distrib]

theorem marginal {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → ℝ)
    (h : ∀ i, ∑ a, p i a = 1) (i : ι) (g : α → ℝ) :
    ∑ x, wt p x * g (x i) = ∑ a, p i a * g a := by
  have e := factor p (fun j a => if i = j then g a else 1)
  simp only [Fintype.prod_ite_eq] at e
  rw [e,prod_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji,h]
  · simp

def coin (p : ℝ) (b : Bool) := if b then p else 1-p

@[simp] theorem coin_sum (p : ℝ) : ∑ b, coin p b = 1 := by simp [coin]

theorem coin_pos {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (b : Bool) : 0 ≤ coin p b := by
  cases b <;> simp [coin,h,h']

def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem ind_pos (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
@[simp] theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num
@[simp] theorem ind_yes {P : Prop} (h : P) : ind P = 1 := ite_eq_left h
@[simp] theorem ind_no {P : Prop} (h : ¬ P) : ind P = 0 := ite_eq_right h

theorem ind_not (P : Prop) : ind (¬P) = 1 - ind P := by by_cases h : P <;> simp [h]

theorem ind_all {ι : Type} [Fintype ι] (P : ι → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by simp [ind,Fintype.prod_boole]

theorem ind_ex {ι : Type} (s : Finset ι) (P : ι → Prop) :
    ind (∃ i ∈ s, P i) ≤ ∑ i ∈ s, ind (P i) := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i,hi,he⟩ := h
    exact (ind_le _).trans ((ind_yes he).symm.le.trans (single_le_sum (fun j _ => ind_pos (P j)) hi))
  · rw [ind_no h]; exact sum_nonneg (fun _ _ => ind_pos _)

theorem union_bound {ι α : Type} [Fintype α] (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (s : Finset ι) (P : ι → α → Prop) (ε : ℝ) (h : ∀ i ∈ s, ∑ x, p x * ind (P i x) ≤ ε) :
    ∑ x, p x * ind (∃ i ∈ s, P i x) ≤ s.card * ε := by
  calc
    _ ≤ ∑ x, ∑ i ∈ s, p x * ind (P i x) := sum_le_sum (fun x _ => by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ind_ex s (fun i => P i x)) (hp x))
    _ ≤ _ := by rw [sum_comm]; simpa using sum_le_card_nsmul s (fun i => ∑ x, p x * ind (P i x)) ε h

/-- Splitting product sampling into independent latent states and a second draw. -/
theorem disintegrate {ι α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [Fintype γ]
    (p : ι → α → ℝ) (q : ι → β → ℝ) (r : ι → β → γ → ℝ) (g : ι → β → γ → α)
    (h : ∀ i a, p i a = ∑ b, q i b * ∑ c, r i b c * ind (g i b c = a))
    (f : (ι → α) → ℝ) :
    ∑ x, wt p x * f x = ∑ y, wt q y * ∑ z, wt (fun i => r i (y i)) z * f (fun i => g i (y i) (z i)) := by
  have e (x : ι → α) : wt p x = ∑ y, wt q y * ∑ z, wt (fun i => r i (y i)) z *
      ind ((fun i => g i (y i) (z i)) = x) := by
    unfold wt
    simp only [h,Fintype.prod_sum,prod_mul_distrib]
    apply sum_congr rfl
    intro y _
    congr 1
    apply sum_congr rfl
    intro z _
    rw [funext_iff,ind_all]
  simp only [e,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp [ind,mul_ite,ite_mul,mul_assoc]

def fair {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :=
  ∑ x, wt (fun _ => coin (1/2)) x * f x

theorem fair_eq {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    fair f = ∑ x, (1/2:ℝ) ^ Fintype.card ι * f x := by
  have e (b : Bool) : coin (1/2) b = 1/2 := by cases b <;> norm_num [coin]
  simp only [fair,wt,e,prod_const,card_univ]

theorem fair_succ (n : ℕ) (f : (Fin (n+1) → Bool) → ℝ) :
    fair f = (fair (fun x => f (Fin.cons false x)) + fair (fun x => f (Fin.cons true x))) / 2 := by
  simp only [fair_eq,Fintype.card_fin]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
      (fun x => (1/2:ℝ)^(n+1) * f x), Fintype.sum_prod_type,
    Fintype.sum_bool]
  have cons (b) (x) : (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) (b,x) = Fin.cons b x := rfl
  simp only [cons,pow_succ]
  simp_rw [show ∀ a : ℝ, (1/2:ℝ)^n * (1/2) * a = (1/2)^n * a / 2 by intro a; ring,
    ← Finset.sum_div]
  ring

def put (w : Word) {n : ℕ} (x : Fin n → Bool) : Tape := fun i =>
  if h : i - len w < n then if i < len w then readBit w i else x ⟨i - len w,h⟩ else readBit w i

theorem put_cons (w : Word) (b : Bool) {n : ℕ} (x : Fin n → Bool) :
    put w (Fin.cons b x) = put (push w b) x := by
  funext i
  by_cases hi : i = len w
  · subst i; simp [put,len,readBit]
  have hb : readBit (push w b) i = readBit w i := by rw [readBit,ite_eq_right hi]
  by_cases hl : i < len w
  · simp [put,len,hb,hl,show i < len w + 1 by omega]
  have he : i - len w = (i - (len w + 1)) + 1 := by omega
  simp only [put,len,hb,he,ite_eq_right hl,ite_eq_right (show ¬i < len w + 1 by omega)]
  split_ifs <;> first | rfl | omega

theorem mean_fair (f : Predicate) (n : ℕ) (w : Word) :
    ((mean (fun x => bit (f (readBit x))) n w : ℚ) : ℝ) =
      fair (fun x : Fin n → Bool => ind (f (put w x) = true)) := by
  induction n generalizing w with
  | zero =>
    have e (x : Fin 0 → Bool) : put w x = readBit w := by funext i; simp [put]
    simp [mean,fair_eq,e,bit,ind,apply_ite Rat.cast]
  | succ n ih => rw [mean,fair_succ]; push_cast; simp only [ih,put_cons]

theorem prob_fair (n : ℕ) (f : Predicate) :
    (prob n f : ℝ) = fair (fun x : Fin n → Bool => ind (f (put empty x) = true)) := mean_fair f n empty

theorem put_empty {n : ℕ} (x : Fin n → Bool) (i : Fin n) : put empty x i = x i := by
  simp [put,len]

theorem fair_reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (f : (κ → Bool) → ℝ) :
    fair f = fair (fun x => f (fun i => x (e.symm i))) := by
  rw [fair_eq,fair_eq,Fintype.card_congr e]
  exact (Equiv.sum_comp (e.arrowCongr (Equiv.refl Bool)) _).symm

theorem fair_rows {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (f : (ι × κ → Bool) → ℝ) :
    fair f = ∑ x : ι → κ → Bool, wt (fun _ => wt (fun _ => coin (1/2))) x *
      f (fun i => x i.1 i.2) := by
  unfold fair
  apply Fintype.sum_equiv (Equiv.curry ι κ Bool)
  intro x
  unfold wt
  rw [Fintype.prod_prod_type]
  rfl

#print axioms prob_fair
#print axioms disintegrate
end Oracle.PH.Depth
end
