module
public import SharedSummaries.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {n : ℕ} {G : Type}

def av (f : Word n → ℝ) := (∑ x, f x) / (Fintype.card (Word n) : ℝ)

@[simp] theorem av_const (c : ℝ) : av (n := n) (fun _ => c) = c := by
  simp [av, mul_div_cancel_left₀]

theorem av_mono {f g : Word n → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem av_congr {f g : Word n → ℝ} (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)

theorem av_add (f g : Word n → ℝ) : av (fun x => f x + g x) = av f + av g := by
  rw [av, sum_add_distrib, add_div]; rfl

theorem av_mul (c : ℝ) (f : Word n → ℝ) : av (fun x => c * f x) = c * av f := by
  rw [av, ← mul_sum,mul_div_assoc]; rfl

theorem av_sum (s : Finset G) (f : G → Word n → ℝ) :
    av (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av (f i) := by
  simp only [av, ← sum_div]; rw [sum_comm]

theorem av_shift (f : Word n → ℝ) (u : Word n) : av (fun x => f (x + u)) = av f := by
  unfold av; rw [← Equiv.sum_comp (Equiv.addRight u) f]; rfl

def sw (i : Fin n) (x : Word n) := x + Pi.single i 1

@[simp] theorem sw_sw (i : Fin n) (x : Word n) : sw i (sw i x) = x := by
  simp [sw,add_assoc,← Pi.single_add,show (1:Bit)+1=0 by decide]

theorem sw_comm (i j : Fin n) (x : Word n) : sw i (sw j x) = sw j (sw i x) := by
  unfold sw; ac_rfl

theorem av_pair (i : Fin n) (f : Word n → ℝ) :
    av (fun x => (f x + f (sw i x))/2) = av f := by
  simp only [div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,av_mul,av_add,sw,av_shift]; ring

def Reads (S : Finset (Fin n)) (f : Word n → ℝ) := ∀ i, i ∉ S → ∀ x, f (sw i x) = f x

private theorem all_sw (f : Word n → ℝ) (h : Reads ∅ f) (x y : Word n) : f x = f y := by
  suffices ∀ S : Finset (Fin n), ∀ z : Word n, (∀ i, i ∉ S → z i = y i) → f z = f y from
    this univ x (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => intro z hz; rw [show z = y from funext fun i => hz i (by simp)]
  | @insert i S hi ih =>
    intro z hz
    by_cases e : z i = y i
    · apply ih z; intro j hj
      by_cases a : j = i
      · rwa [a]
      exact hz j (by simp [a,hj])
    rw [← h i (by simp) z]
    apply ih; intro j hj
    by_cases a : j = i
    · subst j
      rcases bit_cases (z i) with hx|hx <;> rcases bit_cases (y i) with hy|hy <;>
        simp [sw,hx,hy,show (1:Bit)+1=0 by decide] at e ⊢
    simp [sw,Pi.single_eq_of_ne a,hz j (by simp [a,hj])]

private theorem exp_average (s : Finset G) (v : G → ℝ) (k : ℝ) (hk : 0 < k) (hc : (s.card:ℝ) ≤ k) :
    k * (exp ((∑ g ∈ s, v g)/k) - 1) ≤ ∑ g ∈ s, (exp (v g)-1) := by
  let m := (∑ g ∈ s, v g)/k
  have step (u : ℝ) : (u-m+1) * exp m ≤ exp u := by
    exact (mul_le_mul_of_nonneg_right (add_one_le_exp (u-m)) (exp_pos m).le).trans_eq
      (by rw [← exp_add, sub_add_cancel])
  have h := sum_le_sum (s := s) fun g _ => step (v g)
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have hb := mul_le_mul_of_nonneg_left (step 0) (sub_nonneg.mpr hc)
  rw [exp_zero] at hb
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  change k*(exp m-1) ≤ _
  have e : k*m = ∑ g ∈ s, v g := by unfold m; field_simp
  linarith only [h,hb,congrArg (· * exp m) e]

private def integrate (i : Fin n) (f : Word n → ℝ) (x : Word n) :=
  log ((exp (f x) + exp (f (sw i x)))/2)

private theorem integrate_exp (i : Fin n) (f : Word n → ℝ) (x : Word n) :
    exp (integrate i f x) = (exp (f x) + exp (f (sw i x)))/2 := exp_log (by positivity)

private theorem integrate_swap (i : Fin n) (f : Word n → ℝ) (x : Word n) :
    integrate i f (sw i x) = integrate i f x := by simp [integrate,add_comm]

private theorem integrate_reads (i : Fin n) (f : Word n → ℝ) (S) (h : Reads S f) :
    Reads (S.erase i) (integrate i f) := by
  intro j hj x
  by_cases e : j = i
  · subst j; exact integrate_swap ..
  have hn : j ∉ S := fun h => hj (mem_erase.mpr ⟨e,h⟩)
  simp only [integrate,sw_comm i j,h j hn]

private theorem holder_pair (s : Finset G) (f : G → Word n → ℝ) (S : G → Finset (Fin n))
    (reads : ∀ g ∈ s, Reads (S g) (f g)) (i : Fin n) (k : ℝ) (hk : 0 < k)
    (hc : ((s.filter fun g => i ∈ S g).card:ℝ) ≤ k) (x : Word n) :
    (exp ((∑ g ∈ s, f g x)/k) + exp ((∑ g ∈ s, f g (sw i x))/k))/2 ≤
      exp ((∑ g ∈ s, integrate i (f g) x)/k) := by
  let T := s.filter fun g => i ∈ S g
  let u := fun g => integrate i (f g) x
  let m := (∑ g ∈ s, u g) / k
  have bd (y : Word n) (hy : y = x ∨ y = sw i x) :
      k * (exp (((∑ g ∈ s, f g y)/k)-m) - 1) ≤ ∑ g ∈ T, (exp (f g y - u g) - 1) := by
    have e : (∑ g ∈ T, (f g y-u g)) = ∑ g ∈ s, (f g y-u g) := by
      apply sum_subset (filter_subset _ _)
      intro g hg hn
      have h := reads g hg i (fun hi => hn (mem_filter.mpr ⟨hg,hi⟩)) x
      rcases hy with rfl|rfl <;> simp [u,integrate,h,show ∀ t : ℝ, (t+t)/2 = t by intro; ring]
    have a := exp_average T (fun g => f g y-u g) k hk hc
    rwa [e,sum_sub_distrib,sub_div] at a
  have h := add_le_add (bd x (.inl rfl)) (bd (sw i x) (.inr rfl))
  rw [← sum_add_distrib,sum_eq_zero (s := T)] at h
  · rw [exp_sub,exp_sub] at h
    change _ ≤ exp m
    have hp : 0 < exp m := exp_pos _
    rw [← mul_add] at h
    have hh := nonpos_of_mul_nonpos_right h hk
    field_simp at hh
    linarith
  · intro g _
    rw [exp_sub,exp_sub]
    unfold u; rw [integrate_exp]; field_simp; ring

/-- Repeated Hölder over individual independent sign coordinates. -/
theorem read_exp (s : Finset G) (f : G → Word n → ℝ) (S : G → Finset (Fin n))
    (reads : ∀ g ∈ s, Reads (S g) (f g)) (k : ℝ) (hk : 0 < k)
    (hc : ∀ i, ((s.filter fun g => i ∈ S g).card:ℝ) ≤ k) :
    av (fun x => exp ((∑ g ∈ s, f g x)/k)) ≤
      exp ((∑ g ∈ s, log (av fun x => exp (f g x)))/k) := by
  suffices ∀ A : Finset (Fin n), (∀ g ∈ s, S g ⊆ A) →
      av (fun x => exp ((∑ g ∈ s, f g x)/k)) ≤
        exp ((∑ g ∈ s, log (av fun x => exp (f g x)))/k) from this univ (fun _ _ => subset_univ _)
  intro A
  induction A using Finset.induction_on generalizing f S with
  | empty =>
    intro h
    have e (x) : (∑ g ∈ s, f g x) = ∑ g ∈ s, log (av fun z => exp (f g z)) := by
      apply sum_congr rfl
      intro g hg
      have hr : Reads ∅ (f g) := by simpa [subset_empty.mp (h g hg)] using reads g hg
      rw [av_congr (g := fun _ => exp (f g x)) (fun z => congrArg exp (all_sw _ hr z x)),av_const,log_exp]
    simp_rw [e,av_const]; exact le_rfl
  | @insert i A hi ih =>
    intro h
    let F := fun g => integrate i (f g)
    let D := fun g => (S g).erase i
    have hd (j) : ((s.filter fun g => j ∈ D g).card:ℝ) ≤ k := by
      apply le_trans _ (hc j)
      apply Nat.cast_le.mpr; apply card_le_card
      intro g hg
      exact mem_filter.mpr ⟨(mem_filter.mp hg).1,(mem_erase.mp (mem_filter.mp hg).2).2⟩
    have hh := ih F D (fun g hg => integrate_reads i _ _ (reads g hg)) hd (by
      intro g hg j hj
      exact (mem_insert.mp (h g hg (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1)
    rw [← av_pair i (fun x => exp ((∑ g ∈ s, f g x)/k))]
    refine (av_mono (holder_pair s f S reads i k hk (hc i))).trans (hh.trans_eq ?_)
    have e (g) : av (fun x => exp (F g x)) = av (fun x => exp (f g x)) := by
      simp only [F,integrate_exp]; exact av_pair _ _
    simp_rw [e]

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

theorem av_nonneg {f : Word n → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

theorem read_tail (s : Finset G) (f : G → Word n → ℝ) (S : G → Finset (Fin n))
    (reads : ∀ g ∈ s, Reads (S g) (f g)) (k : ℝ) (hk : 0 < k)
    (hc : ∀ i, ((s.filter fun g => i ∈ S g).card:ℝ) ≤ k)
    (hf : ∀ g ∈ s, ∀ x, 0 ≤ f g x ∧ f g x ≤ 1) (u : ℝ) :
    av (fun x => flag (u ≤ ∑ g ∈ s, f g x)) ≤ exp ((2 * (∑ g ∈ s, av (f g)) - u)/(2*k)) := by
  let F := fun g x => (1/2:ℝ) * f g x
  have log_le (g) (hg : g ∈ s) : log (av fun x => exp (F g x)) ≤ av (f g) := by
    have lo : 1 ≤ av (fun x => exp (F g x)) := (av_const (n:=n) 1).symm.le.trans
      (av_mono fun x => one_le_exp (mul_nonneg (by norm_num) (hf g hg x).1))
    apply (log_le_sub_one_of_pos (by linarith : 0 < av fun x => exp (F g x))).trans
    have hh (x) : exp (F g x) ≤ 1 + f g x := by
      rw [← neg_neg (F g x),exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
      obtain ⟨a,b⟩ := hf g hg x
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (-(F g x))) (by linarith))
      unfold F; nlinarith
    have mu := av_mono hh
    rw [av_add,av_const] at mu
    linarith
  have h := read_exp s F S (fun g hg i hi x => by unfold F; rw [reads g hg i hi x]) k hk hc
  rw [show (2 * (∑ g ∈ s, av (f g)) - u)/(2*k) = (∑ g ∈ s, av (f g))/k - u/(2*k) by ring,
    exp_sub,le_div_iff₀ (exp_pos _),mul_comm,← av_mul]
  refine le_trans (av_mono ?_) (h.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (sum_le_sum log_le) hk.le)))
  intro x
  unfold flag F
  split
  · rename_i he
    rw [mul_one,← mul_sum,exp_le_exp]
    field_simp; linarith
  · rw [mul_zero]; exact (exp_pos _).le

#print axioms read_tail
#print axioms read_exp
end AlignedCells
