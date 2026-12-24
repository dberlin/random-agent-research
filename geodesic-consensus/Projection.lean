module

public import Geodesic
public import Masks
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical

noncomputable section
variable {I : Type} [DecidableEq I] {s t : Finset I} {c p q : ℝ}

def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_true {P : Prop} (h : P) : bit P = 1 := ite_eq_left h
@[simp] lemma bit_false {P : Prop} (h : ¬P) : bit P = 0 := ite_eq_right h
lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by unfold bit; split_ifs <;> grind

lemma toss_down (s : Finset I) {f : Finset I → ℝ} (h : Antitone f)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1) : toss s q f ≤ toss s p f := by
  let r := (q-p)/(1-p)
  have a : 0 < 1-p := by linarith
  have hr : r ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) a.le,(div_le_iff₀ a).mpr (by linarith)⟩
  have e : p+(1-p)*r = q := by unfold r; field_simp; ring
  rw [← e,← toss_union]
  refine toss_mono ⟨hp,by linarith⟩ fun R _ => ?_
  exact (toss_mono hr (g := fun _ => f R) (fun T _ => h subset_union_left)).trans_eq (toss_const ..)

lemma toss_smaller (hs : t ⊆ s) {f : Finset I → ℝ} (h : Antitone f) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    toss s p f ≤ toss t p f := by
  have e : s \ (s \ t) = t := by ext i; simp; grind
  exact (toss_mono hp (g := fun R => f (R \ (s \ t))) (fun _ _ => h sdiff_subset)).trans_eq
    (by rw [toss_restrict,e])

/-- Projecting to several independent masks is necessary for projecting to
one draw of their union. No random target is needed. -/
lemma amplify (s : Finset I) (G : Finset I → Prop) (h : ∀ {R T}, R ⊆ T → G T → G R)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t ≤ m*p ∧ toss s t (fun R => bit (G R)) ≤ (toss s p (fun R => bit (G R)))^m := by
  let f := fun R => bit (G R)
  have hf (R) : 0 ≤ f R := by unfold f bit; split <;> simp
  have g : 0 ≤ toss s p f := by
    simpa using (toss_mono hp (s := s) (f := fun _ => 0) (g := f) fun R _ => hf R)
  induction m with
  | zero =>
    refine ⟨0,le_rfl,zero_le_one,by simp,?_⟩
    rw [toss_zero,pow_zero]; unfold bit; split <;> simp
  | succ m ih =>
    obtain ⟨t,h0,ht,h1,e⟩ := ih
    refine ⟨p+(1-p)*t,add_nonneg hp.1 (mul_nonneg (sub_nonneg.mpr hp.2) h0),?_,?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr ht)]
    · push_cast; nlinarith [mul_nonneg hp.1 h0]
    rw [← toss_union,pow_succ']
    have k (R T : Finset I) : f (R ∪ T) ≤ f R * f T := by
      by_cases u : G (R ∪ T)
      · unfold f; rw [bit_true u,bit_true (h subset_union_left u),bit_true (h subset_union_right u)]; simp
      · exact (bit_false u).le.trans (mul_nonneg (hf _) (hf _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e g)
    rw [mul_comm,← toss_mul]
    refine toss_mono hp fun R _ => ?_
    rw [mul_comm,← toss_mul]
    exact toss_mono ⟨h0,ht⟩ fun T _ => k R T

variable [Fintype I]

def fair (f : Word I → ℝ) : ℝ := (1/2:ℝ)^(Fintype.card I) * ∑ x, f x

def density (C : Set (Word I)) := fair fun x => bit (x ∈ C)

def agrees (x y : Word I) := univ.filter fun i => x i = y i

def realize (x : Word I) (R : Finset I) : Word I := fun i => if i ∈ R then x i else !x i

lemma realizes (x : Word I) (R : Finset I) : agrees x (realize x R) = R := by
  ext i; by_cases h : i ∈ R <;> simp [agrees,realize,h]

lemma fair_mask (x : Word I) (f : Word I → ℝ) :
    toss univ (1/2) (fun R => f (realize x R)) = fair f := by
  have eq : univ.powerset = (univ : Finset (Finset I)) := by ext; simp
  have m (R : Finset I) : mass univ (1/2) R = (1/2:ℝ)^Fintype.card I := by
    rw [mass,show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,card_univ,Nat.add_sub_of_le (card_le_univ R)]
  have bij : Function.Bijective (realize x) := by
    refine ⟨Function.LeftInverse.injective (realizes x),fun y => ⟨agrees x y,?_⟩⟩
    funext i; simp [agrees,realize]; cases x i <;> cases y i <;> simp
  simp_rw [toss,eq,m,← mul_sum,fair]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective (realize x) bij) f

/-- Failure to match the given target is increasing in the chosen coordinates. -/
def projects (C : Set (Word I)) (x : Word I) (R : Finset I) := ∃ y ∈ C, R ⊆ agrees x y

def price (c : ℝ) := 1+Real.log (1/c)

lemma price_ge (hc : c ∈ Set.Ioc (0:ℝ) 1) : 1 ≤ price c := by
  unfold price
  exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hc.1).mpr hc.2))

lemma projection_half (C : Set (Word I)) (x : Word I) (s : Finset I)
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C) (hp : 0 ≤ p) (hsmall : 10 * price c * p ≤ 1) :
    1/2 ≤ toss s p (fun R => bit (projects C x R)) := by
  let G := projects C x
  have down : ∀ {R T}, R ⊆ T → G T → G R := by
    rintro R T h ⟨y,hy,e⟩; exact ⟨y,hy,h.trans e⟩
  have ad : Antitone (fun R => bit (G R)) := fun _ _ h => bit_mono (down h)
  have base : c ≤ toss s (1/2) (fun R => bit (G R)) := by
    refine le_trans ?_ (toss_smaller (subset_univ s) ad (by constructor <;> norm_num))
    unfold density at hC
    rw [← fair_mask x] at hC
    exact hC.trans (toss_mono (by constructor <;> norm_num) fun R _ =>
      bit_mono fun h => ⟨realize x R,h,(realizes x R).symm.subset⟩)
  let m := ⌈4 * price c⌉₊
  have h1 := price_ge hc
  have hu : (m : ℝ) ≤ 5 * price c := by
    have e : (m : ℝ) < 4 * price c + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have ht : p ≤ 1 := by nlinarith
  obtain ⟨t,h0,_,hb,ha⟩ := amplify s G down ⟨hp,ht⟩ m
  have hh : t ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hu hp]
  have e := (base.trans (toss_down s ad h0 hh (by norm_num))).trans ha
  by_contra! h
  have hn : 0 ≤ toss s p (fun R => bit (G R)) := by
    rw [← toss_const s p 0]; apply toss_mono ⟨hp,ht⟩; intro R _; unfold bit; split <;> simp
  have z : (1/2 : ℝ) ≤ Real.exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  have y := e.trans (pow_le_pow_left₀ hn (h.le.trans z) m)
  rw [← Real.exp_nat_mul,← Real.log_le_log_iff hc.1 (Real.exp_pos _),Real.log_exp] at y
  have hm : 4 * price c ≤ (m : ℝ) := Nat.le_ceil _
  unfold price at h1 hm
  rw [Real.log_div one_ne_zero hc.1.ne',Real.log_one] at h1 hm
  linarith

end
end GeodesicConsensus
