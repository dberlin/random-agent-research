module
public import RankTest
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section
namespace DivisorProfiles
open Finset Filter
noncomputable section
variable {X Y : Type} {b : ℕ} {A B C : X → Y → ℝ} {f : X → Y → Bool} {ε : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else 0

def Near (ε : ℝ) (f : X → Y → Bool) (A : X → Y → ℝ) := ∀ x y, |A x y - bit (f x y)| ≤ ε

/-- Finite lotteries over matrices of rank at most `2^b`, not a rank
bound on their average. Arbitrary real probabilities are allowed. -/
inductive Mix (b : ℕ) : (X → Y → ℝ) → Prop where
  | pure (A : X → Y → ℝ) (rank : RankLE A (2^b)) (unit : ∀ x y, A x y ∈ Set.Icc 0 1) : Mix b A
  | coin {A B : X → Y → ℝ} (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Mix b A → Mix b B →
      Mix b (fun x y => p*A x y + (1-p)*B x y)

private theorem interpolate {p a b : ℝ} (hp : p ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : p*a + (1-p)*b ∈ Set.Icc 0 1 := by
  constructor
  · exact add_nonneg (mul_nonneg hp.1 ha.1) (mul_nonneg (sub_nonneg.mpr hp.2) hb.1)
  · linarith [mul_le_mul_of_nonneg_left ha.2 hp.1,mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr hp.2)]

theorem Mix.unit (h : Mix b A) : ∀ x y, A x y ∈ Set.Icc 0 1 := by
  induction h with
  | pure _ _ h => exact h
  | coin _ hp _ _ ih jh => exact fun x y => interpolate hp (ih x y) (jh x y)

theorem Mix.flip (h : Mix b A) : Mix (b+1) (fun x y => 1 - A x y) := by
  induction h with
  | pure A hr h =>
    apply Mix.pure
    · simpa only [sub_eq_add_neg,neg_one_mul] using ((RankLE.const 1).add (hr.scale (-1))).mono
        (show 1+2^b ≤ 2^(b+1) by rw [pow_succ]; have := Nat.two_pow_pos b; omega)
    · exact fun x y => ⟨sub_nonneg.mpr (h x y).2,sub_le_self _ (h x y).1⟩
  | coin p hp _ _ ih jh =>
    convert Mix.coin p hp ih jh using 1
    funext x y; ring

theorem Near.flip (h : Near ε f A) : Near ε (fun x y => !(f x y)) (fun x y => 1-A x y) := by
  intro x y
  have e : bit (!(f x y)) = 1 - bit (f x y) := by cases f x y <;> simp [bit]
  dsimp only; rw [e,show 1-A x y-(1-bit (f x y)) = -(A x y-bit (f x y)) by ring,abs_neg]
  exact h _ _

private def maj (a b c : ℝ) := a*b + c*(a+b+(-2)*(a*b))

private theorem maj_unit {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) : maj a b c ∈ Set.Icc 0 1 := by
  have one : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have zero : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  rw [show maj a b c = c*(a*1+(1-a)*b)+(1-c)*(a*b+(1-a)*0) by unfold maj; ring]
  exact interpolate hc (interpolate ha one hb) (interpolate ha hb zero)

private theorem majority (ha : Mix b A) (hb : Mix b B) (hc : Mix b C) :
    Mix (3*b+2) (fun x y => maj (A x y) (B x y) (C x y)) := by
  induction ha with
  | coin p hp _ _ ih jh =>
    convert Mix.coin p hp ih jh using 1
    funext x y; unfold maj; ring
  | pure A ra ua =>
    induction hb with
    | coin p hp _ _ ih jh =>
      convert Mix.coin p hp ih jh using 1
      funext x y; unfold maj; ring
    | pure B rb ub =>
      induction hc with
      | coin p hp _ _ ih jh =>
        convert Mix.coin p hp ih jh using 1
        funext x y; unfold maj; ring
      | pure C rc uc =>
        apply Mix.pure _ _ (fun x y => maj_unit (ua _ _) (ub _ _) (uc _ _))
        apply ((ra.mul rb).add (rc.mul ((ra.add rb).add ((ra.mul rb).scale (-2))))).mono
        rw [pow_add,mul_comm 3 b,pow_mul]
        have h : 1 ≤ 2^b := Nat.two_pow_pos _
        nlinarith only [Nat.mul_le_mul_right ((2^b)^2) h]

private theorem improve {a δ : ℝ} (h : 0 ≤ a) (h' : a ≤ δ) (hd : δ ≤ 1/2) :
    maj a a a ≤ (3*δ-2*δ^2)*a := by
  have hh := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 3-2*(δ+a) by linarith)
  unfold maj; linarith only [mul_nonneg hh h]

theorem amplify {δ : ℝ} (hd : 0 ≤ δ) (hu : δ < 1/2) (he : 0 < ε) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {X Y : Type} {b : ℕ} {A : X → Y → ℝ} {f : X → Y → Bool}, Mix b A → Near δ f A →
      ∃ M, Mix (H*(b+1)) M ∧ Near ε f M := by
  let q := 3*δ-2*δ^2
  have q0 : 0 ≤ q := by unfold q; nlinarith
  have q1 : q < 1 := by unfold q; nlinarith
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).eventually (gt_mem_nhds he)).exists
  refine ⟨3^k,Nat.pow_pos (by decide),?_⟩
  intro X Y b A f ha h
  have aux (k : ℕ) : ∃ t M, t+1 = 3^k*(b+1) ∧ Mix t M ∧ Near (q^k*δ) f M := by
    induction k with
    | zero => exact ⟨b,A,by simp,ha,by simpa using h⟩
    | succ k ih =>
      obtain ⟨t,M,ht,hm,hn⟩ := ih
      refine ⟨_,_,?_,majority hm hm hm,?_⟩
      · rw [pow_succ]; linarith
      intro x y
      have hx := hn x y
      have h0 := hm.unit x y
      have hm' := maj_unit h0 h0 h0
      have lim : q^k*δ ≤ δ := mul_le_of_le_one_left hd (pow_le_one₀ q0 q1.le)
      dsimp only
      rw [pow_succ',mul_assoc]
      cases hxy : f x y
      · rw [hxy] at hx
        simp only [bit,Bool.false_eq_true,ite_false,sub_zero,abs_of_nonneg h0.1,abs_of_nonneg hm'.1] at hx ⊢
        exact (improve h0.1 (hx.trans lim) hu.le).trans (mul_le_mul_of_nonneg_left hx q0)
      · rw [hxy] at hx
        simp only [bit,ite_true,abs_sub_comm (M x y) 1,abs_sub_comm (maj _ _ _) 1,
          abs_of_nonneg (sub_nonneg.mpr h0.2),abs_of_nonneg (sub_nonneg.mpr hm'.2)] at hx ⊢
        rw [show 1-maj (M x y) (M x y) (M x y) = maj (1-M x y) (1-M x y) (1-M x y) by unfold maj; ring]
        exact (improve (sub_nonneg.mpr h0.2) (hx.trans lim) hu.le).trans (mul_le_mul_of_nonneg_left hx q0)
  obtain ⟨t,M,ht,hm,hn⟩ := aux k
  refine ⟨M,?_,fun x y => (hn x y).trans ((mul_le_of_le_one_right (by positivity : 0 ≤ q^k)
    (by linarith : δ ≤ 1)).trans hk.le)⟩
  rw [← ht]
  clear hn
  induction hm with
  | pure M hr h => exact Mix.pure M (hr.mono (Nat.pow_le_pow_right (by decide) (by omega))) h
  | coin p hp _ _ ih jh => exact Mix.coin p hp ih jh

theorem rescale (hb : RankLE A (2^b)) (he : 0 ≤ ε) (ha : Near ε f A) :
    ∃ M, Mix (b+1) M ∧ Near (2*ε/(1+2*ε)) f M := by
  let M := fun x y => (1+2*ε)⁻¹ * (A x y + ε)
  have h : 0 < 1+2*ε := by linarith
  have unit (x y) : M x y ∈ Set.Icc 0 1 := by
    have a := abs_le.mp (ha x y)
    have c : bit (f x y) ∈ Set.Icc 0 1 := by cases f x y <;> simp [bit]
    unfold M
    exact ⟨mul_nonneg (by positivity) (by linarith [c.1]),(inv_mul_le_iff₀ h).mpr (by linarith [c.2])⟩
  refine ⟨M,Mix.pure _ (((hb.add (RankLE.const ε)).scale _).mono
    (by rw [pow_succ]; have := Nat.two_pow_pos b; omega)) unit,?_⟩
  intro x y
  have a := abs_le.mp (ha x y)
  cases hxy : f x y <;> rw [hxy] at a <;> simp only [bit,Bool.false_eq_true,ite_false,ite_true,M,abs_le] at a ⊢ <;>
    constructor <;> field_simp <;> linarith

/-- A two-party protocol tree; the last output may be a local function
of either player's entire private input. -/
inductive Protocol (X Y : Type) where
  | outL (f : X → Bool)
  | outR (f : Y → Bool)
  | left (f : X → Bool) (yes no : Protocol X Y)
  | right (f : Y → Bool) (yes no : Protocol X Y)

namespace Protocol

def cost : Protocol X Y → ℕ
  | outL _ | outR _ => 0
  | left _ a b | right _ a b => max a.cost b.cost + 1

def run : Protocol X Y → X → Y → Bool
  | outL g,x,_ => g x
  | outR g,_,y => g y
  | left g a b,x,y => if g x then a.run x y else b.run x y
  | right g a b,x,y => if g y then a.run x y else b.run x y

private theorem rank (P : Protocol X Y) : RankLE (fun x y => bit (P.run x y)) (2^P.cost) := by
  induction P with
  | outL g => exact ⟨Unit,inferInstance,by simp [cost],fun _ x => bit (g x),fun _ _ => 1,by simp [run]⟩
  | outR g => exact ⟨Unit,inferInstance,by simp [cost],fun _ _ => 1,fun _ y => bit (g y),by simp [run]⟩
  | left g a b ha hb =>
    obtain ⟨I,inst,hi,u,v,e⟩ := ha
    obtain ⟨J,inst',hj,w,z,d⟩ := hb
    refine ⟨I ⊕ J,inferInstance,?_,Sum.elim (fun i x => if g x then u i x else 0)
      (fun i x => if g x then 0 else w i x),Sum.elim v z,fun x y => ?_⟩
    · rw [cost,Fintype.card_sum,pow_succ,mul_two]
      exact Nat.add_le_add (hi.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
        (hj.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    · cases hg : g x <;> simp [Fintype.sum_sum_type,run,hg,e x y,d x y]
  | right g a b ha hb =>
    obtain ⟨I,inst,hi,u,v,e⟩ := ha
    obtain ⟨J,inst',hj,w,z,d⟩ := hb
    refine ⟨I ⊕ J,inferInstance,?_,Sum.elim u w,Sum.elim (fun i y => if g y then v i y else 0)
      (fun i y => if g y then 0 else z i y),fun x y => ?_⟩
    · rw [cost,Fintype.card_sum,pow_succ,mul_two]
      exact Nat.add_le_add (hi.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
        (hj.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    · cases hg : g y <;> simp [Fintype.sum_sum_type,run,hg,e x y,d x y]
end Protocol

/-- Arbitrary finite public randomness, represented by binary lotteries
with arbitrary real bias, is sampled before the deterministic protocol. -/
inductive Public (b : ℕ) : (X → Y → ℝ) → Prop where
  | tree (P : Protocol X Y) (h : P.cost ≤ b) : Public b (fun x y => bit (P.run x y))
  | coin {A B : X → Y → ℝ} (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Public b A → Public b B →
      Public b (fun x y => p*A x y + (1-p)*B x y)

theorem Public.mix (h : Public b A) : Mix b A := by
  induction h with
  | tree P hp =>
    apply Mix.pure _ (P.rank.mono (Nat.pow_le_pow_right (by decide) hp))
    intro x y; cases P.run x y <;> simp [bit]
  | coin p hp _ _ ih jh => exact Mix.coin p hp ih jh

#print axioms amplify
#print axioms Public.mix
end
end DivisorProfiles
