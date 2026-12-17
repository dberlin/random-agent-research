module
public import BudgetBridge
public import MainResult
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace BooleanTransfer.Bridge
open Finset Real Filter GrowingBudget
open scoped Classical
variable {m k M N T : ℕ} {K : ℝ} {s : Scale} {A B : Finset (Fin m)}

/-- Retain the stronger 9/10 exponent needed by the Boolean application.
Here 3H≥4, so the tower leaves a factor of at least 16. -/
theorem side_nine_tenths (hk : 1 ≤ K) (hr : InRange K s) (hm : tower K < (m:ℝ))
    (ha : s.Admissible A B) : m^9 ≤ A.card^10 := by
  have hp : 0 < (m:ℝ) := (show 0 < tower K from exp_pos _).trans hm
  have hH : (2:ℝ) ≤ s.H := by
    have he : 2 ≤ s.H := by
      rw [hr.1]; unfold cap D
      have hp' : 0 < K+1 := by linarith
      have hd : 0 < ⌈K+1⌉₊ := by positivity
      have hd' : 0 < (depth K+1)^2 := by positivity
      have h : 1 ≤ ⌈K+1⌉₊ * (depth K+1)^2 := Nat.mul_pos hd hd'
      simp only [mul_assoc]; omega
    exact_mod_cast he
  have he : 16 * (-log s.p) ≤ log m := by
    have h := log_le_log (show 0 < tower K from exp_pos _) hm.le
    unfold tower at h; rw [log_exp,←hr.1] at h
    have hpow : 16 * exp (12 * (s.H:ℝ) * log 2) ≤ exp (15 * (s.H:ℝ) * log 2) := by
      rw [show (16:ℝ) = exp ((4:ℕ)*log 2) by rw [exp_nat_mul,exp_log (by norm_num)]; norm_num,
        ← exp_add,exp_le_exp]
      push_cast; nlinarith only [mul_le_mul_of_nonneg_right hH (show 0 ≤ log 2 by positivity), half_le_log_two]
    nlinarith only [h,hr.2.2,mul_le_mul_of_nonneg_right hpow (show 0 ≤ log 2 by positivity)]
  have hs : 0 < exp (-(3*(s.H:ℝ)*log 2)) * s.p * m := mul_pos (mul_pos (exp_pos _) s.pos) hp
  have hl : (m:ℝ)^9 ≤ (exp (-(3*(s.H:ℝ)*log 2)) * s.p * m)^10 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,
      log_mul (mul_pos (exp_pos _) s.pos).ne' hp.ne',log_mul (exp_pos _).ne' s.pos.ne',log_exp]
    push_cast
    nlinarith only [he,range_lower hk hr,hH,
      mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) s.H)]
  exact_mod_cast hl.trans (pow_le_pow_left₀ hs.le ha.lower 10)

theorem side_integer {a u : ℕ} (hu : side a ≤ u) : 2^(255*a) ≤ u^256 := by
  have he : (2:ℝ)^(255*a) = (side a)^256 := by
    unfold side
    conv_lhs => rw [← exp_log (show 0 < (2:ℝ)^(255*a) by positivity),log_pow]
    conv_rhs => rw [← exp_nat_mul]
    congr 1; push_cast; ring
  have h := he.le.trans (pow_le_pow_left₀ (exp_pos _).le hu 256)
  exact_mod_cast h

/-- The translated program yields an accepted box by the one-sided
list estimate with no exceptional points. -/
theorem translated_box (hk : 1 ≤ K) (Q : GrowingBudget.Program m N) (ht : (T:ℝ) ≤ K*m)
    (hne : (Q.accepted T).Nonempty) (hlarge : tower K < (m:ℝ)) (hcost : Q.cost T < (m:ℝ)/tower K)
    (lists : ListEstimate m K) :
    ∃ (A B : Finset (Fin m)) (z : GrowingBudget.Input m), Disjoint A B ∧ m^9 ≤ A.card^10 ∧
      A.card ≤ B.card ∧ ProductAt Q T A B z := by
  have hr : 0 < segments K := by unfold segments; positivity
  have hw : T ≤ segments K * GrowingBudget.width K m := by
    have hh := (div_le_iff₀ (show (0:ℝ) < segments K by positivity)).mp
      (Nat.le_ceil (K*m / segments K))
    change K*m ≤ (GrowingBudget.width K m:ℝ)*segments K at hh
    rw [mul_comm (GrowingBudget.width K m:ℝ)] at hh
    exact_mod_cast ht.trans hh
  obtain ⟨t,v,H,ht',hsrc,hsink,hfit,hcount⟩ := Q.common_cut hr hw hne
  obtain ⟨hne',hsmall⟩ := Q.fiber_deficiency ht hne hcost hcount
  obtain ⟨L,hL,paths⟩ := GrowingBudget.Program.decision_lists H hfit
  subst H
  obtain ⟨s,hrange,hsucc⟩ := lists L hne' hsmall
  obtain ⟨C⟩ := hsucc ∅ (by rw [card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,A,B,_,ha,hprod⟩ := C.rectangle paths hsrc hsink ht'
  exact ⟨A,B,z,ha.disjoint,side_nine_tenths hk hrange hlarge ha,ha.order,hprod⟩

def exterior (A B : Finset (Fin m)) (z : GrowingBudget.Input m) : Cube m :=
  fun i => if i ∈ A ∪ B then 0 else bits _ z i

theorem box_eq (h : Disjoint A B) (z : GrowingBudget.Input m) (u : Bits A) (v : Bits B) :
    bits _ (box A B z u v) = exterior A B z + ext0 B (bits _ v) + ext0 A (bits _ u) := by
  funext i
  by_cases ha : i ∈ A
  · have hb : i ∉ B := fun hb => disjoint_left.mp h ha hb
    simp [bits,box,exterior,ext0,ha,hb]
  · by_cases hb : i ∈ B <;> simp [bits,box,exterior,ext0,ha,hb]

/-- Precise reduction of the Boolean rectangle hypothesis. There is no
arithmetic moment assumption or soundness condition on the accepted set. -/
theorem rectangle_of_lists
    (lists : ∀ m ≥ M, ∀ K : ℝ, 1 ≤ K → tower K < m → ListEstimate m K) : RectangleInput M := by
  intro m hm k hk N T P hn ht h
  rw [← card_eq P] at h
  obtain ⟨hne,hl,hc⟩ := small_cost (translate P) hn h
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨A,B,z,hd,ha,hab,U,V,hu,hv,hacc⟩ := translated_box hk' (translate P)
    (by exact_mod_cast ht) hne hl hc (lists _ hm _ hk' hl)
  refine ⟨A,B,U.image (bits A),V.image (bits B),exterior A B z,hd,ha,hab,?_,?_,?_⟩
  · rw [card_image_of_injective _ (bits A).injective]; exact side_integer hu
  · rw [card_image_of_injective _ (bits B).injective]; exact side_integer hv
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [← box_eq hd, accept_iff]; exact hacc u hu v hv

def EventualLists := ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → ListEstimate m K

theorem eventual_quantitative (lists : EventualLists) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 70 ≤ n, ∀ k ≥ 1, ∀ {N T} (P : FullProgram n N), T ≤ k*n →
      ∀ c : Bit, (∀ x, P.accepts T (wireEquiv _ _ _ x) → largeFamily hn x = c) →
      2^n * (P.accepted T).card^(2*rate k) ≤ (N*2^n)^(2*rate k) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 lists
  filter_upwards [eventually_ge_atTop (70*max M 65536)] with n h₀ hn k hk N T P ht c hs
  exact quantitative (rectangle_of_lists hM) hn h₀ hk P ht c hs

theorem eventual_semantic_size (lists : EventualLists) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 70 ≤ n, ∀ k ≥ 1, ∀ {N} (P : FullProgram n N) (c : Bit),
      (∀ x t, P.Path (wireEquiv _ _ _ x) P.source P.sink t → largeFamily hn x = c) →
      (∀ x, largeFamily hn x = c →
        ∃ f, P.Reads (wireEquiv _ _ _ x) P.source P.sink f ∧ ∀ i, f i ≤ k) →
      2^(n/rate k) ≤ 2*N := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 lists
  filter_upwards [eventually_ge_atTop (70*max M 65536)] with n h₀ hn k hk N P c hs hw
  exact semantic_read_size (rectangle_of_lists hM) hn h₀ hk P c hs hw

theorem eventual_time (lists : EventualLists) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 70 ≤ n, ∀ {N T} (P : FullProgram n N), N ≤ n^d →
      ∀ c, Decides hn P T c → n * loglog n ≤ 2^55 * T * (logloglog n)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 lists
  exact eventually_atTop.2 (eventual_deadline (rectangle_of_lists hM) d)

#print axioms side_nine_tenths
#print axioms rectangle_of_lists
#print axioms eventual_quantitative
#print axioms eventual_semantic_size
#print axioms eventual_time
end BooleanTransfer.Bridge
