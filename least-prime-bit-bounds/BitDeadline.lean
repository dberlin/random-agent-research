module
public import BitCover
public import AdaptiveDeadline
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Real Finset Filter GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical
variable {m k w T : ℕ}

/-- The low two fixed bits are 01, and the top bit is one. The other
`m = n - 3` bits are the coordinates queried by the program. -/
theorem number_bits (x : Input m) : number x =
    2^((m+3)-1)+1+∑ j, if x j then 2^(j.val+2) else 0 := by
  rw [number,GrowingBudget.FreqModel.value_bits_sum,mul_add,mul_sum]
  have e (j : Fin m) : 4*(if x j then 2^j.val else 0) = (if x j then 2^(j.val+2) else 0) := by
    split <;> simp [pow_add,mul_comm]
  simp_rw [e]
  rw [show m+3-1 = m+2 by omega,pow_add];ring

def indicated (x : Input m) : Bool := decide ((number x).minFac / 2 % 2 = 1)
def residue (a : Bool) : ZMod 4 := if a then 3 else 1

lemma indicated_of_residue (x : Input m) (a : Bool) (h : ((number x).minFac : ZMod 4) = residue a) :
    indicated x = a := by
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast] at he
  cases a
  · rw [show (residue false).val = 1 by decide] at he
    unfold indicated;simp;omega
  · rw [show (residue true).val = 3 by decide] at he
    unfold indicated;simp;omega

/-- State, layer and the bit just read determine the next state. The
accepting output is absorbing; neither queries nor paths are read-limited. -/
def Absorbs (P : BP m w) := ∀ t i b, P.output i = true → P.output (P.next t i b) = true
def By (P : BP m w) (T : ℕ) (x : Input m) := ∃ t ≤ T, x ∈ P.accepted t

def SeparatesBy (P : BP m w) (T : ℕ) (a : Bool) :=
  (∀ x, Squarefree (number x) → indicated x = a → By P T x) ∧
  (∀ x, Squarefree (number x) → indicated x ≠ a → ¬ By P T x)

def SolvesAt (P : BP m w) (T : ℕ) (a : Bool) :=
  ∀ x, Squarefree (number x) → (x ∈ P.accepted T ↔ indicated x = a)

lemma SeparatesBy.solvesAt {P : BP m w} {a : Bool} (hs : SeparatesBy P T a) (hp : Absorbs P) :
    SolvesAt P T a := by
  intro x hx
  constructor
  · intro h;exact Classical.byContradiction fun e => hs.2 x hx e ⟨T,le_rfl,h⟩
  intro h
  obtain ⟨t,ht,hx⟩ := hs.1 x hx h
  rw [BP.mem_accepted] at hx ⊢
  clear hs
  induction T,ht using Nat.le_induction with
  | base => exact hx
  | succ i hi ih => exact hp i _ _ ih

def reverseOutput (P : BP m w) : BP m w := {P with output := fun i => !(P.output i)}
lemma reverse_mem (P : BP m w) (x : Input m) : x ∈ (reverseOutput P).accepted T ↔ x ∉ P.accepted T := by
  have eq (t : ℕ) : (reverseOutput P).run x t = P.run x t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [BP.run,ih];rfl
  rw [BP.mem_accepted,eq,BP.mem_accepted]
  simp [reverseOutput]

lemma choose_output {P : BP m w} {a : Bool} (hs : SolvesAt P T a) (M : Finset (Input m)) :
    ∃ (D : BP m w) (b : Bool), SolvesAt D T b ∧ M.card ≤ 2*(M ∩ D.accepted T).card := by
  by_cases e : M.card ≤ 2*(M ∩ P.accepted T).card
  · exact ⟨P,a,hs,e⟩
  refine ⟨reverseOutput P,!a,?_,?_⟩
  · intro x hx; rw [reverse_mem,hs x hx];cases indicated x <;> cases a <;> decide
  have sub : M ⊆ (M ∩ P.accepted T) ∪ (M ∩ (reverseOutput P).accepted T) := by
    intro x hx; simp only [mem_union,mem_inter,reverse_mem,hx,true_and,or_not]
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

lemma both_bands : ∀ᶠ m : ℕ in atTop, ∀ {k h}, Valid m k h → ∀ a : Bool,
    ∃ Q U, SieveModel.Band m k h Q U ∧ ∀ p ∈ Q, (p:ZMod 4) = residue a := by
  have h0 : IsUnit (residue false) := by rw [show residue false = 1 by decide];exact isUnit_one
  have h1 : IsUnit (residue true) := by rw [show residue true = -1 by decide];exact isUnit_one.neg
  filter_upwards [select_band h0,select_band h1] with m f g k h v a
  cases a
  · exact f v
  · exact g v

set_option maxHeartbeats 500000 in
theorem deadline_log : ∀ᶠ m : ℕ in atTop, ∀ {w T k : ℕ} {S : ℝ} (P : BP m w) (a : Bool),
    SolvesAt P T a → 1 ≤ S → (w:ℝ) ≤ 2^S → 8 ≤ k → T+2*m ≤ k*m →
      log (m/S) ≤ 10^9*(k:ℝ)^2*log k := by
  filter_upwards [both_bands,eventually_gt_atTop 0] with m bands mp w T k S P a hP hS hw hk ht
  have sp : 0 < S := by linarith
  have kp : 0 < k := by omega
  have hp := Nat.zero_lt_of_lt P.start.isLt
  have hu : log w ≤ S := by
    have h := log_le_log (by positivity) hw
    rw [log_rpow (by norm_num)] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left log_two_le sp.le,sp]
  by_cases h : 1000*(SieveModel.order k:ℝ) ≤ log m
  · have v := valid_order hk h
    apply le_trans (b:=512*(k:ℝ)^2*log k) _ (by gcongr; norm_num)
    apply space_log hk mp hS
    by_contra! small
    have e := (lt_div_iff₀ (by positivity : (0:ℝ)<2^32*(k:ℝ)^2)).mp small
    have hr : (k:ℝ)^2 ≤ m*(q k)^(4*k^2) := by
      linarith only [e,mul_le_mul_of_nonneg_right hS (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
    have hl : log w*(k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32 := by
      linarith only [e,mul_le_mul_of_nonneg_right hu (sq_nonneg (k:ℝ))]
    obtain ⟨D,b,hD,hm⟩ := choose_output hP (SieveModel.marks m (1024*window m k (SieveModel.order k)))
    obtain ⟨Q,U,hb,hq⟩ := bands v (!b)
    apply hb.contradiction D ht hr hl _ hm
    intro x hx sf hin
    have hc := indicated_of_residue x (!b) (hq _ hin)
    rw [(hD x sf).mp hx] at hc
    cases b <;> contradiction
  · rw [log_div (by positivity) sp.ne']
    linarith only [h,(order_bounds hk).2.2.2,log_nonneg hS,log_natCast_nonneg m]

/-- Uniform in width, deadline, space upper bound and choice of accepting class. -/
theorem deadline_space : ∀ᶠ m : ℕ in atTop, ∀ {w T : ℕ} {S : ℝ} (P : BP m w) (a : Bool),
    Absorbs P → SeparatesBy P T a → 1 ≤ S → (w:ℝ) ≤ 2^S →
    let k := max 8 (2+⌈(T:ℝ)/m⌉₊)
    (m:ℝ) * (2:ℝ)^(-(10^9*(k:ℝ)^2*logb 2 k)) ≤ S := by
  filter_upwards [deadline_log,eventually_gt_atTop 0] with m hl hm w T S P a hp hs hS hw
  have h := hl (k:=budget m T) P a (hs.solvesAt hp) hS hw (le_max_left 8 _) (budget_fit hm)
  have sp : 0 < S := by linarith
  have lp : 0 < log 2 := by positivity
  change (m:ℝ)*(2:ℝ)^(-(10^9*(budget m T:ℝ)^2*logb 2 (budget m T))) ≤ S
  rw [Real.rpow_def_of_pos (by norm_num),← exp_log (show 0 < (m:ℝ) by positivity),← exp_add,
    ← log_le_log_iff (exp_pos _) sp,log_exp]
  rw [log_div (by positivity) sp.ne'] at h
  unfold logb
  rw [show log 2 * -(10^9*(budget m T:ℝ)^2*(log (budget m T)/log 2)) =
    -(10^9*(budget m T:ℝ)^2*log (budget m T)) by field_simp]
  linarith

#print axioms number_bits
#print axioms deadline_log
#print axioms deadline_space
end LeastPrimeBitBounds
