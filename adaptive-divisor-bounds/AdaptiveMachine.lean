module
public import AdaptiveRate

@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset Real Filter
open GrowingBudget (Input digits value)
open scoped Topology

/-- Width counts all the states, including halted states carried forward.
The transition functions can vary by layer. In particular the program need
not be acyclic as a graph on the state names. -/
structure Machine (m W : ℕ) where
  start : Fin W
  halt : ℕ → Fin W → Option Bool
  query : ℕ → Fin W → Fin (m+1)
  next : ℕ → Fin W → Bool → Fin W
  carry : ∀ t a b, halt t a = some b → halt (t+1) a = some b

variable {m W : ℕ}

/-- Ordinary branching programs use their node set (including sinks) as the
state set at every time. No syntactic read or termination condition. -/
structure Graph (m W : ℕ) where
  start : Fin W
  halt : Fin W → Option Bool
  query : Fin W → Fin (m+1)
  next : Fin W → Bool → Fin W

def Graph.unroll (G : Graph m W) : Machine m W :=
  ⟨G.start,fun _ => G.halt,fun _ => G.query,fun _ => G.next,fun _ _ _ h => h⟩

namespace Machine
variable (P : Machine m W)

def step (t : ℕ) (a : Fin W) (b : Bool) :=
  if P.halt t a = none then P.next t a b else a

def run (N : ℕ) : ℕ → Fin W
  | 0 => P.start
  | t+1 => P.step t (run N t) (N.testBit (P.query t (run N t)).val)

def AcceptedBy (T N : ℕ) := ∃ t ≤ T, P.halt t (P.run N t) = some true

def InRange (m N : ℕ) := 2^m ≤ N ∧ N < 2^(m+1)

/-- Only the accepting deadline is constrained: even on forbidden integers
there is no rejection deadline and no requirement about later behavior. -/
def Separates (T : ℕ) (y : Bool) := ∀ N, InRange m N →
  (Required m y N → P.AcceptedBy T N) ∧ (forbidden m N → ¬ P.AcceptedBy T N)

lemma deadline_iff (T N : ℕ) : P.AcceptedBy T N ↔ P.halt T (P.run N T) = some true := by
  constructor
  · rintro ⟨t,ht,ha⟩
    induction T, ht using Nat.le_induction with
    | base => exact ha
    | succ T _ ih =>
      rw [run,step,ite_eq_right (by rw [ih]; simp)]
      exact P.carry T _ _ ih
  · exact fun h => ⟨T,le_rfl,h⟩

/-- The leading digit has a fixed answer, so the substituted query is ignored. -/
def truncate (T : ℕ) (hm : 0 < m) : BP m W where
  start := P.start
  query t a := if h : (P.query t a).val < m then ⟨_,h⟩ else ⟨0,hm⟩
  next t a b := P.step t a (if (P.query t a).val < m then b else true)
  output a := decide (P.halt T a = some true)

lemma truncate_run (T : ℕ) (hm : 0 < m) (x : Input m) (t : ℕ) :
    (P.truncate T hm).run x t = P.run (value x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [BP.run,run,ih]
    let i := (P.query t (P.run (value x) t)).val
    change P.step t _ (if i < m then x (if h : i < m then ⟨i,h⟩ else ⟨0,hm⟩) else true) =
      P.step t _ ((value x).testBit i)
    congr 1
    by_cases hi : i < m
    · rw [ite_eq_left hi,dite_eq_left hi,value,Nat.testBit_two_pow_add_gt hi]
      exact (congrFun ((digits m).apply_symm_apply x) ⟨i,hi⟩).symm
    · have e : i = m := by unfold i at *; omega
      rw [ite_eq_right hi,e,value,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ((digits m).symm x).isLt]
      rfl

lemma truncate_iff (T : ℕ) (hm : 0 < m) (x : Input m) :
    x ∈ (P.truncate T hm).accepted T ↔ P.AcceptedBy T (value x) := by
  rw [BP.mem_accepted,P.truncate_run,P.deadline_iff]; simp [truncate]

lemma reduce {T : ℕ} {y : Bool} (hm : 0 < m) (hs : P.Separates T y) : (P.truncate T hm).Separates T y := by
  have hx (x : Input m) : InRange m (value x) := by
    have := ((digits m).symm x).isLt
    unfold InRange value; rw [pow_succ]; omega
  exact ⟨fun x h => (P.truncate_iff T hm x).mpr ((hs _ (hx x)).1 h),
    fun x h ha => (hs _ (hx x)).2 h ((P.truncate_iff T hm x).mp ha)⟩

/-- Theorem 1 in the integer model. For `y=false` accept the balanced products;
for `y=true` accept all primes. All lengths and deadlines are nonuniform. -/
theorem tradeoff : ∀ᶠ m : ℕ in atTop, ∀ {W T : ℕ} (P : Machine m W) (y : Bool),
    P.Separates T y → let k := budget m T
    1 ≤ space W ∧ (m:ℝ)*(q k)^(4*k^2)/(2^32*(k:ℝ)^2) ≤ space W ∧
    (m:ℝ)*(2:ℝ)^(-(512*(k:ℝ)^2*lg k)) ≤ space W ∧
    (2^20 ≤ load m W → (1/64:ℝ)*timeScale m (load m W) ≤ T) := by
  filter_upwards [deadline_space,deadline_time,eventually_ge_atTop 1] with m sp tm hm W T P y hs
  obtain ⟨a,b,c⟩ := sp _ _ (P.reduce hm hs)
  refine ⟨a,b,c,fun h => ?_⟩
  linarith only [tm _ _ (P.reduce hm hs) _ h le_rfl]

theorem sublinear_time (W T : ℕ → ℕ) (P : ∀ m, Machine m (W m)) (y : Bool)
    (hs : ∀ᶠ m in atTop, (P m).Separates (T m) y)
    (ho : Tendsto (fun m => space (W m) / m) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, (1/64:ℝ)*timeScale m (load m (W m)) ≤ T m := by
  apply sublinear_space W T y _ ho
  filter_upwards [hs,eventually_ge_atTop 1] with m h hm
  exact ⟨_,(P m).reduce hm h⟩

theorem exponential_size (c : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {W T : ℕ} (P : Machine m W) (y : Bool), P.Separates T y → (T:ℝ) ≤ c*(m+1) →
      (2:ℝ)^(d*(m+1)) ≤ W := by
  obtain ⟨d,hd,ev⟩ := linear_size c
  refine ⟨d,hd,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with m h hm W T P y sep
  exact h _ _ (P.reduce hm sep)

theorem polynomial_size (d : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ {W T : ℕ} (P : Machine m W) (y : Bool),
    P.Separates T y → W ≤ (m+1)^d → timeScale (m+1) (lg (m+1)) ≤ 256*T := by
  filter_upwards [polynomial_time d,eventually_ge_atTop 1] with m h hm W T P y sep
  exact h _ _ (P.reduce hm sep)

/-- Count reads only along the actual accepting computation of the given
integer. Inconsistent branches and runs on gap inputs are unrestricted. -/
def Reads (c N : ℕ) := ∃ t, P.halt t (P.run N t) = some true ∧
  ∀ j, ((range t).filter fun s => P.query s (P.run N s) = j).card ≤ c

lemma reads_deadline {c N : ℕ} (h : P.Reads c N) : P.AcceptedBy (c*(m+1)) N := by
  obtain ⟨t,ha,hc⟩ := h
  refine ⟨t,?_,ha⟩
  have e := card_eq_sum_card_fiberwise (s:=range t) (t:=univ) (f:=fun s => P.query s (P.run N s))
    (fun _ _ => mem_univ _)
  simpa [mul_comm] using e.le.trans (sum_le_sum (fun j _ => hc j))

theorem semantic_size (c : ℕ) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {W : ℕ} (G : Graph m W) (y : Bool),
      (∀ N, InRange m N → Required m y N → G.unroll.Reads c N) →
      (∀ N, InRange m N → forbidden m N → ¬G.unroll.AcceptedBy (c*(m+1)) N) →
      (2:ℝ)^(d*(m+1)) ≤ W := by
  obtain ⟨d,hd,ev⟩ := exponential_size c
  refine ⟨d,hd,?_⟩
  filter_upwards [ev] with m h W G y pos neg
  exact h (T:=c*(m+1)) G.unroll y (fun N hn =>
    ⟨fun hp => G.unroll.reads_deadline (pos N hn hp),neg N hn⟩) (by push_cast; exact le_rfl)

#print axioms tradeoff
#print axioms sublinear_time
#print axioms exponential_size
#print axioms polynomial_size
#print axioms semantic_size
end Machine
end AdaptiveDivisorBounds
