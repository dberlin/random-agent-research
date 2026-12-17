module
public import AdaptiveModel
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open AdaptiveDivisorBounds GrowingBudget Finset Real
open scoped Classical

/-- A finite law on layered programs. The seed need not be uniform. -/
structure RandomBP (m W : ℕ) (C : Type) [Fintype C] where
  law : C → ℝ
  nonneg : ∀ c, 0 ≤ law c
  total : ∑ c, law c = 1
  code : C → BP m W

variable {m W T V n : ℕ} {C : Type} [Fintype C]

def flag (b : Bool) : ℝ := if b then 1 else 0

def answer (P : BP m W) (T : ℕ) (x : Input m) := P.output (P.run x T)

namespace RandomBP
variable (P : RandomBP m W C)

def prob (T : ℕ) (x : Input m) := ∑ c, P.law c * flag (answer (P.code c) T x)

def Separates (T : ℕ) (Y D : Finset (Input m)) (ε : ℝ) : Prop :=
  (∀ x ∈ Y, 1-ε ≤ P.prob T x) ∧ (∀ x ∈ D, P.prob T x ≤ ε)

def flip : RandomBP m W C := { P with code := fun c =>
  { P.code c with output := fun i => !(P.code c).output i } }

theorem flip_prob (T : ℕ) (x : Input m) : P.flip.prob T x = 1 - P.prob T x := by
  have e (c : C) (t : ℕ) : (P.flip.code c).run x t = (P.code c).run x t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [BP.run, BP.run, ih]; rfl
  unfold prob answer
  simp_rw [e]
  rw [← P.total, ← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  change P.law c * flag (!(P.code c).output _) = _
  cases (P.code c).output ((P.code c).run x T) <;> simp [flag]

/-- Serial composition. A dummy layer transfers the output to the branch
register. The earlier time block uses a subset of the same state space. -/
theorem branch (A : BP m W) (B : Bool → BP m V) (h : W ≤ V) (t u : ℕ) :
    ∃ Q : BP m (2*V), ∀ x, answer Q (t+1+u) x = answer (B (answer A t x)) u x := by
  let e : (Bool × Fin V) ≃ Fin (2*V) := Fintype.equivFinOfCardEq (by simp)
  let a : Fin W → Fin (2*V) := fun i => e (false, Fin.castLE h i)
  let d : Fin (2*V) → Fin W := fun i => if ht : (e.symm i).2.val < W then
    ⟨_,ht⟩ else A.start
  have da (i : Fin W) : d (a i) = i := by simp [d,a,Fin.castLE]
  let Q : BP m (2*V) := {
    start := a A.start
    query := fun j i => if j ≤ t then A.query j (d i)
      else (B (e.symm i).1).query (j-(t+1)) (e.symm i).2
    next := fun j i b => if j < t then a (A.next j (d i) b) else
      if j = t then e (A.output (d i), (B (A.output (d i))).start) else
      e ((e.symm i).1, (B (e.symm i).1).next (j-(t+1)) (e.symm i).2 b)
    output := fun i => (B (e.symm i).1).output (e.symm i).2 }
  refine ⟨Q,fun x => ?_⟩
  have first (j : ℕ) (hj : j ≤ t) : Q.run x j = a (A.run x j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [BP.run, ih (by omega), BP.run]
      simp only [Q,da,ite_eq_left (show j < t by omega),ite_eq_left (show j ≤ t by omega)]
  let b := answer A t x
  have last (j : ℕ) : Q.run x (t+1+j) = e (b,(B b).run x j) := by
    induction j with
    | zero =>
      rw [add_zero,BP.run,BP.run,first t le_rfl]
      simp [Q,da,b,answer]
    | succ j ih =>
      rw [← Nat.add_assoc, BP.run, ih, BP.run]
      simp [Q,show ¬t+1+j<t by omega,show t+1+j≠t by omega,show ¬t+1+j≤t by omega]
  unfold answer
  rw [last]
  simp [Q,b,answer]

/-- Sequential simulation of any Boolean postprocessing of `n` outputs.
Keeping all `n` output bits is enough for the asymptotic width bound. -/
theorem sequential (A : Fin n → BP m W) (T : ℕ) (f : (Fin n → Bool) → Bool)
    (hw : 0 < W) (hm : 0 < m) :
    ∃ Q : BP m (2^n*W), ∀ x,
      answer Q (n*(T+1)) x = f (fun i => answer (A i) T x) := by
  induction n with
  | zero =>
    refine ⟨⟨⟨0,by simpa⟩,fun _ _ => ⟨0,hm⟩,fun _ i _ => i,fun _ => f (fun _ => false)⟩,
      fun x => congrArg f (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    choose B hB using fun b : Bool => ih (fun i => A i.succ) (fun u => f (Fin.cons b u))
    have h : W ≤ 2^n*W := Nat.le_mul_of_pos_left W (by positivity)
    rw [pow_succ',mul_assoc, Nat.succ_mul n (T+1),add_comm (n*(T+1))]
    obtain ⟨Q,hQ⟩ := branch (A 0) B h T (n*(T+1))
    refine ⟨Q,fun x => ?_⟩
    rw [hQ,hB]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

def majority (u : Fin n → Bool) : Bool :=
  decide ((∏ i, if u i then (1:ℝ) else 2) ≤ ∏ i, if u i then (2:ℝ) else 1)

def penalty (b a : Bool) : ℝ := if a = b then 1 else 2

theorem majority_wrong (r : ℕ) (b : Bool) (u : Fin (2*r) → Bool) :
    (if majority u = b then (0:ℝ) else 1) * 2^r ≤ ∏ i, penalty b (u i) := by
  have nn (i) : 0 ≤ penalty b (u i) := by unfold penalty; split <;> norm_num
  split
  · rw [zero_mul]; exact prod_nonneg fun i _ => nn i
  next he =>
    rw [one_mul]
    have h : (∏ i, penalty (!b) (u i)) ≤ ∏ i, penalty b (u i) := by
      have swap (i) : (if u i = false then (1:ℝ) else 2) = if u i then 2 else 1 := by
        cases u i <;> simp
      cases b <;> simp [majority,penalty,swap] at he ⊢
      · exact he
      · exact he.le
    have e : (∏ i, penalty (!b) (u i)) * (∏ i, penalty b (u i)) = ((2:ℝ)^r)^2 := by
      rw [← prod_mul_distrib]
      have c (i) : penalty (!b) (u i) * penalty b (u i) = 2 := by
        cases b <;> cases u i <;> norm_num [penalty]
      simp [c,pow_mul,mul_comm 2 r]
    apply le_of_sq_le_sq _ (prod_nonneg fun i _ => nn i)
    rw [← e,sq]
    exact mul_le_mul_of_nonneg_right h (prod_nonneg fun i _ => nn i)

/-- Product law and Chernoff bound implemented on real deterministic programs. -/
theorem amplify {Y D : Finset (Input m)} (hm : 0 < m) (hw : 0 < W)
    (h : P.Separates T Y D (1/3)) (r : ℕ) :
    ∃ Q : RandomBP m (2^(2*r)*W) (Fin (2*r) → C),
      Q.Separates (2*r*(T+1)) Y D ((8/9)^r) := by
  choose code run using fun c : Fin (2*r) → C => sequential (fun i => P.code (c i)) T majority hw hm
  let Q : RandomBP m (2^(2*r)*W) (Fin (2*r) → C) := {
    law := fun c => ∏ i, P.law (c i)
    nonneg := fun c => prod_nonneg fun i _ => P.nonneg _
    total := by rw [← Fintype.prod_sum (fun _ : Fin (2*r) => P.law)]; simp [P.total]
    code := code }
  have bound (x : Input m) (b : Bool) (hx : if b then x ∈ Y else x ∈ D) :
      (if b then 1-Q.prob (2*r*(T+1)) x else Q.prob (2*r*(T+1)) x) ≤ (8/9:ℝ)^r := by
    let a := fun c => answer (P.code c) T x
    let err := fun c => if answer (Q.code c) (2*r*(T+1)) x = b then (0:ℝ) else 1
    have base : (∑ c, P.law c * penalty b (a c)) ≤ 4/3 := by
      have e (c) : P.law c * penalty b (a c) = if b then
          2*P.law c - P.law c * flag (a c) else P.law c + P.law c * flag (a c) := by
        cases b <;> cases a c <;> simp [flag,penalty] <;> ring
      simp_rw [e]
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,sum_add_distrib,
        sum_sub_distrib,← mul_sum,P.total] at hx ⊢
      · have h' := h.2 x hx; unfold prob at h'; unfold a; linarith
      · have h' := h.1 x hx; unfold prob at h'; unfold a; linarith
    have wrong : (if b then 1-Q.prob (2*r*(T+1)) x else Q.prob (2*r*(T+1)) x) =
        ∑ c, Q.law c * err c := by
      unfold prob
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      · apply sum_congr rfl; intro c _; unfold err; cases answer (Q.code c) (2*r*(T+1)) x <;> simp [flag]
      · rw [← Q.total,← sum_sub_distrib]
        apply sum_congr rfl; intro c _; unfold err; cases answer (Q.code c) (2*r*(T+1)) x <;> simp [flag]
    rw [wrong]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^r)
    rw [sum_mul]
    calc
      _ ≤ ∑ c : Fin (2*r) → C, ∏ i, P.law (c i) * penalty b (a (c i)) := by
        apply sum_le_sum
        intro c _
        rw [mul_assoc,prod_mul_distrib]
        apply mul_le_mul_of_nonneg_left _ (Q.nonneg c)
        unfold err
        change (if answer (code c) _ _ = _ then _ else _) * _ ≤ _
        rw [run]
        exact majority_wrong r b _
      _ = (∑ c, P.law c * penalty b (a c))^(2*r) := by
        rw [← Fintype.prod_sum (fun _ : Fin (2*r) => fun c => P.law c * penalty b (a c))]; simp
      _ ≤ (4/3:ℝ)^(2*r) := pow_le_pow_left₀ (sum_nonneg fun c _ => mul_nonneg (P.nonneg c)
        (by unfold penalty; split <;> norm_num)) base _
      _ = _ := by rw [pow_mul,← mul_pow]; norm_num
  exact ⟨Q,fun x hx => by linarith [show 1-Q.prob (2*r*(T+1)) x ≤ (8/9:ℝ)^r from bound x true hx],
    fun x hx => bound x false hx⟩

#print axioms branch
#print axioms amplify
end RandomBP
end RandomizedDivisorBounds
