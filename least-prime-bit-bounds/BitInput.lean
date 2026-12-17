module
public import BitTime

/-! Full-length input words. Queries to the three fixed positions can be
answered without any additional state or time. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Real Finset Filter GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Topology
variable {n m w T : ℕ} {a : Bool}

def word (n N : ℕ) : Input n := fun i => N.testBit i.val

def Promise (n N : ℕ) := 2^(n-1) ≤ N ∧ N < 2^n ∧ N%4 = 1 ∧ Squarefree N

def FullBy (P : BP n w) (T : ℕ) (a : Bool) :=
  ∀ N, Promise n N → (By P T (word n N) ↔ N.minFac.testBit 1 = a)

def locate (i : Fin (m+3)) : Fin m ⊕ Bool :=
  if h : 2 ≤ i.val ∧ i.val < m+2 then .inl ⟨i.val-2,by omega⟩
  else .inr (decide (i.val ≠ 1))

lemma fixed_word (x : Input m) (i : Fin (m+3)) :
    word (m+3) (number x) i = Sum.elim x id (locate i) := by
  have e : number x / 2^2 = value x := by unfold number;omega
  have eq (j : ℕ) : (number x).testBit (j+2) = (value x).testBit j := by
    rw [← Nat.testBit_div_two_pow,e]
  unfold word locate
  split
  next h =>
    let j : Fin m := ⟨i.val-2,by omega⟩
    change (number x).testBit i.val = x j
    rw [show i.val = j.val+2 by unfold j;simp;omega,eq,value,Nat.testBit_two_pow_add_gt j.isLt]
    exact congrFun ((digits m).apply_symm_apply x) j
  next h =>
    change (number x).testBit i.val = decide (i.val ≠ 1)
    rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = m+2 by omega with h0|h1|hm
    · rw [h0,Nat.testBit_eq_decide_div_mod_eq];simp [number];omega
    · rw [h1,Nat.testBit_eq_decide_div_mod_eq];simp [number];omega
    · rw [hm,eq,value,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow ((digits m).symm x).isLt]
      simp

def restrict (hm : 0 < m) (P : BP (m+3) w) : BP m w where
  start := P.start
  query t i := Sum.elim id (fun _ => ⟨0,hm⟩) (locate (P.query t i))
  next t i b := P.next t i (Sum.elim (fun _ => b) id (locate (P.query t i)))
  output := P.output

lemma restrict_run (hm : 0 < m) (P : BP (m+3) w) (x : Input m) (t : ℕ) :
    (restrict hm P).run x t = P.run (word (m+3) (number x)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [BP.run,ih,fixed_word]
    dsimp only [restrict]
    cases locate (P.query t (P.run (word (m+3) (number x)) t)) <;> rfl

lemma restrict_separates {P : BP (m+3) w} (hm : 0 < m) (hp : Absorbs P) (hs : FullBy P T a) :
    Absorbs (restrict hm P) ∧ SeparatesBy (restrict hm P) T a := by
  have eq (x : Input m) (hx : Squarefree (number x)) : By (restrict hm P) T x ↔ indicated x = a := by
    have he : Promise (m+3) (number x) := by
      refine ⟨?_,?_,?_,hx⟩
      · rw [show m+3-1=m+2 by omega,pow_add];unfold number value;omega
      · rw [pow_add,mul_comm];exact (number_range x).2
      · unfold number;omega
    have hf : (number x).minFac.testBit 1 = indicated x := by
      rw [Nat.testBit_eq_decide_div_mod_eq];rfl
    rw [← hf,← hs _ he]
    unfold By
    simp only [BP.mem_accepted,restrict_run]
    rfl
  exact ⟨fun t i _ h => hp t i _ h,fun x hx => (eq x hx).mpr,fun x hx => mt (eq x hx).mp⟩

theorem full_deadline_space : ∀ᶠ m : ℕ in atTop, ∀ {w T : ℕ} {S : ℝ} (P : BP (m+3) w) (a : Bool),
    Absorbs P → FullBy P T a → 1 ≤ S → (w:ℝ) ≤ 2^S →
    let k := max 8 (2+⌈(T:ℝ)/m⌉₊)
    (m:ℝ) * (2:ℝ)^(-(10^9*(k:ℝ)^2*logb 2 k)) ≤ S := by
  filter_upwards [LeastPrimeBitBounds.deadline_space,eventually_gt_atTop 0] with m h hm w T S P a hp hs
  obtain ⟨hp',hs'⟩ := restrict_separates hm hp hs
  exact h _ a hp' hs'

theorem squarefree_lower_bound (S : ℕ → ℝ) (hs : ∀ᶠ n : ℕ in atTop, 1 ≤ S n)
    (ho : Tendsto (fun n : ℕ => S n / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ {w T : ℕ} (P : BP n w) (a : Bool),
    Absorbs P → FullBy P T a → (w:ℝ) ≤ 2^(S n) →
    let L := logb 2 (n/S n)
    (n:ℝ) * √(L / logb 2 L) / 400000 ≤ T := by
  filter_upwards [deterministic_lower_bound S hs ho,eventually_gt_atTop 3] with n h hn w T P a hp hsep hw
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  obtain ⟨hp',hs'⟩ := restrict_separates (show 0<m by omega) hp hsep
  exact h _ _ hp' hs' hw

/-- Only the executions required to accept have a read cap. -/
theorem bounded_reads_exponential_width (C : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ {w : ℕ} (P : BP n w) (a : Bool), Absorbs P →
    (∀ N, Promise n N → N.minFac.testBit 1 = a → ∃ t, word n N ∈ P.accepted t ∧
      ∀ i, ((range t).filter fun s => P.query s (P.run (word n N) s) = i).card ≤ C) →
    (∀ N, Promise n N → N.minFac.testBit 1 ≠ a → ¬ By P (C*n) (word n N)) →
    (2:ℝ)^(c*n) ≤ w := by
  obtain ⟨c,hc,h⟩ := linear_time_exponential_width C
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 3] with n hl hn w P a hp ha hr
  have hs : FullBy P (C*n) a := by
    intro N hN;constructor
    · intro h;exact Classical.byContradiction fun e => hr N hN e h
    intro e
    obtain ⟨t,ht,hc⟩ := ha N hN e
    refine ⟨t,?_,ht⟩
    have eq := card_eq_sum_card_fiberwise (s:=range t) (t:=univ)
      (f:=fun s => P.query s (P.run (word n N) s)) (fun _ _ => mem_univ _)
    rw [card_range] at eq
    rw [eq]
    apply (sum_le_sum (fun i _ => hc i)).trans
    simp [mul_comm]
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  obtain ⟨hp',hs'⟩ := restrict_separates (show 0<m by omega) hp hs
  exact hl _ _ hp' hs' le_rfl

#print axioms full_deadline_space
#print axioms squarefree_lower_bound
#print axioms bounded_reads_exponential_width
end LeastPrimeBitBounds
