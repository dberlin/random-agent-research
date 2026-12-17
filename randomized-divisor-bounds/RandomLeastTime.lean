module
public import RandomLeastTransfer
public import RandomAsymptotic

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Real Finset GrowingBudget Filter SieveModel
open RandomizedDivisorBounds (RandomBP answer timeBound)
open AdaptiveDivisorBounds (BP)
open scoped Classical Topology
variable {n m k w T : ℕ} {C : Type} [Fintype C] {S : ℝ}

/-- Pointwise correctness on full binary words. All other inputs are unrestricted. -/
def RandomFullAt (P : RandomBP n w C) (T : ℕ) (a : Bool) :=
  ∀ N, Promise n N →
    (N.minFac.testBit 1 = a → 2/3 ≤ P.prob T (word n N)) ∧
    (N.minFac.testBit 1 ≠ a → P.prob T (word n N) ≤ 1/3)

lemma restrict_coins (P : RandomBP (m+3) w C) (a : Bool) (hm : 0 < m) (hs : RandomFullAt P T a) :
    ∃ Q : RandomBP m w C, Q.Separates T (side m a) (side m (!a)) (1/3) := by
  let Q : RandomBP m w C := ⟨P.law,P.nonneg,P.total,fun c => restrict hm (P.code c)⟩
  have eq (x : Input m) (sf : Squarefree (number x)) :
      (indicated x = a → 2/3 ≤ Q.prob T x) ∧ (indicated x ≠ a → Q.prob T x ≤ 1/3) := by
    have he : Promise (m+3) (number x) := by
      refine ⟨?_,?_,?_,sf⟩
      · rw [show m+3-1=m+2 by omega,pow_add];unfold number value;omega
      · rw [pow_add,mul_comm];exact (number_range x).2
      · unfold number;omega
    have hf : (number x).minFac.testBit 1 = indicated x := by
      rw [Nat.testBit_eq_decide_div_mod_eq];rfl
    have e : Q.prob T x = P.prob T (word (m+3) (number x)) := by
      unfold RandomBP.prob answer
      apply sum_congr rfl;intro c _
      simp only [Q,restrict_run];rfl
    rw [e,← hf]; exact hs _ he
  refine ⟨Q,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨sf,h⟩ := (mem_filter.mp hx).2
    linarith [(eq x sf).1 h]
  · obtain ⟨sf,h⟩ := (mem_filter.mp hx).2
    exact (eq x sf).2 (by rw [h];cases a <;> decide)

lemma randomized_bit_deadline : ∀ᶠ m : ℕ in atTop, ∀ {w T k : ℕ} {S : ℝ} {C : Type} [Fintype C]
    (P : RandomBP (m+3) w C) (a : Bool), RandomFullAt P T a → 1 ≤ S → (w:ℝ) ≤ 2^S →
    16 ≤ k → 1000*(order k:ℝ) ≤ log ((m:ℝ)/S) → (m:ℝ)*k ≤ 1000 * log k * T := by
  filter_upwards [both_bands,eventually_gt_atTop 0] with m bands hm w T k S C _ P a hs hS hw hk hl
  have hp : 0 < w := by
    by_contra! hn
    have h : (∑ c, P.law c) = 0 := sum_eq_zero fun c _ => by have := (P.code c).start.isLt; omega
    linarith [P.total]
  have h8 : 8 ≤ k := by omega
  obtain ⟨v,hroom⟩ := RandomizedDivisorBounds.room h8 hS hm hl
  obtain ⟨h1,h2⟩ := RandomizedDivisorBounds.width_budget h8 hS hp hw hroom
  obtain ⟨Q,hQ⟩ := restrict_coins P a hm hs
  obtain ⟨R,hR⟩ := Q.amplify hm hp hQ (repetitions k)
  have ht : k*m < 2*repetitions k*(T+1)+2*m := by
    by_contra! ht
    have err := two_class_error R a (by positivity) hR (bands (valid_order h8 v.hlog)) ht h1 h2
    have he : (8/9:ℝ)^repetitions k * (k:ℝ)^8 ≤ 1 := RandomizedDivisorBounds.amplification_decay h8
    have big := pow_le_pow_left₀ (by norm_num) (show (16:ℝ) ≤ k by exact_mod_cast hk) 7
    linarith only [big,he,mul_le_mul_of_nonneg_right err (show 0 ≤ (k:ℝ)^7 by positivity)]
  have ht' : (k:ℝ)*m < 2*repetitions k*((T:ℝ)+1)+2*m := by exact_mod_cast ht
  have hr : (repetitions k:ℝ) ≤ order k := by exact_mod_cast (order_bounds h8).2.2.1
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast h8
  have hsmall : 1000*(order k:ℝ) ≤ m := v.hm_small.1
  linarith only [ht',mul_le_mul_of_nonneg_right (repetition_bounds h8).2.2 (Nat.cast_nonneg (α:=ℝ) T),
    mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) m),hr,hsmall,Nat.cast_nonneg (α:=ℝ) m]

/-- The full squarefree lower bound at the deadline layer. `n` includes the
three fixed bits, and `a` can be either acceptance convention. -/
theorem randomized_squarefree_lower_bound (S : ℕ → ℝ) (hs : ∀ᶠ n : ℕ in atTop, 1 ≤ S n)
    (ho : Tendsto (fun n : ℕ => S n / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ {w T : ℕ} {C : Type} [Fintype C] (P : RandomBP n w C) (a : Bool),
    RandomFullAt P T a → (w:ℝ) ≤ 2^(S n) → timeBound n (S n) / 10^10 ≤ T := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)/S n) atTop atTop := by
    apply tendsto_atTop.2; intro b
    let B := max b 1
    have hp : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hs,eventually_gt_atTop 0,ho.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/B by positivity))] with n hS hn hb
    change S n / (n:ℝ) < 1/B at hb
    apply (le_max_left b 1).trans
    rw [le_div_iff₀ (by linarith : 0 < S n)]
    rw [div_lt_div_iff₀ (by positivity) hp] at hb
    unfold B at *; linarith
  have he := (tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp hx
  obtain ⟨M,hM⟩ := eventually_atTop.1 randomized_bit_deadline
  filter_upwards [hs,eventually_ge_atTop (M+6),he.eventually (RandomizedDivisorBounds.choose_ratio
    (by norm_num : (0:ℝ)<1))] with n hS hn hL w T C _ P a hP hw
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  let n := m+3
  let L := logb 2 ((n:ℝ)/S n)
  obtain ⟨h4,ht,k,hk,low,horder,lg,hk'⟩ := hL
  change 4 ≤ L at h4
  change 1 ≤ logb 2 L at ht
  change log k ≤ logb 2 L at lg
  change √(L/logb 2 L) ≤ 2*10^6*k at hk'
  change 1 ≤ S n at hS
  have h16 : 16 ≤ k := by exact_mod_cast (show (16:ℝ) ≤ k by linarith)
  have hnm : (n:ℝ) ≤ 2*m := by exact_mod_cast (show n ≤ 2*m by unfold n;omega)
  have hm : 0 < m := by omega
  have hn0 : 0 < n := by unfold n;omega
  have hs0 : 0 < S n := by linarith
  have hlm : 1000*(order k:ℝ) ≤ log ((m:ℝ)/S n) := by
    have e : L*log 2 ≤ log 2 + log ((m:ℝ)/S n) := by
      rw [← log_mul (by norm_num) (by positivity)]
      unfold L logb
      rw [div_mul_cancel₀ _ (by positivity),← mul_div_assoc]
      exact log_le_log (by positivity) (div_le_div_of_nonneg_right hnm hs0.le)
    have h' : 1000*(order k:ℝ) ≤ L/4 := horder
    linarith only [e,h4,h',log_two_le,mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ L by linarith)]
  have t := hM m (by omega) P a hP hS hw h16 hlm
  have hz : 0 < logb 2 L := by linarith
  change n * √L / (logb 2 L * √(logb 2 L)) / 10^10 ≤ T
  have hsqrt : n * √L / (logb 2 L * √(logb 2 L)) = n * √(L/logb 2 L) / logb 2 L := by
    rw [Real.sqrt_div (by linarith)];field_simp
  rw [hsqrt,div_le_iff₀ (by norm_num),div_le_iff₀ hz]
  have hstep := mul_le_mul hnm hk' (sqrt_nonneg _) (by positivity)
  linarith only [hstep,t,mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg (α:=ℝ) T),
    mul_nonneg hz.le (Nat.cast_nonneg (α:=ℝ) T)]

/-- Stop a path when it first accepts. This does not cost a state. -/
def freeze (P : BP n w) : BP n w :=
  {P with next := fun t i b => if P.output i then i else P.next t i b}

lemma freeze_by (P : BP n w) (x : Input n) (t : ℕ) :
    answer (freeze P) t x = true ↔ By P t x := by
  have aux (s : ℕ) : (P.output ((freeze P).run x s) = true ↔ By P s x) ∧
      (¬ By P s x → (freeze P).run x s = P.run x s) := by
    induction s with
    | zero =>
      simp [By,BP.mem_accepted,BP.run,freeze]
    | succ s ih =>
      have e : By P (s+1) x ↔ By P s x ∨ P.output (P.run x (s+1)) = true := by
        constructor
        · rintro ⟨i,h,hx⟩
          by_cases h' : i ≤ s
          · exact Or.inl ⟨i,h',hx⟩
          have : i = s+1 := by omega
          subst i; exact Or.inr (by simpa only [BP.mem_accepted] using hx)
        · rintro (⟨i,hi,hx⟩|h)
          · exact ⟨i,by omega,hx⟩
          · exact ⟨s+1,le_rfl,by rw [BP.mem_accepted];exact h⟩
      by_cases b : By P s x
      · have eq : (freeze P).run x (s+1) = (freeze P).run x s := by
          rw [BP.run];simp only [freeze] at ih ⊢
          rw [ite_eq_left (ih.1.mpr b)]
        rw [eq,e];simp [b,ih.1.mpr b]
      · have eq : (freeze P).run x (s+1) = P.run x (s+1) := by
          have no := mt ih.1.mp b
          rw [BP.run,BP.run]
          simp only [freeze] at no ih ⊢
          rw [ite_eq_right no,ih.2 b]
        rw [eq,e];simp [b]
  exact (aux t).1

def probBy (P : RandomBP n w C) (T : ℕ) (x : Input n) :=
  ∑ c, if By (P.code c) T x then P.law c else 0

/-- Pointwise error by the deadline, even if output states are not absorbing. -/
theorem randomized_squarefree_by (S : ℕ → ℝ) (hs : ∀ᶠ n : ℕ in atTop, 1 ≤ S n)
    (ho : Tendsto (fun n : ℕ => S n / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ {w T : ℕ} {C : Type} [Fintype C] (P : RandomBP n w C) (a : Bool),
    (∀ N, Promise n N →
      (N.minFac.testBit 1 = a → 2/3 ≤ probBy P T (word n N)) ∧
      (N.minFac.testBit 1 ≠ a → probBy P T (word n N) ≤ 1/3)) →
    (w:ℝ) ≤ 2^(S n) → timeBound n (S n) / 10^10 ≤ T := by
  filter_upwards [randomized_squarefree_lower_bound S hs ho] with n h w T C _ P a hp hw
  let Q : RandomBP n w C := {P with code := fun c => freeze (P.code c)}
  have eq (x) : Q.prob T x = probBy P T x := by
    simp only [RandomBP.prob,probBy,Q,RandomizedDivisorBounds.flag,freeze_by,mul_ite,mul_one,mul_zero]
  apply h Q a _ hw
  intro N hn;rw [eq];exact hp N hn

#print axioms randomized_squarefree_by
#print axioms randomized_bit_deadline
#print axioms randomized_squarefree_lower_bound
end LeastPrimeBitBounds
