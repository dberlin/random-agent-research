module
public import PrimeEnvelope

/-! The period of the whole sieve may exceed the interval length. The
error is instead charged term by term, before multiplying the expansions. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Finset

variable {M P R X : ℕ} {f g : ℕ → ℝ} {A B : ℝ}

def Estimate (M X : ℕ) (A : ℝ) (f : ℕ → ℝ) := ∀ P : ℕ, 0 < P → P ∣ M →
  ∀ (g : ℕ → ℝ) (B : ℝ), Period P g → 0 ≤ B → (∀ n, |g n| ≤ B) →
  |(∑ n ∈ range X, f n * g n) - X * avg M (fun n => f n * g n)| ≤ 2*P*B*A

def Short (M : ℕ) (A : ℝ) (f : ℕ → ℝ) :=
  ∀ X (g : ℕ → ℝ) B, 0 ≤ B → Estimate M X B g → Estimate M X (A*B) (fun x => f x * g x)

theorem Short.atom (hp : 0 < P) (hd : P ∣ M) (hf : Period P f) (ha : 0 ≤ A)
    (hh : ∀ n, |f n| ≤ A) : Short M (P*A) f := by
  intro X g B hb h Q hq hdq k C hk hc hk'
  have per : Period (P.lcm Q) (fun x => f x * k x) := fun _ _ e =>
    congrArg₂ (· * ·) (hf.mono (Nat.dvd_lcm_left ..) e) (hk.mono (Nat.dvd_lcm_right ..) e)
  have eq (x) : f x * g x * k x = g x * (f x * k x) := by ring
  simp_rw [eq]
  apply (h _ (Nat.lcm_pos hp hq) (Nat.lcm_dvd hd hdq) _ _ per (mul_nonneg ha hc)
    (fun x => by rw [abs_mul];exact mul_le_mul (hh x) (hk' x) (abs_nonneg _) ha)).trans
  calc
    _ ≤ 2*((P:ℝ)*Q)*(A*C)*B := by
      have hl : (P.lcm Q:ℝ) ≤ P*(Q:ℝ) := by exact_mod_cast Nat.lcm_le_mul hp hq
      gcongr
    _ = _ := by ring

theorem Short.mono (hf : Short M A f) (h : A ≤ B) : Short M B f := by
  intro X g D hD hg P hp hd k C hk hc hh
  refine (hf X g D hD hg P hp hd k C hk hc hh).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hD) (by positivity)

theorem Short.mul (hf : Short M A f) (hg : Short M B g) (hb : 0 ≤ B) :
    Short M (A*B) (fun x => f x * g x) := by
  intro X k D hD hk
  simp only [mul_assoc]
  exact hf X _ _ (mul_nonneg hb hD) (hg X k D hD hk)

theorem Short.sum {ι : Type} (I : Finset ι) (F : ι → ℕ → ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ I, Short M (a i) (F i)) :
    Short M (∑ i ∈ I, a i) (fun x => ∑ i ∈ I, F i x) := by
  intro X g B hb h Q hq hd k C hk hc hh
  simp only [sum_mul]
  rw [sum_comm, avg_sum M I (fun i n => F i n*g n*k n), mul_sum, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ha i hi X g B hb h Q hq hd k C hk hc hh)

theorem Short.prod {ι : Type} (I : Finset ι) (F : ι → ℕ → ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ I, Short M (a i) (F i)) (hn : ∀ i ∈ I, 0 ≤ a i) :
    Short M (∏ i ∈ I, a i) (fun x => ∏ i ∈ I, F i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Short]
  | @insert i I hi ih =>
    simp only [prod_insert hi]
    have hn' := fun j (h : j ∈ I) => hn j (mem_insert_of_mem h)
    exact (ha i (mem_insert_self _ _)).mul (ih (fun j h => ha j (mem_insert_of_mem h)) hn') (prod_nonneg hn')

theorem Short.transfer (hf : Short M A f) (hm : 0 < M) (X : ℕ) :
    |(∑ n ∈ range X, f n) - X * avg M f| ≤ 2*A := by
  have h : Estimate M X 1 (fun _ => 1) := by
    intro P hp hd g B hg _ hb
    simpa using interval_error hp hm hd hg hb X
  simpa using hf X (fun _ => 1) 1 zero_le_one h 1 Nat.one_pos (one_dvd _)
    (fun _ => 1) 1 (fun _ _ _ => rfl) zero_le_one (by simp)

variable {Q U : Finset ℕ} {L : Finset (Finset ℕ)} {b : Finset ℕ → ℝ} {c : ℕ → ℝ} {C : ℝ}

theorem short_weight (hu : ∀ p ∈ U, Nat.Prime p)
    (hl : ∀ a ∈ L, a ⊆ U ∧ periodOf a ≤ R) (nl : L.card ≤ R)
    (hb : ∀ a ∈ L, |b a| ≤ 1) (hd : periodOf U ∣ M) (s : ℕ) :
    Short M (((R:ℝ)^2)^2) (fun x => weight L b (x+s)) := by
  let F (a : Finset ℕ) (x : ℕ) := b a * ∏ p ∈ a, basis p (x+s)
  have h : Short M ((R:ℝ)^2) (fun x => ∑ a ∈ L, F a x) := by
    refine (Short.sum L F (fun _ => R) ?_).mono ?_
    · intro a ha
      have hpa (p) (hp : p ∈ a) := hu p ((hl a ha).1 hp)
      have hd' : periodOf a ∣ M := (prod_dvd_prod_of_subset _ _ _ (hl a ha).1).trans hd
      apply Short.mono (A := periodOf a * (1:ℝ))
      · refine Short.atom (period_pos hpa) hd' ?_ zero_le_one ?_
        · intro x y e
          exact congrArg (b a * ·) (prod_congr rfl fun p hp =>
            ((period_basis p).shift s).mono (dvd_prod_of_mem _ hp) e)
        · intro n
          unfold F
          rw [abs_mul,abs_prod]
          apply (mul_le_of_le_one_left (by positivity) (hb a ha)).trans
          simpa using prod_le_prod₀ (s := a) (f := fun p => |basis p (n+s)|)
            (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) (fun p hp => basis_bound (hpa p hp) _)
      · rw [mul_one]; exact_mod_cast (hl a ha).2
    · rw [sum_const,nsmul_eq_mul,sq]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nl) (by positivity)
  simp only [weight, sq]
  rw [← sq (R:ℝ)]
  exact h.mul h (by positivity)

theorem short_test (pq : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P)
    (hc : 0 ≤ C) (hcq : ∀ q ∈ Q, |c q| ≤ C) (hd : periodOf Q ∣ M) (s : ℕ) :
    Short M (C*(P:ℝ)^2) (fun x => test Q c (x+s)) := by
  unfold test
  refine (Short.sum Q (fun q x => c q * (1 / (q:ℝ) - hit q (x+s))) (fun _ => P*C) ?_).mono ?_
  · intro q hq
    have hq' := (pq q hq).1.pos
    apply Short.mono (A := (q:ℝ)*C)
    · refine Short.atom hq' ((dvd_prod_of_mem id hq).trans hd) ?_ hc ?_
      · intro x y e; simp only [(period_hit q) (e.add_right s)]
      · intro n
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hcq q hq)
        have h1 : (1:ℝ)/q ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
          (by exact_mod_cast hq') |>.trans (by norm_num)
        rw [abs_le]; obtain ⟨hp,hh⟩ := hit_bounds q (n+s)
        constructor <;> linarith [show (0:ℝ) ≤ 1/q by positivity]
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pq q hq).2) hc
  · have hs : Q ⊆ Icc 1 P := fun q hq => mem_Icc.mpr ⟨(pq q hq).1.pos,(pq q hq).2⟩
    have hn : Q.card ≤ P := by simpa using card_le_card hs
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity : 0 ≤ (P:ℝ)*C)).trans_eq (by ring)

#print axioms Short.transfer
#print axioms short_weight
end LeastPrimeBitBounds
