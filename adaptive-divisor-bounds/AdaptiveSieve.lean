module
public import AdaptiveExtraction
public import AdaptivePrimes
public import LiftedMoment

@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset GrowingBudget Real Filter
open scoped Classical
variable {m k : ℕ}

def order (k : ℕ) := ⌈1024*(1 + penalty k)⌉₊
lemma penalty_nonneg (hk : 8 ≤ k) : 0 ≤ penalty k :=
  mul_nonneg (by positivity) (neg_nonneg.mpr (log_nonpos (q_pos hk).le (q_le hk)))

lemma order_pos (hk : 8 ≤ k) : 0 < order k := by
  have := penalty_nonneg hk
  unfold order; positivity

lemma order_upper (hk : 8 ≤ k) : (order k:ℝ) ≤ 2^16*(k:ℝ)^3 := by
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 1024*(1 + penalty k) by linarith [penalty_nonneg hk])
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (1:ℝ) ≤ (k:ℝ)^3 := one_le_pow₀ (by linarith)
  have he : penalty k ≤ 44*(k:ℝ)^3 := by
    unfold penalty; linarith only [mul_le_mul_of_nonneg_left (log_q hk) (sq_nonneg (k:ℝ))]
  unfold order; linarith

lemma lower_s0 (hk : 8 ≤ k) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) :
    4 * exp (log m / 2) ≤ s0 m k := by
  have mp := m_pos hk hm
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hu := rate_pos hk
  have he : exp (log m / 2)^2 = m := by
    rw [← exp_nat_mul,show (2:ℕ)*(log m/2) = log m by push_cast; ring,exp_log (by positivity)]
  rw [rate_sq] at hm
  unfold s0
  have sq : (4*exp (log m / 2))^2 ≤ ((m:ℝ)*unitRate k/2)^2 := by
    rw [mul_pow,he]
    linarith only [mul_le_mul_of_nonneg_left (show (64:ℝ) ≤ m*unitRate k^2 by nlinarith) (Nat.cast_nonneg (α:=ℝ) m)]
  exact le_of_sq_le_sq sq (by positivity)

structure Feet (k : ℕ) (A B : Finset (Fin m)) : Prop where
  disj : Disjoint A B
  lower : s0 m k ≤ (A.card:ℝ)
  le : A.card ≤ B.card
  ratio : B.card ≤ 4*A.card
  upper : (B.card:ℝ) ≤ 2*m*(q k)^2

lemma bin_fit (hk : 8 ≤ k) {A B : Finset (Fin m)} (hf : Feet k A B) :
    2*order k*B.card ≤ binExp m 4 (order k) := by
  have ho := order_pos hk
  have qh := q_pos hk
  have hu : 256*(order k:ℝ)^2*(q k)^2 ≤ 1 := by
    calc
      _ ≤ 256*(2^16*(k:ℝ)^3)^2*(q k)^2 := by gcongr; exact order_upper hk
      _ = 2^40 * ((k:ℝ)^3*q k)^2 := by ring
      _ ≤ 2^40 * (1/2^50:ℝ)^2 := by
        have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hh : (k:ℝ)^3*q k ≤ 1/2^50 := by
          rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk' (show 3 ≤ 4 by decide)) qh.le).trans_eq (q_small hk)
        gcongr
      _ ≤ _ := by norm_num
  unfold binExp; rw [Nat.le_div_iff_mul_le (by positivity)]
  exact_mod_cast (show 2*(order k:ℝ)*B.card*(16*4*(order k:ℝ)) ≤ m by
    linarith only [mul_le_mul_of_nonneg_right hf.upper (sq_nonneg (order k:ℝ)),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) m)])

/-- A product of this size at a fixed spine contains no forbidden input. -/
def safe (A B : Finset (Fin m)) (z : Input m) :=
  ∃ (U : Finset (Bits A)) (V : Finset (Bits B)), side A.card ≤ U.card ∧ side B.card ≤ V.card ∧
    ∀ u ∈ U, ∀ v ∈ V, ¬ forbidden m (value (box A B z u v))

def bad (A B : Finset (Fin m)) := univ.filter (safe A B)

lemma safe_trace {A B : Finset (Fin m)} {z : Input m} (hz : safe A B z)
    {d : ℕ} (hd : 21 ≤ d) (fit : d = binExp m 4 (order k)) (hk : 8 ≤ k) :
    exp (2*(255/256)*(4*(A.card:ℝ)+B.card)*order k*log 2) ≤ (trace4 (lifted A B z (bin d) 4))^(order k) := by
  obtain ⟨U,V,hu,hv,free⟩ := hz
  have qgood := (bin_properties (t:=4) (h:=order k) (m:=m) (by decide) (order_pos hk) (fit ▸ hd)).2
  let rows := Fintype.piFinset (fun _ : Fin 4 => U)
  have low : ((rows.card:ℝ) * V.card)^2 ≤ trace4 (lifted A B z (bin d) 4) := by
    apply trace4_rectangle
    intro u hu v hv
    apply prod_eq_one
    intro i _
    have f := free (u i) (Fintype.mem_piFinset.mp hu i) v hv
    have h (q : ℕ) (hq : q ∈ bin d) : ¬ q ∣ value (box A B z (u i) v) := by
      rw [fit] at hq
      exact fun he => f ⟨q,(qgood q hq).1.two_le,(qgood q hq).2,he⟩
    unfold centered
    rw [sum_eq_zero (fun q hq => ite_eq_right (h q hq)),zero_div,sub_zero]
  have hr : (rows.card:ℝ) = (U.card:ℝ)^4 := by simp [rows]
  rw [hr] at low
  have hu0 : 0 ≤ side A.card := (exp_pos _).le
  have hv0 : 0 ≤ side B.card := (exp_pos _).le
  have hlow : (side A.card^4 * side B.card)^2 ≤ trace4 (lifted A B z (bin d) 4) := by
    apply le_trans _ low; gcongr
  apply le_trans _ (pow_le_pow_left₀ (sq_nonneg _) hlow (order k))
  unfold side; rw [← exp_nat_mul,← exp_add,← exp_nat_mul,← exp_nat_mul]
  exact le_of_eq (by congr 1; push_cast; ring)

set_option maxHeartbeats 700000 in
lemma fixed_feet (hk : 8 ≤ k) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) (hl : 10^14 ≤ log m)
    {A B : Finset (Fin m)} (hf : Feet k A B) :
    ((bad A B).card:ℝ) ≤ (2:ℝ)^m * exp (-(B.card * (order k:ℝ) * log 2 / 32)) := by
  let h := order k
  let d := binExp m 4 h
  have hh : 1 ≤ h := order_pos hk
  have hhr : (1:ℝ) ≤ h := by exact_mod_cast hh
  have ab : (A.card:ℝ) ≤ B.card := by exact_mod_cast hf.le
  have hb : exp (log m/2) ≤ (B.card:ℝ) := by linarith [hf.lower,lower_s0 hk hm,exp_pos (log m/2)]
  have fit : 2*h*B.card ≤ d := bin_fit hk hf
  have big : 21 ≤ B.card := by exact_mod_cast (show (21:ℝ) ≤ B.card by linarith [add_one_le_exp (log m/2)])
  have hd : 21 ≤ d := by nlinarith
  have hover := absorb_overhead (C:=24) (t:=4) (by norm_num) (by linarith) hb (by linarith) hhr
  have moment := lifted_moment A B hf.disj hf.le hf.ratio (by decide : 0 < 4) hh hd le_rfl
  let M := fun z => trace4 (lifted A B z (bin d) 4)
  let L := 2*(255/256)*(4*(A.card:ℝ)+B.card)*h*log 2
  have lower : ((bad A B).card:ℝ)*exp L ≤ ∑ z, (M z)^h := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (bad A B)) (fun _ _ _ => pow_nonneg (trace4_nonneg _) h))
    exact sum_le_sum (fun z hz => safe_trace (mem_filter.mp hz).2 hd rfl hk)
  have top : (∑ z, (M z)^h) ≤ (2:ℝ)^m * exp ((2*(4*(A.card:ℝ)+B.card)-B.card/12)*h*log 2) := by
    apply moment.trans
    push_cast
    rw [mul_assoc ((2:ℝ)^m),mul_assoc ((2:ℝ)^m)]
    exact mul_le_mul_of_nonneg_left (combine_frequencies (by positivity) hhr (by exact_mod_cast fit) hover) (by positivity)
  apply le_of_mul_le_mul_right _ (exp_pos L)
  apply (lower.trans top).trans
  rw [mul_assoc ((2:ℝ)^m),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold L h at *
  have p : 0 ≤ (order k:ℝ)*log 2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right ab p, mul_nonneg (Nat.cast_nonneg (α:=ℝ) B.card) p]

def pairs (m k : ℕ) := univ.filter (fun p : Finset (Fin m) × Finset (Fin m) => Feet k p.1 p.2)
def exceptional (m k : ℕ) := (pairs m k).biUnion (fun p => bad p.1 p.2)

lemma exceptional_bound (hk : 8 ≤ k) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2)) (hl : 10^14 ≤ log m) :
    ((exceptional m k).card:ℝ) ≤ (2:ℝ)^m * exp (-(s0 m k / 2)) := by
  let u := exp (-penalty k)
  let C := (2:ℝ)^m * exp (-s0 m k)
  let weight := fun p : Finset (Fin m) × Finset (Fin m) => C * u^(p.1.card+p.2.card)
  have h₁ : ((exceptional m k).card:ℝ) ≤ ∑ p ∈ pairs m k, ((bad p.1 p.2).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=pairs m k) (t:=fun p => bad p.1 p.2))
  apply le_trans (b:=∑ p, weight p)
  · apply h₁.trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (pairs m k))
      (f:=weight) (fun _ _ _ => by unfold weight C u; positivity))
    apply sum_le_sum; intro p hp
    have hf := (mem_filter.mp hp).2
    apply (fixed_feet hk hm hl hf).trans
    unfold weight C u
    rw [← exp_nat_mul,mul_assoc ((2:ℝ)^m),← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    push_cast
    have hn := penalty_nonneg hk
    have ha : (p.1.card:ℝ) ≤ p.2.card := by exact_mod_cast hf.le
    have he : 1024*(1+penalty k) ≤ (order k:ℝ) := Nat.le_ceil _
    have h₃ := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (order k))
    have h₄ : 512*(1+penalty k) ≤ order k*log 2 := by linarith
    linarith only [hf.lower,ha,mul_le_mul_of_nonneg_right ha hn,
      mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) p.2.card),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) p.2.card) hn,Nat.cast_nonneg (α:=ℝ) p.2.card]
  unfold weight
  rw [← mul_sum,Scale.powerset_weight]
  have cp : 0 ≤ C := by unfold C; positivity
  have up : 0 ≤ u := (exp_pos _).le
  apply le_trans (b:=C*((exp u)^m)^2)
  · have he : 1+u ≤ exp u := by linarith [add_one_le_exp u]
    gcongr
  unfold C
  rw [← exp_nat_mul,← exp_nat_mul,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold s0 u
  rw [penalty_exp hk]; push_cast
  have hu := (rate_le hk).trans (q_tiny hk)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (rate_pos hk).le
  linarith only [mul_le_mul_of_nonneg_left hu hn,hn]

lemma bad_of_rectangle {Q : Finset (Input m)} (hr : Rectangle k Q)
    (hs : ∀ x ∈ Q, ¬forbidden m (value x)) : Q ⊆ exceptional m k := by
  obtain ⟨A,B,z,U,V,hd,ha,hab,hba,hb,hu,hv,rfl⟩ := hr
  intro x hx
  obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hx
  refine mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,⟨hd,ha,hab,hba,hb⟩⟩,mem_filter.mpr
    ⟨mem_univ _,U,V,hu,hv,?_⟩⟩
  intro a ha b hb
  have eq : box A B (box A B z u v) a b = box A B z a b := by
    funext i; simp only [box]; split_ifs <;> rfl
  rw [eq]
  exact hs _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
#print axioms exceptional_bound
end AdaptiveDivisorBounds
