module
public import BitTaper
public import BitRectangles

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Real Finset GrowingBudget
open scoped Classical
variable {m r d : ℕ} {Q U : Finset ℕ}

def number (x : Input m) := 4*value x+1
def Rough (U : Finset ℕ) (n : ℕ) := ∀ p ∈ U, ¬ p ∣ n
def primes (d : ℕ) := (Nat.primesLE (2^d)).erase 2
def marks (m d : ℕ) := univ.filter fun x : Input m => Rough (primes d) (number x)

lemma number_range (x : Input m) : 1 < number x ∧ number x < 8*2^m := by
  have h := ((digits m).symm x).isLt
  unfold number value; omega

lemma number_inj : Function.Injective (number (m:=m)) := by
  intro x y h
  apply (digits m).symm.injective; apply Fin.ext
  unfold number value at h; omega

lemma prime_set (h : U ⊆ primes d) (p) (hp : p ∈ U) : Nat.Prime p ∧ p ≤ 2^d :=
  (Nat.mem_primesLE.mp (mem_erase.mp (h hp)).2).symm

lemma W_pos (U : Finset ℕ) (r n : ℕ) : 0 ≤ W U r n := sq_nonneg _
lemma light_pos (U : Finset ℕ) (n : ℕ) : 0 ≤ light U n := sum_nonneg fun _ _ => (hit_bounds ..).1
lemma light_one {n : ℕ} (h : ¬ Rough U n) : 1 ≤ light U n := by
  unfold Rough at h; push Not at h
  obtain ⟨p,hp,hd⟩ := h
  apply le_trans _ (single_le_sum (f:=fun p => hit p n) (fun _ _ => (hit_bounds ..).1) hp)
  simp [hit,hd]
lemma light_zero {n : ℕ} (h : Rough U n) : light U n = 0 :=
  sum_eq_zero fun p hp => ite_eq_right (h p hp)
lemma light_period (U : Finset ℕ) : Period (periodOf U) (light U) := by
  intro x y e
  exact sum_congr rfl fun p hp => period_hit p (e.of_dvd (dvd_prod_of_mem id hp))
lemma W_period (U : Finset ℕ) (r : ℕ) : Period (periodOf U) (W U r) :=
  period_weight U (fun a ha => (level_sub U r a ha).1) _
lemma light_avg (hp : ∀ p ∈ U, Nat.Prime p) : avg (periodOf U) (light U) = harmonic U := by
  unfold light
  rw [avg_sum _ _ hit]
  exact sum_congr rfl fun p h => (avg_extend (hp p h).pos (period_pos hp)
    (dvd_prod_of_mem id h) (period_hit p)).trans (avg_hit (hp p h).pos)

lemma light_short {M : ℕ} (hp : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^r) (hd : periodOf U ∣ M) :
    Short M (((2:ℝ)^r)^2) (light U) := by
  have hs : U ⊆ Icc 1 (2^r) := fun p h => mem_Icc.mpr ⟨(hp p h).1.pos,(hp p h).2⟩
  have hc : (U.card:ℝ) ≤ 2^r := by exact_mod_cast (show U.card ≤ 2^r by simpa using card_le_card hs)
  apply (Short.sum U hit (fun _ => (2:ℝ)^r) ?_).mono
  · rw [sum_const,nsmul_eq_mul,sq]; gcongr
  intro p h
  apply (Short.atom (hp p h).1.pos (dvd_trans (dvd_prod_of_mem id h) hd) (period_hit p)
    zero_le_one (fun n => by rw [abs_of_nonneg (hit_bounds p n).1];exact (hit_bounds p n).2)).mono
  rw [mul_one]; exact_mod_cast (hp p h).2

lemma W_short {M : ℕ} (hp : ∀ p ∈ U, Nat.Prime p) (r : ℕ) (hd : periodOf U ∣ M) :
    Short M (((2:ℝ)^r)^4) (W U r) := by
  simpa [W,← pow_mul,mul_assoc] using short_weight hp (level_sub U r) (level_card hp r)
    (fun a _ => taper_abs r a) hd 0

lemma sum_upper {f : ℕ → ℝ} {A : ℝ} {M : ℕ} (hm : 0 < M) (hs : Short M A f) (hn : ∀ n, 0 ≤ f n) :
    (∑ x : Input m, f (number x)) ≤ 8*2^m * avg M f + 2*A := by
  rw [← sum_image (f:=f) (number_inj (m:=m)).injOn]
  have sub : (univ : Finset (Input m)).image number ⊆ range (8*2^m) := by
    rintro _ h; obtain ⟨x,_,rfl⟩ := mem_image.mp h; exact mem_range.mpr (number_range x).2
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hn _)).trans
  have h := (abs_le.mp (hs.transfer hm (8*2^m))).2
  push_cast at h; linarith

lemma sum_lower {f : ℕ → ℝ} {A : ℝ} {M : ℕ} (hm : 0 < M) (hc : Nat.Coprime 4 M)
    (hs : Short (4*M) A f) (ha : 0 ≤ A) (hp : Period M f) :
    2^m * avg M f - 16*A ≤ ∑ x : Input m, f (number x) := by
  let a (n : ℕ) := hit 4 (n+3)
  let g (n : ℕ) := a n * f n
  have e (n : ℕ) : a n = if n%4 = 1 then 1 else 0 := by
    unfold a hit; split_ifs <;> first | rfl | omega
  have hp' : Period 4 a := (period_hit _).shift 3
  have sg : Short (4*M) (4*A) g := by
    have sha : Short (4*M) 4 a := by
      simpa using Short.atom (by decide : 0<4) (dvd_mul_right 4 M) hp' zero_le_one
        (fun n => by rw [e]; split <;> norm_num)
    exact sha.mul hs ha
  have hg : avg (4*M) g = 1/4 * avg M f := by
    rw [show g = fun n => a n * f n from rfl,avg_mul (by decide) hm hc hp' hp]
    unfold a; rw [avg_shift (by decide) (period_hit 4),avg_hit (by decide)];norm_num
  have eq (X : ℕ) : (∑ n ∈ range (4*X), g n) = ∑ n ∈ range X, f (4*n+1) := by
    induction X with
    | zero => simp
    | succ X ih =>
      rw [mul_add,mul_one,sum_range_add,ih,sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_succ,Finset.sum_range_succ,sum_range_zero]
      simp [g,e,Nat.add_mod]
  have h (X : ℕ) := abs_le.mp (sg.transfer (by positivity) (4*X))
  have h1 := (h (2^m+2^m)).1
  have h2 := (h (2^m)).2
  rw [eq,hg,sum_range_add] at h1
  rw [eq,hg] at h2
  rw [← Equiv.sum_comp (digits m)]
  simp only [number,value,Equiv.symm_apply_apply]
  rw [← Finset.sum_range (fun i => f (4*(2^m+i)+1))]
  push_cast at h1 h2
  linarith

lemma W_rough (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^d) (hr : 0 < r) (hdr : 32*d ≤ r)
    {n : ℕ} (h : Rough U n) : (G U)^2/4 ≤ W U r n ∧ W U r n ≤ (G U)^2 := by
  have hp := fun p h => (hu p h).1
  have h1 := (W_mean hu hr hdr).1
  rw [W_eq U hr,avg_weight U hp _ (fun _ h => mem_powerset.mp h)] at h1
  rw [W_eq U hr,weight]
  have eq (a) (ha : a ∈ U.powerset) : taper r a * ∏ p ∈ a, basis p n = taper r a * mass a := by
    congr 1; exact prod_congr rfl fun p hp => by simp [basis,hit,h p (mem_powerset.mp ha hp)]
  rw [sum_congr rfl eq]
  have lo : 3/4*G U ≤ ∑ a ∈ U.powerset, taper r a * mass a := by
    apply h1.trans; apply sum_le_sum; intro a ha
    obtain ⟨h2,h3⟩ := taper_bounds r a
    exact mul_le_mul_of_nonneg_right (by nlinarith) (mass_pos hp (mem_powerset.mp ha))
  have hi : (∑ a ∈ U.powerset, taper r a * mass a) ≤ G U := sum_le_sum fun a ha =>
    mul_le_of_le_one_left (mass_pos hp (mem_powerset.mp ha)) (taper_bounds r a).2
  have hg := G_ge hp
  constructor
  · nlinarith only [pow_le_pow_left₀ (by linarith) lo 2,sq_nonneg (G U)]
  · exact pow_le_pow_left₀ (by linarith) hi _

#print axioms sum_lower
#print axioms W_rough
end LeastPrimeBitBounds.SieveModel
