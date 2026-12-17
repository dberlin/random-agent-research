module
public import BitPrimeMass
public import PrimeTransfer

/-! A linearly tapered orthogonal weight. At a prime hit its two adjacent
coefficients differ by at most the relative logarithm of that prime. -/
@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Finset Real
open scoped Classical

variable {m r d q : ℕ} {U a : Finset ℕ}

def G (U : Finset ℕ) := ∑ a ∈ U.powerset, mass a
def taper (r : ℕ) (a : Finset ℕ) := max 0 (1 - log (periodOf a) / (r*log 2))
def level (U : Finset ℕ) (r : ℕ) := U.powerset.filter fun a => periodOf a ≤ 2^r
def W (U : Finset ℕ) (r : ℕ) := weight (level U r) (taper r)
def light (U : Finset ℕ) (n : ℕ) := ∑ p ∈ U, hit p n

theorem mass_pos (hu : ∀ p ∈ U, Nat.Prime p) (ha : a ⊆ U) : 0 ≤ mass a := by
  apply prod_nonneg
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (hu p (ha hp)).one_lt
  exact div_nonneg zero_le_one (sub_nonneg.mpr h.le)

theorem G_ge (hu : ∀ p ∈ U, Nat.Prime p) : 1 ≤ G U := by
  simpa [mass,G] using single_le_sum (f := mass) (fun a h => mass_pos hu (mem_powerset.mp h))
    (show ∅ ∈ U.powerset by simp)

theorem G_upper (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^m) (hm : 1 ≤ log m) : G U ≤ (m:ℝ)^32 := by
  rw [G,mass_sum]
  calc
    _ ≤ ∏ p ∈ U, exp (2*(1/(p:ℝ))) := by
      apply prod_le_prod₀
      · intro p hp
        have h : (1:ℝ) < p := by exact_mod_cast (hu p hp).1.one_lt
        exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
      intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast (hu p hp).1.two_le
      have h1 : (0:ℝ) < p-1 := by linarith
      have h2 : (0:ℝ) < p := by linarith
      apply le_trans _ (add_one_le_exp _)
      rw [add_comm, add_le_add_iff_right]; field_simp; linarith
    _ ≤ _ := by
      have mp : (0:ℝ) < m := by
        by_contra! h
        have : m = 0 := by exact_mod_cast (le_antisymm h (by positivity))
        norm_num [this] at hm
      rw [← exp_sum,← mul_sum,← exp_log (by positivity : 0 < (m:ℝ)^32),log_pow,exp_le_exp]
      push_cast; linarith [reciprocal_primes m U hu]
where
  mass_sum : (∑ a ∈ U.powerset, mass a) = ∏ p ∈ U, (1+1/((p:ℝ)-1)) := (prod_one_add ..).symm

theorem level_sub (U : Finset ℕ) (r : ℕ) : ∀ a ∈ level U r, a ⊆ U ∧ periodOf a ≤ 2^r :=
  fun _ h => ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem level_card (hu : ∀ p ∈ U, Nat.Prime p) (r : ℕ) : (level U r).card ≤ 2^r := by
  apply le_trans _ (support_card _)
  apply card_le_card
  intro a ha
  obtain ⟨hs,hp⟩ := level_sub U r a ha
  have hpa : ∀ p ∈ a, Nat.Prime p := fun p h => hu p (hs h)
  refine mem_image.mpr ⟨periodOf a,mem_Icc.mpr ⟨period_pos hpa,hp⟩,?_⟩
  exact Nat.primeFactors_prod hpa

theorem taper_bounds (r : ℕ) (a : Finset ℕ) : 0 ≤ taper r a ∧ taper r a ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (log_natCast_nonneg _) (by positivity)))⟩

theorem taper_abs (r : ℕ) (a : Finset ℕ) : |taper r a| ≤ 1 := by
  rw [abs_of_nonneg (taper_bounds ..).1]; exact (taper_bounds ..).2

theorem W_eq (U : Finset ℕ) (hr : 0 < r) : W U r = weight U.powerset (taper r) := by
  funext x
  unfold W weight
  congr 1
  apply sum_subset (filter_subset ..)
  intro a ha hh
  have h : (2:ℝ)^r < periodOf a := by
    exact_mod_cast (lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨ha,h⟩)) : 2^r < periodOf a)
  have hlog := log_le_log (by positivity) h.le
  rw [log_pow] at hlog
  have he : taper r a = 0 := max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hlog))
  rw [he,zero_mul]

theorem mass_cost (hu : ∀ p ∈ U, Nat.Prime p) :
    ∑ a ∈ U.powerset, log (periodOf a)*mass a ≤ (∑ p ∈ U, log p / p)*G U := by
  have eq (a) (ha : a ∈ U.powerset) : log (periodOf a)*mass a =
      ∑ p ∈ U, if p ∈ a then log p * mass a else 0 := by
    have sub := mem_powerset.mp ha
    rw [← sum_filter, filter_mem_eq_inter,inter_eq_right.mpr sub,← sum_mul,periodOf,Nat.cast_prod,
      log_prod (fun p h => Nat.cast_ne_zero.mpr (hu p (sub h)).ne_zero)]
  rw [sum_congr rfl eq,sum_comm,sum_mul]
  apply sum_le_sum
  intro p hp
  have hp' : (1:ℝ) < p := by exact_mod_cast (hu p hp).one_lt
  have hne : p ∉ U.erase p := notMem_erase _ _
  simp only [G]
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert hne]
  conv_rhs => rhs; rw [← insert_erase hp,sum_powerset_insert hne]
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro a ha
  have hn : p ∉ a := fun h => hne (mem_powerset.mp ha h)
  simp only [hn,ite_false,mem_insert_self,ite_true,zero_add,mass,prod_insert hn]
  have h1 : (0:ℝ) < p-1 := by linarith
  apply le_of_eq
  field_simp; ring

theorem W_mean (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^d) (hr : 0 < r) (hdr : 32*d ≤ r) :
    3/4 * G U ≤ avg (periodOf U) (W U r) ∧ avg (periodOf U) (W U r) ≤ G U := by
  have hp (p) (h : p ∈ U) := (hu p h).1
  rw [W_eq U hr,avg_weight U hp _ (fun _ h => mem_powerset.mp h)]
  have hn := zero_le_one.trans (G_ge hp)
  have ht : (0:ℝ) < r*log 2 := by positivity
  constructor
  · have he (a) (ha : a ∈ U.powerset) : mass a - 2*(log (periodOf a)*mass a)/(r*log 2) ≤
        taper r a ^ 2 * mass a := by
      have h : 1-log (periodOf a)/(r*log 2) ≤ taper r a := le_max_right ..
      have h' : 1-2*(log (periodOf a)/(r*log 2)) ≤ taper r a ^ 2 := by nlinarith [sq_nonneg (taper r a-1)]
      exact (le_of_eq (by ring : _ = (1-2*(log (periodOf a)/(r*log 2))) * mass a)).trans
        (mul_le_mul_of_nonneg_right h' (mass_pos hp (mem_powerset.mp ha)))
    apply le_trans _ (sum_le_sum he)
    rw [sum_sub_distrib,← sum_div,← mul_sum,le_sub_comm,div_le_iff₀ ht]
    change _ ≤ (G U - 3/4*G U)*(r*log 2)
    have hh := mul_le_mul_of_nonneg_right (prime_sums d U hu).1 hn
    have hrd : 32*(d:ℝ) ≤ r := by exact_mod_cast hdr
    linarith only [mass_cost hp,hh,mul_le_mul_of_nonneg_right hrd (show 0 ≤ log 2 * G U by positivity)]
  · apply sum_le_sum
    intro a h
    exact mul_le_of_le_one_left (mass_pos hp (mem_powerset.mp h)) (by
      obtain ⟨h1,h2⟩ := taper_bounds r a; nlinarith)

theorem W_light (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^d) (hr : 0 < r) :
    avg (periodOf U) (fun n => light U n * W U r n) ≤
      4*((d:ℝ)/r)^2 * G U := by
  have hp (p) (h : p ∈ U) := (hu p h).1
  have ht : (0:ℝ) < r*log 2 := by positivity
  have hn := zero_le_one.trans (G_ge hp)
  unfold light
  simp only [sum_mul]
  rw [avg_sum _ _ (fun p n => hit p n * W U r n)]
  let c : ℝ := d/r/(r*log 2)
  have h (p) (hp' : p ∈ U) : avg (periodOf U) (fun n => hit p n * W U r n) ≤ log p/p * (c * G U) := by
    have ht' : (0:ℝ) < p := by exact_mod_cast (hp p hp').pos
    rw [W_eq U hr,avg_weight_hit U hp _ hp']
    have he (a) (ha : a ∈ (U.erase p).powerset) :
        (taper r a - taper r (insert p a))^2 * mass a ≤ log p * c * mass a := by
      apply mul_le_mul_of_nonneg_right _ (mass_pos hp ((mem_powerset.mp ha).trans (erase_subset ..)))
      have hpa := fun q (h : q ∈ a) => hp q (mem_erase.mp (mem_powerset.mp ha h)).2
      have hne : p ∉ a := fun h => (notMem_erase _ _) (mem_powerset.mp ha h)
      have heq : log (periodOf (insert p a)) = log p + log (periodOf a) := by
        rw [periodOf,prod_insert hne,Nat.cast_mul,log_mul ht'.ne' (Nat.cast_ne_zero.mpr (period_pos hpa).ne')]
      have h0 := log_natCast_nonneg p
      have h1 := log_le_log ht' (show (p:ℝ) ≤ 2^d by exact_mod_cast (hu p hp').2)
      rw [log_pow] at h1
      have h2 : log p/(r*log 2) ≤ (d:ℝ)/r := by
        rw [div_le_div_iff₀ ht (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) r)]
      have h3 : |taper r a - taper r (insert p a)| ≤ log p/(r*log 2) := by
        simp only [taper,heq,add_div]
        have h4 := div_nonneg h0 ht.le
        rw [abs_le]; constructor <;> simp only [max_def] <;> split_ifs <;> linarith
      rw [← sq_abs,sq]
      exact (mul_le_mul (h3.trans h2) h3 (abs_nonneg _) (by positivity)).trans_eq (by unfold c; ring)
    have hsub : G (U.erase p) ≤ G U := sum_le_sum_of_subset_of_nonneg
      (powerset_mono.mpr (erase_subset ..)) (fun a h _ => mass_pos hp (mem_powerset.mp h))
    refine (mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity : (0:ℝ) ≤ 1/p)).trans ?_
    rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub
      (show 0 ≤ log p*c by unfold c; exact mul_nonneg (log_natCast_nonneg _) (by positivity))) (by positivity))
    exact le_of_eq (by ring)
  apply (sum_le_sum h).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (prime_sums d U hu).1 (by unfold c; positivity : 0 ≤ c*G U)).trans
  unfold c
  apply le_of_eq; field_simp

#print axioms W_mean
#print axioms W_light
end LeastPrimeBitBounds.SieveModel
