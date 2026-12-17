module
public import NarrowBase

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical

variable {m d r : ℕ} {Q L H : Finset ℕ} {f g : ℕ → ℝ}

/-- Charge the rounding loss at each distinguished prime against its own
harmonic mass. In particular there is no lower bound needed on the class size. -/
theorem light_cube {B C : ℝ}
    (hq : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^r)
    (hl : ∀ p ∈ L, Nat.Prime p) (hh : ∀ p ∈ H, Nat.Prime p)
    (hql : Disjoint Q L) (hqh : Disjoint Q H) (hlh : Disjoint L H)
    (hf : Period (periodOf L) f) (hg : Period (periodOf H) g)
    (nf : ∀ n, 0 ≤ f n) (ng : ∀ n, 0 ≤ g n)
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (sf : ∀ {M}, periodOf L ∣ M → Short M B f)
    (sg : ∀ {M}, periodOf H ∣ M → Short M C g) :
    (∑ x : Input m, light Q (number x) * f (number x) * g (number x)) ≤
      harmonic Q * (8*2^m * (avg (periodOf L) f * avg (periodOf H) g) +
        2*((2:ℝ)^r)^2 * (B*C)) := by
  have cop : (periodOf L).Coprime (periodOf H) := Nat.Coprime.prod_left fun p hp =>
    coprime_product hh (hl p hp) (disjoint_left.mp hlh hp)
  have per : Period (periodOf L * periodOf H) (fun n => f n * g n) := fun _ _ e =>
    congrArg₂ (· * ·) (hf.mono (dvd_mul_right ..) e) (hg.mono (dvd_mul_left ..) e)
  unfold light harmonic
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  obtain ⟨pp,pr⟩ := hq p hp
  have pp' : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  have cop' : p.Coprime (periodOf L * periodOf H) :=
    (coprime_product hl pp (disjoint_left.mp hql hp)).mul_right
      (coprime_product hh pp (disjoint_left.mp hqh hp))
  let M := p * (periodOf L * periodOf H)
  have hs : Short M (p * (1:ℝ)) (hit p) := Short.atom pp.pos (dvd_mul_right ..)
    (period_hit p) zero_le_one (fun n => by
      rw [abs_of_nonneg (hit_bounds p n).1]; exact (hit_bounds p n).2)
  have hfg : Short M (B*C) (fun n => f n * g n) :=
    (sf ((dvd_mul_right ..).trans (dvd_mul_left ..))).mul
      (sg ((dvd_mul_left ..).trans (dvd_mul_left ..))) hc
  have pos := mul_pos (period_pos hl) (period_pos hh)
  have e := sum_upper (m:=m) (mul_pos pp.pos pos) (hs.mul hfg (mul_nonneg hb hc))
    (fun n => mul_nonneg (hit_bounds p n).1 (mul_nonneg (nf n) (ng n)))
  rw [avg_mul pp.pos pos cop' (period_hit p) per,avg_mul (period_pos hl) (period_pos hh) cop hf hg,
    avg_hit pp.pos,mul_one] at e
  have round : (p:ℝ) ≤ 1 / (p:ℝ) * ((2:ℝ)^r)^2 := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ pp',← sq]
    exact pow_le_pow_left₀ pp'.le (by exact_mod_cast pr) _
  simp only [mul_assoc (hit p _)]
  apply e.trans
  linarith only [mul_le_mul_of_nonneg_right round (mul_nonneg hb hc)]

/-- On the counted inputs every sieve prime is absent, since only the
marked divisor can be at most `2^d`. -/
theorem D_le_cube {b : ℕ} (hq : dyadic d Q)
    (hl : L ⊆ primes d) (hh : H ⊆ primes d) (hql : Disjoint Q L) (hqh : Disjoint Q H)
    (nf : ∀ n, 0 ≤ f n) (ng : ∀ n, 0 ≤ g n)
    (rf : ∀ n, Rough L n → G L ^ 2 / 4 ≤ f n)
    (rg : ∀ n, Rough H n → G H ^ 2 / 4 ≤ g n) :
    ((D m d b Q).card:ℝ) * ((G L * G H)^2 / 16) ≤
      ∑ x : Input m, light Q (number x) * f (number x) * g (number x) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => mul_nonneg (mul_nonneg (light_pos ..) (nf _)) (ng _)))
  intro x hx
  obtain ⟨p,hp,V,_,hv,he⟩ := (mem_filter.mp hx).2
  have one : 1 ≤ light Q (number x) := light_one (fun h => h p hp (he.symm ▸ dvd_mul_right ..))
  have rough (U : Finset ℕ) (hu : U ⊆ primes d) (dis : Disjoint Q U) : Rough U (number x) := by
    intro t ht
    obtain ⟨pt,lt⟩ := prime_set hu t ht
    have ht' : t ∉ V := fun h => (hv t h).2.not_ge lt
    rw [he]
    exact pt.coprime_iff_not_dvd.mp (((Nat.coprime_primes pt (hq p hp).1).mpr
      (fun h => disjoint_left.mp dis hp (h ▸ ht))).mul_right
      (coprime_product (fun q h => (hv q h).1) pt ht'))
  rw [show (G L * G H)^2 / 16 = 1 * (G L^2 / 4) * (G H^2 / 4) by ring]
  exact mul_le_mul (mul_le_mul one (rf _ (rough L hl hql)) (by positivity) (light_pos ..))
    (rg _ (rough H hh hqh)) (by positivity) (mul_nonneg (light_pos ..) (nf _))

#print axioms light_cube
#print axioms D_le_cube
end LeastPrimeBitBounds.Narrow
