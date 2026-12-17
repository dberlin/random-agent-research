module
public import RandomAsymptotic
public import AdaptivePrimes

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open Real Finset Filter GrowingBudget
open AdaptiveDivisorBounds (highPrimes high_mem band_counts encode value_encode)
open scoped Classical Topology

variable {m j p r W T : ℕ} {C : Type} [Fintype C]

def primes (m : ℕ) := univ.filter fun x : Input m => (value x).Prime

def TwoPrimes (m n : ℕ) := ∃ p r j : ℕ, p.Prime ∧ r.Prime ∧ p < r ∧ n = p*r ∧
    (m+3)/3 ≤ j ∧ j ≤ (m+1)/2 ∧ 2^(j-1) ≤ p ∧ p < 2^j

def semiprimes (m : ℕ) := univ.filter fun x : Input m => TwoPrimes m (value x)

lemma prime_disjoint (hm : 20 ≤ m) : Disjoint (primes m) (forbidden m) := by
  apply disjoint_left.mpr
  intro x hx hd
  obtain ⟨d,h1,h2,h3⟩ := (mem_filter.mp hd).2
  have hp : (value x).Prime := (mem_filter.mp hx).2
  have e := (hp.dvd_iff_eq (show d ≠ 1 by omega)).mp h3
  have h4 : 2^((m+1)/6) < (2:ℕ)^m := Nat.pow_lt_pow_right (by decide) (by omega)
  have h5 : 2^m ≤ value x := Nat.le_add_right _ _
  omega

lemma semiprime_disjoint (hm : 20 ≤ m) : Disjoint (semiprimes m) (forbidden m) := by
  apply disjoint_left.mpr
  intro x hx hd
  obtain ⟨p,r,j,hp,hr,hpr,he,hj,_,hl,_⟩ := (mem_filter.mp hx).2
  obtain ⟨d,h1,h2,h3⟩ := (mem_filter.mp hd).2
  have h4 : 2^((m+1)/6) < (2:ℕ)^(j-1) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hq' := Nat.le_of_dvd (show 0 < d by omega) hqd
  rw [he] at h3
  rcases hq.dvd_mul.mp (hqd.trans h3) with a|a
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp a; omega
  · have := (Nat.prime_dvd_prime_iff_eq hq hr).mp a; omega

private def lengths (m : ℕ) := Icc ((m+3)/3) (m/2)
private def pairs (m j : ℕ) := highPrimes j ×ˢ highPrimes (m+1-j)
private def products (m : ℕ) := (lengths m).biUnion (pairs m)

private lemma pair_spec (hm : 100 ≤ m) (hj : j ∈ lengths m) (ht : (p,r) ∈ pairs m j) :
    p.Prime ∧ r.Prime ∧ p < r ∧ 2^(j-1) ≤ p ∧ p < 2^j ∧
      2^m ≤ p*r ∧ p*r < 2*2^m := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  obtain ⟨hp,hr⟩ := mem_product.mp ht
  obtain ⟨a,b,c⟩ := high_mem (show 2 ≤ j by omega) hp
  obtain ⟨d,e,f⟩ := high_mem (show 2 ≤ m+1-j by omega) hr
  have h1 : 2^j = 2*2^(j-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h2 : 2*2^j ≤ (2:ℕ)^(m+1-j) := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^j * (2:ℕ)^(m+1-j) = 2*2^m := by
    rw [← pow_add,Nat.add_sub_of_le (by omega),pow_succ']
  have h4 := Nat.mul_le_mul b.le e.le
  have h5 := Nat.mul_lt_mul_of_lt_of_lt c f
  change p < _ at c; change 3*2^j < 4*p at b
  change r < _ at f; change 3*2^(m+1-j) < 4*r at e
  refine ⟨a,d,by omega,by omega,c,?_,h5.trans_eq h3⟩
  change 3*2^j*(3*2^(m+1-j)) ≤ 4*p*(4*r) at h4
  nlinarith only [h4,h3,Nat.zero_le (2^m)]

private lemma products_card (hm : 100 ≤ m) : (products m).card ≤ (semiprimes m).card := by
  let f := fun t : ℕ × ℕ => encode m (t.1*t.2)
  have he (t : ℕ × ℕ) (ht : t ∈ products m) :
      value (f t) = t.1*t.2 ∧ t.1.Prime ∧ t.2.Prime ∧ t.1 < t.2 ∧ f t ∈ semiprimes m := by
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp ht
    obtain ⟨hp,hr,hpr,hl,hu,h1,h2⟩ := pair_spec hm hj (p:=t.1) (r:=t.2) h
    have eq : value (f t) = t.1*t.2 := value_encode h1 h2
    obtain ⟨ha,hb⟩ := mem_Icc.mp hj
    exact ⟨eq,hp,hr,hpr,mem_filter.mpr ⟨mem_univ _,t.1,t.2,j,hp,hr,hpr,eq,ha,by omega,hl,hu⟩⟩
  apply card_le_card_of_injOn f
  · exact fun t h => (he t h).2.2.2.2
  · intro t ht u hu e
    obtain ⟨a,hp,_,lt,_⟩ := he t ht
    obtain ⟨b,hp',hr',lt',_⟩ := he u hu
    have eq := a.symm.trans ((congrArg value e).trans b)
    have hd : t.1 ∣ u.1*u.2 := eq ▸ dvd_mul_right _ _
    rcases hp.dvd_mul.mp hd with h|h
    · have h₁ := (Nat.prime_dvd_prime_iff_eq hp hp').mp h
      rw [← h₁] at eq
      exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hp.pos eq)
    · have h₂ := (Nat.prime_dvd_prime_iff_eq hp hr').mp h
      rw [← h₂,mul_comm u.1] at eq
      have := Nat.eq_of_mul_eq_mul_left hp.pos eq
      omega

private lemma lengths_disjoint (hm : 100 ≤ m) : Set.PairwiseDisjoint (lengths m : Set ℕ) (pairs m) := by
  intro i hi j hj ne
  apply disjoint_left.mpr
  rintro ⟨p,r⟩ ha hb
  obtain ⟨_,_,_,hl,hu,_⟩ := pair_spec hm hi ha
  obtain ⟨_,_,_,hl',hu',_⟩ := pair_spec hm hj hb
  rcases lt_or_gt_of_ne ne with e|e
  · exact hu.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j-1)).trans hl')
  · exact hu'.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ i-1)).trans hl)

lemma many_products : ∀ᶠ m : ℕ in atTop, 2^m ≤ 2^26*m*(semiprimes m).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 band_counts
  filter_upwards [eventually_ge_atTop (100+3*N)] with m h
  have hm : 100 ≤ m := by omega
  have card : m ≤ 10*(lengths m).card := by unfold lengths; rw [Nat.card_Icc]; omega
  have bound (j) (hj : j ∈ lengths m) : 2^m ≤ (1024*m)^2 * (pairs m j).card := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    rw [pairs,card_product,sq,mul_mul_mul_comm]
    apply le_trans (b := 2^j*2^(m+1-j))
    · rw [← pow_add,Nat.add_sub_of_le (by omega)]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul ((hN j (by omega)).1.trans (by gcongr; omega))
      ((hN (m+1-j) (by omega)).1.trans (by gcongr; omega))
  have e := sum_le_sum (s := lengths m) bound
  rw [sum_const,smul_eq_mul,← mul_sum,← card_biUnion (lengths_disjoint hm)] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
  have f := Nat.mul_le_mul_left ((1024*m)^2) (products_card hm)
  change (lengths m).card*2^m ≤ (1024*m)^2*(products m).card at e
  nlinarith only [e,f,Nat.mul_le_mul_right (2^m) card,Nat.zero_le (m^2*(semiprimes m).card)]

lemma many_primes : ∀ᶠ m : ℕ in atTop, 2^m ≤ 2^26*m*(primes m).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 band_counts
  filter_upwards [eventually_ge_atTop (N+20)] with m hm
  have he (p : ℕ) (hp : p ∈ highPrimes (m+1)) : value (encode m p) = p := by
    obtain ⟨_,h1,h2⟩ := high_mem (by omega) hp
    rw [pow_succ'] at h1 h2
    exact value_encode (by omega) h2
  have hc : (highPrimes (m+1)).card ≤ (primes m).card := by
    apply card_le_card_of_injOn (encode m)
    · intro p h
      exact mem_filter.mpr ⟨mem_univ _,by rw [he p h]; exact (high_mem (by omega) h).1⟩
    · intro p hp r hr e
      exact (he p hp).symm.trans ((congrArg value e).trans (he r hr))
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ m)).trans
    ((hN (m+1) (by omega)).1.trans (Nat.mul_le_mul (by omega) hc))

/-- Pointwise two-sided error for a total predicate, with `true` its YES label. -/
def Decides (P : RandomBP m W C) (T : ℕ) (f : ℕ → Prop) :=
  ∀ x, (f (value x) → 2/3 ≤ P.prob T x) ∧ (¬ f (value x) → P.prob T x ≤ 1/3)

def HasDivisor (m n : ℕ) := ∃ d : ℕ, 2 ≤ d ∧ d ≤ 2^((m+1)/6) ∧ d ∣ n

/-- The three arithmetic tasks, including arbitrary behavior on the gap
between the two promised sets in the last alternative. -/
def ArithmeticTask (P : RandomBP m W C) (T : ℕ) :=
  Decides P T Nat.Prime ∨ Decides P T (HasDivisor m) ∨
    P.Separates T (semiprimes m) (forbidden m) (1/3)

lemma task_bound : ∀ᶠ m : ℕ in atTop, ∀ {W T : ℕ} {C : Type} [Fintype C]
    (P : RandomBP m W C), ArithmeticTask P T →
    ∃ (Q : RandomBP m W C) (Y : Finset (Input m)), (1/2^26:ℝ)/m ≤ density Y ∧
      Disjoint Y (forbidden m) ∧ Q.Separates T Y (forbidden m) (1/3) := by
  filter_upwards [many_primes,many_products,eventually_ge_atTop 20] with m hp hr hm W T C _ P ht
  have hd : Disjoint (primes m) (forbidden m) := prime_disjoint hm
  have dens (Y : Finset (Input m)) (h : 2^m ≤ 2^26*m*Y.card) : (1/2^26:ℝ)/m ≤ density Y := by
    have h' : (2:ℝ)^m ≤ 2^26*m*Y.card := by exact_mod_cast h
    unfold density
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rcases ht with ht|ht|ht
  · refine ⟨P,primes m,dens _ hp,hd,fun x h => ?_, fun x h => ?_⟩
    · linarith [(ht x).1 (mem_filter.mp h).2]
    · exact (ht x).2 (fun p => disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _,p⟩) h)
  · refine ⟨P.flip,primes m,dens _ hp,hd,fun x h => ?_,fun x h => ?_⟩
    · rw [RandomBP.flip_prob]
      linarith [(ht x).2 (fun d => disjoint_left.mp hd h (mem_filter.mpr ⟨mem_univ _,d⟩))]
    · rw [RandomBP.flip_prob]
      linarith [(ht x).1 (mem_filter.mp h).2]
  · exact ⟨P,semiprimes m,dens _ hr,semiprime_disjoint hm,ht⟩

/-- Abstract: `n` is the full bit length including its fixed leading one. -/
theorem arithmetic_lower_bound (S : ℕ → ℝ) (hs : ∀ᶠ n : ℕ in atTop, 1 ≤ S n)
    (ho : Tendsto (fun n : ℕ => S n / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ {W T : ℕ} {C : Type} [Fintype C] (P : RandomBP (n-1) W C),
      (W:ℝ) ≤ (2:ℝ)^(S n) → ArithmeticTask P T → timeBound n (S n) / 10^10 ≤ T := by
  obtain ⟨L₀,h⟩ := uniform_bound (by positivity : (0:ℝ) < 1/2^26)
  obtain ⟨N,hN⟩ := eventually_atTop.1 task_bound
  let B := exp (L₀*log 2)
  have hp : 0 < B := exp_pos _
  filter_upwards [hs,eventually_ge_atTop (N+2),ho.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/B by positivity))] with n hS hn hb W T C _ P hw ht
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : L₀ ≤ logb 2 ((n:ℝ)/S n) := by
    rw [logb,le_div_iff₀ (by positivity),← exp_le_exp,exp_log (by positivity)]
    change B ≤ (n:ℝ)/S n
    rw [le_div_iff₀ (by linarith : 0 < S n)]
    change S n / (n:ℝ) < 1/B at hb
    rw [div_lt_div_iff₀ hn' hp] at hb
    linarith
  obtain ⟨Q,Y,hy,hd,he⟩ := hN (n-1) (by omega) P ht
  exact h (n-1) n (S n) (by omega) (by exact_mod_cast Nat.sub_le n 1)
    (by exact_mod_cast (show n ≤ 2*(n-1) by omega)) hS hl Q Y hw hy hd he

#print axioms many_products
#print axioms arithmetic_lower_bound
end RandomizedDivisorBounds
