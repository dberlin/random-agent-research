module
public import AdaptiveChebyshev
public import AdaptiveModel
@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset Real GrowingBudget Filter
open scoped Classical

def highPrimes (b : ℕ) := interval ((2:ℝ)^b)
def lowPrimes (b : ℕ) := interval (2*(2:ℝ)^b/3)

lemma interval_mem {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (h : p ∈ interval x) :
    p.Prime ∧ 3*x/4 < p ∧ (p:ℝ) ≤ x := by
  obtain ⟨h,hp⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_Ioc.mp h
  exact ⟨hp,(Nat.floor_lt (by positivity)).mp a,(Nat.le_floor_iff hx).mp b⟩

lemma high_mem {b p : ℕ} (hb : 2 ≤ b) (h : p ∈ highPrimes b) :
    p.Prime ∧ 3*2^b < 4*p ∧ p < 2^b := by
  obtain ⟨hp,hl,hu⟩ := interval_mem (x:=(2:ℝ)^b) (by positivity) h
  refine ⟨hp,by exact_mod_cast (show 3*(2:ℝ)^b < 4*p by linarith),lt_of_le_of_ne (by exact_mod_cast hu) ?_⟩
  intro e
  have hd : 2 ∣ p := e.symm ▸ dvd_pow_self _ (by omega)
  have hbig : 2^2 ≤ p := by rw [e]; exact Nat.pow_le_pow_right (by decide) hb
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

lemma low_mem {b p : ℕ} (h : p ∈ lowPrimes b) : p.Prime ∧ 2^b < 2*p ∧ 3*p ≤ 2*2^b := by
  obtain ⟨hp,hl,hu⟩ := interval_mem (x:=2*(2:ℝ)^b/3) (by positivity) h
  exact ⟨hp,by exact_mod_cast (show (2:ℝ)^b < 2*p by linarith),
    by exact_mod_cast (show 3*(p:ℝ) ≤ 2*(2:ℝ)^b by linarith)⟩

theorem band_counts : ∀ᶠ b : ℕ in atTop,
    2^b ≤ 1024*b*(highPrimes b).card ∧ 2^b ≤ 1024*b*(lowPrimes b).card := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have ht' : Tendsto (fun b : ℕ => 2*(2:ℝ)^b/3) atTop atTop := by
    apply tendsto_atTop.2; intro x
    filter_upwards [ht.eventually (eventually_ge_atTop (3*x/2))] with b h
    linarith
  filter_upwards [ht.eventually interval_count, ht'.eventually interval_count] with b hi lo
  have hu : log ((2:ℝ)^b) ≤ (b:ℝ) := by
    rw [log_pow]; exact mul_le_of_le_one_right (by positivity) log_two_le
  have hl : log (2*(2:ℝ)^b/3) ≤ (b:ℝ) := (log_le_log (by positivity) (by linarith [show (0:ℝ) < 2^b by positivity])).trans hu
  change (2:ℝ)^b ≤ 512*log ((2:ℝ)^b)*(highPrimes b).card at hi
  change 2*(2:ℝ)^b/3 ≤ 512*log (2*(2:ℝ)^b/3)*(lowPrimes b).card at lo
  constructor
  · exact_mod_cast hi.trans (show 512*log ((2:ℝ)^b)*(highPrimes b).card ≤ 1024*(b:ℝ)*(highPrimes b).card from
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) b]) (by positivity))
  · exact_mod_cast (show (2:ℝ)^b ≤ 1024*(b:ℝ)*(lowPrimes b).card by
      linarith only [lo,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (lowPrimes b).card),show (0:ℝ) < 2^b by positivity])

/-- `m` is the number of variable bits, so `(m+2)/2 = ceil((m+1)/2)`. -/
def balanced (m n : ℕ) :=
  let b := (m+2)/2
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 2^(b-1) ≤ p ∧ p < 2^b ∧
    2^(b-1) ≤ q ∧ q < 2^b ∧ n = p*q

def Required (m : ℕ) (prime : Bool) (n : ℕ) := if prime then n.Prime else balanced m n

def marked (m : ℕ) (prime : Bool) := univ.filter fun x : Input m => Required m prime (value x)

def forbidden (m n : ℕ) := ∃ d : ℕ, 2 ≤ d ∧ d ≤ 2^((m+1)/6) ∧ d ∣ n

def encode (m n : ℕ) := digits m (Fin.ofNat (2^m) (n-2^m))
lemma value_encode {m n : ℕ} (hl : 2^m ≤ n) (hu : n < 2*2^m) : value (encode m n) = n := by
  simp only [encode,value,Equiv.symm_apply_apply,Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma product_card {m : ℕ} (P : Finset ℕ)
    (hm : ∀ p ∈ P, ∀ q ∈ P, 2^m ≤ p*q ∧ p*q < 2*2^m ∧ (p ≠ q → balanced m (p*q)))
    (hp : ∀ p ∈ P, p.Prime) :
    P.card^2 ≤ P.card + 2*(marked m false).card := by
  let A := (P ×ˢ P).filter fun t => t.1 ≠ t.2
  let B := (P ×ˢ P).filter fun t => ¬ t.1 ≠ t.2
  let f := fun t : ℕ × ℕ => (encode m (t.1*t.2),decide (t.1 < t.2))
  have key (t) (ht : t ∈ A) : value (f t).1 = t.1*t.2 ∧ t.1.Prime ∧ t.2.Prime ∧ t.1 ≠ t.2 ∧ balanced m (t.1*t.2) := by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨l,u,e⟩ := hm _ a _ b
    exact ⟨value_encode l u,hp _ a,hp _ b,h',e h'⟩
  have ha : A.card ≤ (marked m false ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      have h := key _ ht
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp [Required,h.1,h.2.2.2.2]⟩,mem_univ _⟩
    · intro t ht u hu e
      obtain ⟨a,hp,_,ne,_⟩ := key _ ht
      obtain ⟨b,hp',hq',_,_⟩ := key _ hu
      have eq : t.1*t.2 = u.1*u.2 := a.symm.trans ((congrArg (fun v => value v.1) e).trans b)
      have hd : t.1 ∣ u.1*u.2 := eq ▸ dvd_mul_right _ _
      have flag := congrArg Prod.snd e
      simp [f] at flag
      rcases hp.dvd_mul.mp hd with h|h
      · have h₁ := (Nat.prime_dvd_prime_iff_eq hp hp').mp h
        rw [← h₁] at eq
        exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hp.pos eq)
      · have h₂ := (Nat.prime_dvd_prime_iff_eq hp hq').mp h
        rw [← h₂,mul_comm u.1] at eq
        have := Nat.eq_of_mul_eq_mul_left hp.pos eq
        omega
  have hb : B.card ≤ P.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro t ht; exact (mem_product.mp (mem_filter.mp ht).1).1
    · intro a ha b hb e; apply Prod.ext e
      exact (not_not.mp (mem_filter.mp ha).2).symm.trans (e.trans (not_not.mp (mem_filter.mp hb).2))
  have eq : A.card + B.card = (P ×ˢ P).card := card_filter_add_card_filter_not ..
  rw [card_product] at eq
  simp only [card_product,card_univ,Fintype.card_bool] at ha
  rw [sq]; omega

lemma band_fit (m : ℕ) (hm : 20 ≤ m) :
    let b := (m+2)/2
    let P := if 2*b = m+1 then highPrimes b else lowPrimes b
    (∀ p ∈ P, p.Prime) ∧ (∀ p ∈ P, ∀ q ∈ P, 2^m ≤ p*q ∧ p*q < 2*2^m ∧ (p ≠ q → balanced m (p*q))) := by
  intro b P
  have hb : 2 ≤ b := by unfold b; omega
  have bits (p) (h : p ∈ P) : p.Prime ∧ 2^(b-1) ≤ p ∧ p < 2^b := by
    have he : 2^b = 2*2^(b-1) := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
    unfold P at h; split at h
    · obtain ⟨hp,a,b⟩ := high_mem hb h; exact ⟨hp,by omega,b⟩
    · obtain ⟨hp,a,b⟩ := low_mem h; exact ⟨hp,by omega,by omega⟩
  refine ⟨fun p hp => (bits p hp).1,?_⟩
  intro p hp q hq
  obtain ⟨a,b₁,b₂⟩ := bits _ hp
  obtain ⟨a',c₁,c₂⟩ := bits _ hq
  suffices 2^m ≤ p*q ∧ p*q < 2*2^m from ⟨this.1,this.2,fun h => ⟨p,q,a,a',h,b₁,b₂,c₁,c₂,rfl⟩⟩
  have e : 2^b * 2^b = 2^(2*b) := by rw [← pow_add,two_mul]
  by_cases h : 2*b = m+1
  · simp only [P,ite_eq_left h] at hp hq
    rw [h,pow_succ] at e
    have lo := Nat.mul_le_mul (high_mem hb hp).2.1.le (high_mem hb hq).2.1.le
    have hi := Nat.mul_lt_mul_of_lt_of_lt b₂ c₂
    constructor <;> nlinarith only [e,lo,hi,Nat.zero_le (2^m)]
  · simp only [P,ite_eq_right h] at hp hq
    rw [show 2*b=m+2 by unfold b at *; omega,pow_add] at e
    have lo := Nat.mul_le_mul (low_mem hp).2.1.le (low_mem hq).2.1.le
    have hi := Nat.mul_le_mul (low_mem hp).2.2 (low_mem hq).2.2
    constructor <;> nlinarith only [e,lo,hi,show 0 < (2:ℕ)^m by positivity]

lemma product_density : ∀ᶠ m : ℕ in atTop, 2^m ≤ 2^24*(m+1)^2*(marked m false).card := by
  have hb : Tendsto (fun m : ℕ => (m+2)/2) atTop atTop := by
    apply tendsto_atTop.2; intro n; filter_upwards [eventually_ge_atTop (2*n)] with m h; omega
  filter_upwards [hb.eventually band_counts,eventually_ge_atTop 64] with m h hm
  let b := (m+2)/2
  let P := if 2*b = m+1 then highPrimes b else lowPrimes b
  have count : 2^b ≤ 1024*b*P.card := by unfold P; split; exact h.1; exact h.2
  have big := power_dominates b (by unfold b; omega)
  have pos : 2 ≤ P.card := by
    by_contra! e; have : 32 ≤ b := by unfold b; omega
    nlinarith [Nat.mul_le_mul_left (1024*b) (show P.card ≤ 1 by omega)]
  have sq : P.card^2 ≤ 4*(marked m false).card := by
    have t := product_card P (band_fit m (by omega)).2 (band_fit m (by omega)).1
    nlinarith
  calc
    2^m ≤ (2^b)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
    _ ≤ (1024*b*P.card)^2 := Nat.pow_le_pow_left count _
    _ = 1024^2*b^2*P.card^2 := by ring
    _ ≤ 1024^2*(m+1)^2*(4*(marked m false).card) := by gcongr; unfold b; omega
    _ ≤ _ := by ring_nf; omega

theorem marked_density : ∀ᶠ m : ℕ in atTop, ∀ y, 2^m ≤ 2^24*(m+1)^2*(marked m y).card := by
  filter_upwards [product_density,eventually_ge_atTop 20] with m h hm y
  cases y
  · exact h
  apply (dyadic_density m hm).trans
  apply Nat.mul_le_mul (by nlinarith)
  have he (p) (h : p ∈ primeBin (2^m)) : value (encode m p) = p := by
    obtain ⟨h,pr⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    have hbig : 2 < 2^m := by nlinarith [power_dominates m hm]
    apply value_encode hl.le; apply lt_of_le_of_ne hu; intro e
    have hd : 2 ∣ p := e.symm ▸ dvd_mul_right _ _
    rcases (Nat.dvd_prime pr).mp hd with h|h <;> omega
  apply card_le_card_of_injOn (encode m)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,by simp [Required,he p hp,(mem_filter.mp hp).2]⟩
  · intro p hp q hq e
    exact (he p hp).symm.trans ((congrArg value e).trans (he q hq))
#print axioms marked_density
end AdaptiveDivisorBounds
