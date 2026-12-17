module
public import LiftedFrequency

@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset
open scoped Classical
variable {Q : Finset ℕ} {t h P : ℕ}

abbrev primeOf (x : Freq Q) := x.1.val
abbrev numOf (x : Freq Q) := x.2.val

theorem freq_ext {x y : Freq Q} (h : primeOf x = primeOf y) (g : numOf x = numOf y) : x = y := by
  rcases x with ⟨q,k⟩; rcases y with ⟨r,l⟩
  obtain rfl : q = r := Subtype.ext h
  exact congrArg (Sigma.mk q) (Subtype.ext g)

private theorem den_rat {v : ℚ} {d : ℕ} (a : ℤ) (h : v = (a:ℚ)/d) : v.den ∣ d := by
  have e : v = Rat.divInt a d := by rw [Rat.divInt_eq_div]; push_cast; exact h
  rw [e]; exact_mod_cast (Rat.den_dvd a d)

private theorem den_sum₂ (x y : ℚ) : (x+y).den ∣ x.den*y.den := by
  apply den_rat (x.num*y.den+y.num*x.den)
  have hx := Rat.num_div_den x; have hy := Rat.num_div_den y
  have ha : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have hb : (0:ℚ) < y.den := by exact_mod_cast y.den_pos
  push_cast
  calc
    _ = x.num / (x.den:ℚ) + y.num / (y.den:ℚ) := by rw [hx,hy]
    _ = _ := by field_simp

private theorem den_diff (x y : ℚ) : (x-y).den ∣ x.den*y.den := by
  rw [sub_eq_add_neg]; simpa using den_sum₂ x (-y)

private theorem den_sum {I : Type} (s : Finset I) (f : I → ℚ) :
    (∑ i ∈ s, f i).den ∣ ∏ i ∈ s, (f i).den := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]; exact (den_sum₂ _ _).trans (mul_dvd_mul_left _ ih)

private theorem den_freq (x : Freq Q) : (freq x).den ∣ primeOf x := by
  exact den_rat x.2.val (by simp [freq,primeOf])

private theorem den_delta (x : Loc t h → Freq Q) : (delta x).den ∣ ∏ i, primeOf (x i) := by
  unfold delta Int.fract
  refine (den_diff _ _).trans ?_
  simp only [Rat.den_intCast,mul_one]
  exact (den_sum _ _).trans (prod_dvd_prod_of_dvd _ _ fun i _ => den_freq (x i))

private theorem prime_factor {I : Type} {p : ℕ} (hp : p.Prime) (s : Finset I) (f : I → ℕ)
    (hd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty] at hd; exact (hp.not_dvd_one hd).elim
  | @insert i s hi ih =>
    rw [prod_insert hi,hp.dvd_mul] at hd
    rcases hd with hd|hd
    · exact ⟨i,mem_insert_self ..,hd⟩
    · obtain ⟨j,hj,he⟩ := ih hd; exact ⟨j,mem_insert_of_mem hj,he⟩

theorem delta_den (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) (ho : ∀ q ∈ Q, Odd q)
    (x : Loc t h → Freq Q) : Odd (delta x).den ∧ (delta x).den ≤ P^(4*t*h) := by
  constructor
  · rw [← Nat.not_even_iff_odd,Nat.even_iff]
    intro hd
    obtain ⟨i,_,hi⟩ := prime_factor Nat.prime_two _ _ ((Nat.dvd_of_mod_eq_zero hd).trans (den_delta x))
    exact (Nat.not_even_iff_odd.mpr (ho _ (x i).1.property)) (even_iff_two_dvd.mpr hi)
  · have lo (i) : 0 < primeOf (x i) := (hp _ (x i).1.property).1.pos
    refine (Nat.le_of_dvd (prod_pos (fun i _ => lo i)) (den_delta x)).trans ?_
    refine (prod_le_prod (fun i _ => (hp _ (x i).1.property).2)).trans_eq ?_
    rw [prod_const,card_univ,card_loc]

private theorem unit_den {v : ℚ} (h : v.den = 1) (h₁ : -1 < v) (h₂ : v < 1) : v = 0 := by
  have e := (Rat.den_eq_one_iff _).mp h
  rw [← e] at h₁ h₂ ⊢
  have h₃ : -1 < v.num := by exact_mod_cast h₁
  have h₄ : v.num < 1 := by exact_mod_cast h₂
  exact_mod_cast (show v.num = 0 by omega)

theorem prescribed_prime (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) {v : ℚ} (hv : v ≠ 0)
    (x : Loc t h → Freq Q) (hx : delta x = v) :
    ∃ q : ℕ, ∀ y : Loc t h → Freq Q, delta y = v → ∃ i, primeOf (y i) = q := by
  have h : v.den ≠ 1 := by
    intro e; apply hv; apply unit_den e <;> rw [← hx];
    · exact lt_of_lt_of_le (by norm_num) (Int.fract_nonneg _)
    · exact Int.fract_lt_one _
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
  refine ⟨q,fun y hy => ?_⟩
  obtain ⟨i,_,hi⟩ := prime_factor hq _ _ (hd.trans (hy ▸ den_delta y : v.den ∣ ∏ i, primeOf (y i)))
  exact ⟨i,((Nat.prime_dvd_prime_iff_eq hq (hp _ (y i).1.property).1).mp hi).symm⟩

/-- Local cancellation at a prime works equally for one assignment or
the difference of two assignments in the same fractional fiber. -/
private theorem isolated {I : Type} [Fintype I] (u : I) (f : I → ℚ) {p : ℕ}
    (hp : p.Prime) (hu : (f u).den ∣ p) (hm : ∀ i, i ≠ u → ¬ p ∣ (f i).den)
    (hz : ∃ z : ℤ, ∑ i, f i = z) (hl : -1 < f u) (hh : f u < 1) : f u = 0 := by
  apply unit_den _ hl hh
  rcases (Nat.dvd_prime hp).mp hu with ho | ho
  · exact ho
  exfalso
  obtain ⟨z,hz⟩ := hz
  let s := univ.erase u
  have he : f u = (z:ℚ) - ∑ i ∈ s, f i := by
    rw [← hz,eq_sub_iff_add_eq]; exact add_sum_erase _ _ (mem_univ _)
  have hd := den_diff (z:ℚ) (∑ i ∈ s, f i)
  rw [← he,ho,Rat.den_intCast,one_mul] at hd
  obtain ⟨i,hi,h⟩ := prime_factor hp s _ (hd.trans (den_sum s f))
  exact hm i (mem_erase.mp hi).1 h

private theorem freq_range (x : Freq Q) : 0 < freq x ∧ freq x < 1 := by
  obtain ⟨ha,hb⟩ := x.2.property
  have h : 0 < x.1.val := ha.trans hb
  unfold freq; exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hb)⟩

theorem no_singleton (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) {x : Loc t h → Freq Q}
    (hx : delta x = 0) (u : Loc t h) : ∃ i, i ≠ u ∧ primeOf (x i) = primeOf (x u) := by
  by_contra! hm
  have hq := (hp _ (x u).1.property).1
  have hf := freq_range (x u)
  apply hf.1.ne'
  refine isolated u (fun i => freq (x i)) hq (den_freq _) ?_ ?_ (by linarith) hf.2
  · intro i hi hd
    exact hm i hi ((Nat.prime_dvd_prime_iff_eq hq (hp _ (x i).1.property).1).mp
      (hd.trans (den_freq _))).symm
  · unfold delta Int.fract at hx; exact ⟨_,sub_eq_zero.mp hx⟩

theorem solve_pivot (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) {x y : Loc t h → Freq Q}
    (hxy : delta x = delta y) (he : ∀ i, primeOf (x i) = primeOf (y i)) (u : Loc t h)
    (h : ∀ i, i ≠ u → primeOf (x i) = primeOf (x u) → x i = y i) : x u = y u := by
  have hq := (hp _ (x u).1.property).1
  have hf := freq_range (x u); have hg := freq_range (y u)
  have e : freq (x u) - freq (y u) = 0 := by
    refine isolated u (fun i => freq (x i) - freq (y i)) hq ?_ ?_ ?_ (by linarith) (by linarith)
    · apply den_rat ((numOf (x u):ℤ)-numOf (y u))
      change (numOf (x u):ℚ)/primeOf (x u) - (numOf (y u):ℚ)/primeOf (y u) = _
      push_cast; rw [← he u,sub_div]
    · intro i hi hd
      by_cases e : primeOf (x i) = primeOf (x u)
      · rw [h i hi e,sub_self] at hd; exact hq.not_dvd_one (by simpa using hd)
      have hh := (den_diff (freq (x i)) (freq (y i))).trans (mul_dvd_mul (den_freq _) (den_freq _))
      rw [← he i] at hh
      have hn := (hq.dvd_mul.mp (hd.trans hh)).elim id id
      exact e ((Nat.prime_dvd_prime_iff_eq hq (hp _ (x i).1.property).1).mp hn).symm
    · rw [sum_sub_distrib]; exact Int.fract_eq_fract.mp hxy
  apply freq_ext (he u)
  have hq' : (primeOf (x u):ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have eq := sub_eq_zero.mp e
  change (numOf (x u):ℚ)/primeOf (x u) = (numOf (y u):ℚ)/primeOf (y u) at eq
  rw [← he u] at eq
  exact_mod_cast (div_left_inj' hq').mp eq

#print axioms delta_den
#print axioms no_singleton
#print axioms solve_pivot
end GrowingBudget.FreqModel
