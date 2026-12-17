import TCPrimes

noncomputable section
namespace TapeCrossings
open Finset Filter
open scoped Classical

def width (n : ℕ) := (n+1)/2

def factor (m p : ℕ) := Nat.Prime p ∧ 2^(m-1) ≤ p ∧ p < 2^m

/-- Distinct products, not a multiset of pairs. -/
def promise (n : ℕ) := (Ico (2^(n-1)) (2^n)).filter fun N =>
  ∃ p q, N = p*q ∧ p ≠ q ∧ factor (width n) p ∧ factor (width n) q

theorem width_lim : Tendsto width atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2*b)] with n hn
  unfold width; omega

private theorem distinct_count (n : ℕ) (s : Finset ℕ) (hs : 2 ≤ s.card)
    (hf : ∀ p ∈ s, factor (width n) p)
    (hr : ∀ p ∈ s, ∀ q ∈ s, p*q ∈ Ico (2^(n-1)) (2^n)) :
    s.card^2 ≤ 4*(promise n).card := by
  let pairs := (s ×ˢ s).filter fun a => a.1 ≠ a.2
  let tag (a : ℕ × ℕ) := (a.1*a.2, decide (a.1 < a.2))
  have h : pairs.card ≤ ((promise n) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn tag
    · rintro ⟨p,q⟩ h
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hr p hp q hq,
        p,q,rfl,(mem_filter.mp h).2,hf p hp,hf q hq⟩,mem_univ _⟩
    · rintro ⟨p,q⟩ h ⟨a,b⟩ h' he
      simp only [pairs,mem_coe,mem_filter,mem_product] at h h'
      simp only [tag,Prod.mk.injEq,decide_eq_decide] at he
      have hp := (hf p h.1.1).1
      have ha := (hf a h'.1.1).1
      have hb := (hf b h'.1.2).1
      have hd : p ∣ a*b := he.1 ▸ dvd_mul_right p q
      rcases hp.dvd_mul.mp hd with e|e
      · have ep := (ha.eq_one_or_self_of_dvd p e).resolve_left hp.ne_one
        subst a
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he.1)
      · have ep := (hb.eq_one_or_self_of_dvd p e).resolve_left hp.ne_one
        subst b
        have := Nat.eq_of_mul_eq_mul_left hp.pos (he.1.trans (mul_comm a p))
        omega
  have decomp : (s ×ˢ s).card ≤ pairs.card + s.card := by
    have sub : s ×ˢ s ⊆ pairs ∪ s.image (fun p => (p,p)) := by
      rintro ⟨p,q⟩ hh
      by_cases he : p = q
      · subst q; exact mem_union_right _ (mem_image.mpr ⟨p,(mem_product.mp hh).1,rfl⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,he⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  simp only [card_product,card_univ,Fintype.card_bool] at h decomp
  nlinarith

private theorem choose_bin (n m : ℕ) (hw : width n = m) (hm : 20 ≤ m) :
    ∃ t : ℕ, 2^m ≤ 200*t ∧ 120*t < 2^m ∧
    (∀ p ∈ intervalPrimes t, factor m p) ∧
    (∀ p ∈ intervalPrimes t, ∀ q ∈ intervalPrimes t, p*q ∈ Ico (2^(n-1)) (2^n)) := by
  unfold width at hw
  have big : 1048576 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (n := 2) (i := 20) (by decide) hm
  have h₁ : 2^(m-1)*2 = (2:ℕ)^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have h₂ : 2^(n-1)*2 = (2:ℕ)^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  let t := if n = 2*m then (2^m-1)/120 else 2^m/180 + 1
  have hb : 2^m ≤ 200*t ∧ 120*t < 2^m ∧ 2^(m-1) ≤ 90*t := by
    unfold t; split <;> omega
  refine ⟨t,hb.1,hb.2.1,?_,?_⟩
  · intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp h
    exact ⟨hp,by omega,by omega⟩
  intro p hp q hq
  obtain ⟨lp,up⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  obtain ⟨lq,uq⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  rw [mem_Ico]
  by_cases he : n = 2*m
  · have hpow : (2:ℕ)^m * 2^m = 2^n := by rw [← pow_add, he, two_mul]
    have ht : 3*2^m ≤ 4*90*t + 360 := by unfold t; rw [ite_eq_left he]; omega
    have lo := Nat.mul_le_mul (show 5*2^m ≤ 7*p by omega) (show 5*2^m ≤ 7*q by omega)
    have hi := Nat.mul_lt_mul_of_lt_of_lt (show p < 2^m by omega) (show q < 2^m by omega)
    constructor <;> nlinarith only [lo,hi,hpow,h₂]
  · have hpow : (2:ℕ)^m * 2^m = 2^n * 2 := by rw [← pow_add, ← pow_succ, show m+m = n+1 by omega]
    have ht : 180*t ≤ 2^m + 180 := by unfold t; rw [ite_eq_right he]; omega
    have lo := Nat.mul_le_mul (show 2^m ≤ 2*p by omega) (show 2^m ≤ 2*q by omega)
    have hi := Nat.mul_lt_mul_of_lt_of_lt (show 10*p < 7*2^m by omega) (show 10*q < 7*2^m by omega)
    constructor <;> nlinarith only [lo,hi,hpow,h₂]

/-- Equation (1), including both parities and removal of the diagonal. -/
theorem promise_density : ∀ᶠ n : ℕ in atTop,
    2^(width n) * 2^(width n) ≤ 160000 * (width n)^2 * (promise n).card := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 interval_density
  filter_upwards [width_lim.eventually (eventually_ge_atTop (200*b+20))] with n hn
  let m := width n
  change 200*b+20 ≤ m at hn
  have growth (x : ℕ) (hx : 20 ≤ x) : 400*x ≤ (2:ℕ)^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have big := growth m (by omega)
  obtain ⟨t,ht,hu,hf,hr⟩ := choose_bin n m rfl (by omega)
  have d := hb t (by omega) m hu.le
  have hcard : 2 ≤ (intervalPrimes t).card := by
    by_contra! h
    have := Nat.mul_le_mul_right m (show (intervalPrimes t).card ≤ 1 by omega)
    omega
  have count := distinct_count n _ hcard hf hr
  change 2^m * 2^m ≤ 160000*m^2*(promise n).card
  calc
    _ ≤ (200*((intervalPrimes t).card*m))^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ = 40000 * m^2 * (intervalPrimes t).card^2 := by ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left _ count).trans
      exact le_of_eq (by ring)

#print axioms promise_density
end TapeCrossings
