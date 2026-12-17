module
public import PrimeIntervals
public import ProfileBounds
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles
open GrowingBudget Finset Filter
noncomputable section

private theorem products (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (h : 2 ≤ P.card) :
    P.card^2 ≤ 4 * (P.offDiag.image (fun z => z.1*z.2)).card := by
  have bound : P.offDiag.card ≤ 2 * (P.offDiag.image (fun z => z.1*z.2)).card := by
    refine card_le_mul_card_image _ _ ?_
    intro z hz
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hq,_⟩ := mem_offDiag.mp hp
    apply le_trans _ (card_le_two (a := (p,q)) (b := (q,p)))
    apply card_le_card
    rintro ⟨a,b⟩ hab
    obtain ⟨hm,e⟩ := mem_filter.mp hab
    change a*b = p*q at e
    have ha := pr a (mem_offDiag.mp hm).1
    have hd : a ∣ p*q := e ▸ dvd_mul_right a b
    rcases ha.dvd_mul.mp hd with hd | hd
    · have eq := (Nat.dvd_prime (pr p hp)).mp hd |>.resolve_left ha.ne_one
      subst a
      exact mem_insert.mpr (.inl (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos e)))
    · have eq := (Nat.dvd_prime (pr q hq)).mp hd |>.resolve_left ha.ne_one
      subst a; rw [mul_comm p q] at e
      exact mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos e))))
  rw [offDiag_card] at bound
  rw [sq]
  have := Nat.mul_le_mul_right P.card h
  omega

private theorem choose_interval {m k : ℕ} (hk : k = m/2+1) (big : 10000 ≤ 2^k) :
    ∃ t : ℕ, 2^k ≤ 200*t ∧ 120*t ≤ 2^k ∧
      (∀ p ∈ intervalPrimes t, 2^(k-1) ≤ p ∧ p < 2^k) ∧
      ∀ p ∈ intervalPrimes t, ∀ q ∈ intervalPrimes t, 2^m ≤ p*q ∧ p*q < 2^(m+1) := by
  let X := 2^k
  have eq : 2^(k-1)*2 = X := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have a : m+1=2*k ∨ m+2=2*k := by omega
  rcases a with h|h
  · let t := (X-1)/120
    have lo : 18*X ≤ 25*(90*t) := by unfold t X; omega
    have hi : 120*t < X := by unfold t X; omega
    have mem (p) (hp : p ∈ intervalPrimes t) : 18*X ≤ 25*p ∧ p < X := by
      have := mem_Ioc.mp (mem_filter.mp hp).1; omega
    refine ⟨t,by unfold t X; omega,hi.le,fun p hp => ⟨by have := mem p hp; omega,(mem p hp).2⟩,?_⟩
    intro p hp q hq
    have ex : X*X = 2^m*2 := by unfold X; rw [← pow_add,← two_mul,← h,pow_succ]
    have hu := Nat.mul_lt_mul_of_lt_of_lt (mem p hp).2 (mem q hq).2
    have l := Nat.mul_le_mul (mem p hp).1 (mem q hq).1
    rw [mul_mul_mul_comm,mul_mul_mul_comm 25,ex] at l
    rw [pow_succ]; omega
  · let t := (X+179)/180
    have lo : X ≤ 2*(90*t) := by unfold t; omega
    have hi : 10*(120*t) ≤ 7*X := by unfold t X; omega
    have mem (p) (hp : p ∈ intervalPrimes t) : X ≤ 2*p ∧ 10*p ≤ 7*X := by
      have := mem_Ioc.mp (mem_filter.mp hp).1; omega
    refine ⟨t,by unfold t X; omega,by omega,fun p hp => by have := mem p hp; unfold X at *; omega,?_⟩
    intro p hp q hq
    have ex : X*X = 2^m*4 := by unfold X; rw [← pow_add,← two_mul,← h,pow_add]; rfl
    have l := Nat.mul_le_mul (mem p hp).1 (mem q hq).1
    have u := Nat.mul_le_mul (mem p hp).2 (mem q hq).2
    rw [mul_mul_mul_comm 2,ex] at l
    rw [mul_mul_mul_comm,mul_mul_mul_comm 7,ex] at u
    rw [pow_succ]; have := Nat.two_pow_pos m; omega

/-- The allowed yes instances have *distinct* primes, each with exactly
`ceil((m+1)/2)` bits. No answer is required outside the two promises. -/
def BalancedPromise {m : ℕ} (f : Input m → Bool) : Prop :=
  (∀ x p q, Nat.Prime p → Nat.Prime q → p ≠ q →
    2^(m/2) ≤ p → p < 2^(m/2+1) → 2^(m/2) ≤ q → q < 2^(m/2+1) →
    value x = p*q → f x = true) ∧
  (∀ x p, Nat.Prime p → p ≤ (m+1)^5 → p ∣ value x → f x = false)

theorem promised_density : ∀ᶠ m : ℕ in atTop, ∀ f : Input m → Bool,
    BalancedPromise f → DenseSound f := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 interval_density
  filter_upwards [eventually_ge_atTop (400*N+20000)] with m hm f hf
  let k := m/2+1
  have hk : 20 ≤ k := by unfold k; omega
  have high := power_dominates k hk
  have sq : 1000*k ≤ 2^k := by nlinarith
  obtain ⟨t,hx,hy,range',wide⟩ := choose_interval (m := m) (k := k) rfl (by omega)
  let P := intervalPrimes t
  have le : t ≤ 2*k*P.card := hN t (by unfold k at *; omega) k hy
  have many : 2 ≤ P.card := by
    by_contra! h
    have := Nat.mul_le_mul_left (2*k) (show P.card ≤ 1 by omega); omega
  have prime (p) (hp : p ∈ P) := (mem_filter.mp hp).2
  have lower : 2^k ≤ 400*k*P.card := by rw [mul_assoc 400]; rw [mul_assoc] at le; omega
  have acc : (P.offDiag.image (fun z => z.1*z.2)).card ≤ (accepted f).card := by
    apply accepted_of_integers
    intro n hn
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
    obtain ⟨l,u⟩ := wide p a q b
    exact ⟨l,u,fun x e => hf.1 x p q (prime p a) (prime q b) c (range' p a).1 (range' p a).2
      (range' q b).1 (range' q b).2 e⟩
  refine ⟨?_,fun x ex p hp hq hd => Bool.noConfusion (ex.symm.trans (hf.2 x p hp hq hd))⟩
  calc
    2^m ≤ 2^(k*2) := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    _ = (2^k)^2 := pow_mul _ _ _
    _ ≤ (400*k*P.card)^2 := Nat.pow_le_pow_left lower _
    _ = (400*k)^2*P.card^2 := mul_pow _ _ _
    _ ≤ (400*(m+1))^2*(4*(accepted f).card) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by unfold k; omega)) _)
      ((products P prime many).trans (Nat.mul_le_mul_left _ acc))
    _ ≤ _ := by rw [mul_pow]; have := Nat.zero_le ((m+1)^2*(accepted f).card); nlinarith only [this]

theorem promised_sizes : ∀ᶠ m : ℕ in atTop,
    (∀ F : Formula m, BalancedPromise F.eval → (m+1)^2 ≤ 400 * Nat.log 2 (m+1) * F.size) ∧
    (∀ N (P : BP m N), BalancedPromise P.eval → (m+1)^2 ≤ 640 * (Nat.log 2 (m+1))^2 * N) := by
  filter_upwards [promised_density,eventually_ge_atTop (2^64)] with m h hm
  exact ⟨fun F hf => formula_lower F (by omega) (h _ hf),
    fun _ P hp => program_lower P (by omega) (h _ hp)⟩

#print axioms promised_sizes
end
end DivisorProfiles
