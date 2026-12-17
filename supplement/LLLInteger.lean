import LLLPrep

/-! Register bounds for integer arithmetic. The estimates allow arbitrary
orders of summation, and include the factors of a product even if a later
factor is zero. -/
namespace NoisyRecovery.Runtime
open Finset LLL

variable {d L m n : ℕ} {x y : ℤ}

def Mag (n : ℕ) (x : ℤ) := x.natAbs ≤ 2^n

theorem Mag.bits (h : Mag n x) : x.natAbs.size ≤ n+1 :=
  (Nat.size_le_size h).trans Nat.size_pow.le

theorem Mag.mono (h : Mag n x) (le : n ≤ m) : Mag m x :=
  le_trans h (Nat.pow_le_pow_right (by decide) le)

theorem Mag.nat {x : ℕ} (h : x ≤ 2^n) : Mag n x := by simpa [Mag]

theorem Mag.mul (hx : Mag m x) (hy : Mag n y) : Mag (m+n) (x*y) := by
  rw [Mag,Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hx hy

theorem Mag.sub (hx : Mag m x) (hy : Mag n y) : Mag (max m n+1) (x-y) := by
  apply (Int.natAbs_sub_le ..).trans
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (hx.mono (le_max_left ..)) (hy.mono (le_max_right ..))

theorem Mag.pow (h : Mag m x) {i : ℕ} (hi : i ≤ d) : Mag (m*d) (x^i) := by
  rw [Mag,Int.natAbs_pow,pow_mul]
  exact (Nat.pow_le_pow_left h i).trans (Nat.pow_le_pow_right (by positivity) hi)

theorem Mag.sum {ι : Type} (s : Finset ι) (f : ι → ℤ) (hc : s.card ≤ d)
    (hf : ∀ i ∈ s, Mag n (f i)) : Mag (d+n) (∑ i ∈ s, f i) := by
  have h := sum_le_card_nsmul s (fun i => (f i).natAbs) (2^n) hf
  rw [smul_eq_mul] at h
  unfold Mag; rw [pow_add]
  exact (Int.natAbs_sum_le _ _).trans (h.trans (Nat.mul_le_mul_right _ (hc.trans Nat.lt_two_pow_self.le)))

theorem dot_register (s : Finset (Fin d)) (a b : Vec d) (ha : ∀ i, Mag m (a i)) (hb : ∀ i, Mag n (b i)) :
    Mag (d+(m+n)) (∑ i ∈ s, a i*b i) :=
  Mag.sum _ _ (by simpa using s.card_le_univ) fun i _ => (ha i).mul (hb i)

theorem factorial_register {k : ℕ} (hn : n ≤ d) (hk : k ≤ d) : n.descFactorial k ≤ 2^(d*d) := by
  rw [pow_mul]
  exact (Nat.descFactorial_le_pow n k).trans ((Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) k).trans
    (Nat.pow_le_pow_right (by positivity) hk))

variable (u : Public)

theorem public_magnitudes : Mag (input u) u.N ∧ Mag (input u) u.R ∧ Mag (input u) u.M ∧
    Mag (input u) u.B ∧ Mag (input u) u.s ∧ Mag (input u) u.c := by
  obtain ⟨hN,hR,hM,_⟩ := input_fields u
  have hb := (Nat.sqrt_le_self u.N).trans (Nat.size_le.mp hN).le
  refine ⟨Mag.nat (Nat.size_le.mp hN).le, Mag.nat (Nat.size_le.mp hR).le, Mag.nat (Nat.size_le.mp hM).le,
    Mag.nat hb, Mag.nat (u.hw.trans hb), Mag.nat (u.c_lt.le.trans ?_)⟩
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_size_self u.N).le (Nat.lt_size_self u.R).le)
    (Nat.lt_size_self u.M).le).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold input Public.L; omega)

theorem center_mag {i} (hi : i < u.K) : Mag (input u + input u) (u.center i) := by
  have b := (public_magnitudes u).2.2.2.1
  have hn : 2*u.K + 2*i+1 ≤ u.s := by unfold Public.s; omega
  have a : u.s ≤ 2^input u := by simpa [Mag] using (public_magnitudes u).2.2.2.2.1
  simpa only [Public.center,Nat.cast_mul] using (Mag.nat (hn.trans a)).mul b

theorem shift_mag {i} (hi : i < u.K) : Mag (2*input u+1) ((u.center i:ℤ)-u.s*(u.c:ℤ)) := by
  obtain ⟨_,_,_,_,s,c⟩ := public_magnitudes u
  simpa only [max_self,two_mul] using (center_mag u hi).sub (s.mul c)

theorem offset_mag {i x} (hi : i < u.K) (hx : x ≤ 2^u.B.size + u.rank) :
    Mag (2*input u+u.rank+2) (u.offset i x) := by
  obtain ⟨_,_,_,B,s,_⟩ := public_magnitudes u
  have bx : u.B.size ≤ input u := (Nat.size_le_size (Nat.sqrt_le_self u.N)).trans (input_fields u).1
  have mx : Mag (input u + u.rank + 1) x := by
    apply Mag.nat; apply hx.trans; rw [pow_succ,mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ((s.mul mx).sub (center_mag u hi)).mono (by omega)

/-- Feed this to each prefix of the binomial formula; `j+1` consecutive
values, not a recursively recomputed difference tree. -/
def valExp (L d : ℕ) := d + (7*L*d+1 + (2*L+d+2)*d + L*d)

theorem eval_register {i x} (hi : i < u.K) (hx : x ≤ 2^u.B.size + u.rank) (s : Finset (Fin u.rank)) :
    Mag (valExp (input u) u.rank)
      (∑ j ∈ s, u.vector reducer i j * u.offset i x ^ j.val * (u.B:ℤ)^(u.rank-1-j.val)) := by
  refine Mag.sum _ _ (by simpa using s.card_le_univ) fun j _ => ?_
  have hv : Mag (7*input u*u.rank+1) (u.vector reducer i j) := by
    have h := single_le_sum (f := fun j => (u.vector reducer i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have le := length_le u
    exact h.trans ((Nat.size_le.mp (u.vector_bits reducer i)).le.trans
      (Nat.pow_le_pow_right (by decide) (by gcongr)))
  exact (hv.mul ((offset_mag u hi hx).pow j.isLt.le)).mul
    ((public_magnitudes u).2.2.2.1.pow (by omega))

theorem diff_register {i x j} (hi : i < u.K) (hx : x < 2^u.B.size) (hj : j < u.rank)
    (s : Finset ℕ) (hs : s ⊆ range (j+1)) :
    Mag (u.rank + (u.rank + valExp (input u) u.rank))
      (∑ k ∈ s, ((-1 : ℤ) ^ (j-k) * j.choose k) * u.test (u.vector reducer i) i (x+k)) := by
  have count := card_le_card hs
  rw [card_range] at count
  apply Mag.sum _ _ (count.trans hj)
  intro k hk
  have hb := mem_range.mp (hs hk)
  have h : Mag u.rank ((-1:ℤ)^(j-k)*j.choose k) := by
    simpa [Mag,Int.natAbs_mul,Int.natAbs_pow] using
      (Nat.choose_le_two_pow j k).trans (Nat.pow_le_pow_right (by decide) hj.le)
  exact h.mul (eval_register u hi (x := x+k) (by omega) univ)

end NoisyRecovery.Runtime

#print axioms NoisyRecovery.Runtime.eval_register
#print axioms NoisyRecovery.Runtime.diff_register
