module
public import NarrowSignal
public import NarrowWeights

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset SieveModel
open scoped Classical

variable {m d e r M : ℕ} {X Q H L U : Finset ℕ} {c A B : ℝ}

private theorem short_const (M : ℕ) (hc : |c| ≤ B) : Short M B (fun _ => c) := by
  simpa using Short.atom Nat.one_pos (one_dvd M) (f:=fun _ => c) (fun _ _ _ => rfl)
    ((abs_nonneg _).trans hc) (fun _ => hc)

private theorem short_sub {f g : ℕ → ℝ} (hf : Short M A f) (hg : Short M B g) :
    Short M (A+B) (fun x => f x - g x) := by
  intro X k D hD hk P hp hd u C hu hc hh
  simp only [sub_mul,avg,sum_sub_distrib,sub_div,mul_sub,add_mul,mul_add]
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (hf X k D hD hk P hp hd u C hu hc hh)
    (hg X k D hD hk P hp hd u C hu hc hh))

private theorem shifted_light (hp : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2^r) (hd : periodOf U ∣ M) (z : ℕ) :
    Short M (((2:ℝ)^r)^2) (fun x => light U (x+z)) := by
  have hs : U ⊆ Icc 1 (2^r) := fun p h => mem_Icc.mpr ⟨(hp p h).1.pos,(hp p h).2⟩
  have hn : (U.card:ℝ) ≤ 2^r := by exact_mod_cast (show U.card ≤ 2^r by simpa using card_le_card hs)
  apply (Short.sum U (fun p x => hit p (x+z)) (fun _ => (2:ℝ)^r) ?_).mono
  · rw [sum_const,nsmul_eq_mul,sq]; exact mul_le_mul_of_nonneg_right hn (by positivity)
  intro p h
  apply (Short.atom (hp p h).1.pos (dvd_trans (dvd_prod_of_mem id h) hd) ((period_hit p).shift z)
    zero_le_one (fun x => by rw [abs_of_nonneg (hit_bounds ..).1];exact (hit_bounds ..).2)).mono
  rw [mul_one];exact_mod_cast (hp p h).2

/-- Charge both truncated weights and the degree-two hit polynomial before
combining shifts. The normalizing loss B occurs only once in each term. -/
theorem high_short (v : Layers m d e r X Q H L) (hc : |c| ≤ 1) (hb : 1 ≤ B)
    (hx : 1/harmonic X ≤ B) (hq : 1/harmonic Q ≤ B) (z : ℕ) :
    Short (periodOf (X ∪ Q ∪ H ∪ L)) (16*B*((2:ℝ)^r)^16)
      (fun x => high m r X Q H c (x+z) * wgt m r L (x+z)) := by
  let V := X ∪ Q ∪ H ∪ L
  let N := periodOf V
  let R := (2:ℝ)^r
  have bp : 0 ≤ B := zero_le_one.trans hb
  have rp : 1 ≤ R := one_le_pow₀ (by norm_num)
  have dr : 2^d ≤ 2^r := Nat.pow_le_pow_right (by decide) (by have := v.rd; omega)
  have subH : H ⊆ primes d := by rw [v.eqH]; exact sdiff_subset.trans sdiff_subset
  have subL : L ⊆ primes e := v.eqL.subset
  have dx : periodOf X ∣ N := prod_dvd_prod_of_subset _ _ _
    ((subset_union_left (s₁:=X) (s₂:=Q)).trans (subset_union_left.trans subset_union_left))
  have dq : periodOf Q ∣ N := prod_dvd_prod_of_subset _ _ _
    (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have dh : periodOf H ∣ N := prod_dvd_prod_of_subset _ _ _ (subset_union_right.trans subset_union_left)
  have dl : periodOf L ∣ N := prod_dvd_prod_of_subset _ _ _ subset_union_right
  have sx := shifted_light (fun p h => ⟨(v.dx p h).1,(v.dx p h).2.2.le.trans dr⟩) dx z
  have sq' := shifted_light (fun p h => ⟨(v.dq p h).1,(v.dq p h).2.2.le.trans dr⟩) dq z
  have sh := shifted_light (fun p h => ⟨(prime_set subH p h).1,(prime_set subH p h).2.trans dr⟩) dh z
  have wh := wgt_short (m:=m) (r:=r) (fun p h => (prime_set subH p h).1) dh z
  have wl := wgt_short (m:=m) (r:=r) (fun p h => (prime_set subL p h).1) dl z
  have cx : |c / harmonic X| ≤ B := by
    rw [abs_div,abs_of_pos v.xp]
    exact (div_le_div_of_nonneg_right hc v.xp.le).trans hx
  have cq : |1 / harmonic Q| ≤ B := by rw [abs_of_pos (one_div_pos.mpr v.qp)]; exact hq
  have penalty := short_sub (short_sub (short_sub (short_const N (by norm_num : |(2:ℝ)| ≤ 2)) sq') sx) sh
  have px := (short_const N cx).mul sx (by positivity)
  have pq := ((short_const N cq).mul sq' (by positivity)).mul penalty (by positivity)
  apply (((short_sub px pq).mul wh (by positivity)).mul wl (by positivity)).mono
  change (B*R^2+B*R^2*(2+R^2+R^2+R^2))*R^4*R^4 ≤ 16*B*R^16
  have h10 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rp (by decide : 10 ≤ 16)) bp
  have h12 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rp (by decide : 12 ≤ 16)) bp
  linarith only [h10,h12,show 0 ≤ B*R^16 by positivity]

#print axioms high_short
end LeastPrimeBitBounds.Narrow
