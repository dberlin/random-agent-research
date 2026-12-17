module
public import NarrowErrorCube
public import NarrowErrorScale
public import NarrowMass
public import NarrowScales
public import NarrowWeights

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset Filter GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical

variable {m d r l : ℕ} {Q X L H : Finset ℕ}

/-- The same estimate handles the low weight and the low weight multiplied
by the number of hits. Only its independent mean changes. -/
private theorem cube_bound {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hl : 10^20 ≤ log m) (hr : r ≤ m/100)
    (hq : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^r)
    (pl : ∀ p ∈ L, Nat.Prime p) (ph : ∀ p ∈ H, Nat.Prime p)
    (hql : Disjoint Q L) (hqh : Disjoint Q H) (hlh : Disjoint L H)
    (hf : Period (periodOf L) f) (nf : ∀ n, 0 ≤ f n)
    (sf : ∀ {M}, periodOf L ∣ M → Short M (((2:ℝ)^r)^6) f)
    (af : avg (periodOf L) f ≤ a * G L)
    (ag : avg (periodOf H) (wgt m r H) ≤ G H) :
    (∑ x : Input m, light Q (number x) * f (number x) * wgt m r H (number x)) ≤
      2^m * harmonic Q * ((8*a + 1/(m:ℝ)^10) * (G L * G H)) := by
  have e := light_cube (m:=m) (B:=((2:ℝ)^r)^6) (C:=((2:ℝ)^r)^4) hq pl ph hql hqh hlh
    hf (wgt_period m r H) nf (wgt_pos m r H) (by positivity) (by positivity) sf
    (fun hd => wgt_short ph hd 0)
  have gn := one_le_mul_of_one_le_of_one_le (G_ge pl) (G_ge ph)
  have gp := zero_le_one.trans (G_ge pl)
  have aq : 0 ≤ harmonic Q := sum_nonneg fun _ _ => by positivity
  have hfg := mul_le_mul af ag (show 0 ≤ avg (periodOf H) (wgt m r H) from
    div_nonneg (sum_nonneg fun _ _ => wgt_pos ..) (by positivity)) (mul_nonneg ha gp)
  have hround := (error_rounding hl hr).trans (le_mul_of_one_le_right (by positivity) gn)
  rw [mul_assoc 2,← pow_add,← pow_add,show 2+(6+4)=12 by decide] at e
  apply e.trans
  linarith only [mul_le_mul_of_nonneg_left hround aq,
    mul_le_mul_of_nonneg_left hfg (by positivity : (0:ℝ) ≤ 2^m * harmonic Q)]

set_option maxHeartbeats 600000 in
private theorem error_finite {γ : ℝ} (hg : 0 < γ) (hl : 10^20 ≤ log m)
    (hd : 2 ≤ d) (hld : l < d) (hdr : 32*d ≤ r) (hr : r ≤ m/100)
    (hs : (8*(4*((l:ℝ)/r)^2 + 1/(m:ℝ)^10) + 1/(m:ℝ)^10) * (m+3) * 68 ≤ γ*d)
    (hx : dyadic d X) (hq : dyadic d Q) :
    let L := primes l
    let H := (primes d \ (X ∪ Q)) \ L
    (∑ x : Input m, light Q (number x) * (light L (number x) * wgt m r L (number x)) *
      wgt m r H (number x)) ≤ γ * 2^m * harmonic Q * (G L * G H)^2 / (m+3:ℝ) ∧
    (∀ b : ℕ, ((D m d b Q).card:ℝ) * d ≤ 10^6 * 2^m * harmonic Q) := by
  let L := primes l
  let H := (primes d \ (X ∪ Q)) \ L
  have hxq : dyadic d (X ∪ Q) := fun p hp => (mem_union.mp hp).elim (hx p) (hq p)
  have sub : L ⊆ primes d \ (X ∪ Q) := by
    intro p hp
    obtain ⟨pp,le⟩ := prime_set (d:=l) Subset.rfl p hp
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hp).1,Nat.mem_primesLE.mpr
      ⟨le.trans (Nat.pow_le_pow_right (by decide) hld.le),pp⟩⟩,
      fun h => (hxq p h).2.1.not_ge (le.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩
  have subL : L ⊆ primes d := sub.trans sdiff_subset
  have subH : H ⊆ primes d := sdiff_subset.trans sdiff_subset
  have hql : Disjoint Q L := disjoint_left.mpr fun _ q h =>
    (mem_sdiff.mp (sub h)).2 (mem_union_right _ q)
  have hqh : Disjoint Q H := disjoint_left.mpr fun _ q h =>
    (Finset.mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_union_right _ q)
  have hlh : Disjoint L H := disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h
  have dG : (d:ℝ) ≤ 68 * (G L * G H) := by
    rw [← G_union hlh,show L ∪ H = primes d \ (X ∪ Q) from union_sdiff_of_subset sub]
    exact (G_bounds_explicit hd hxq).1
  have pl (p) (h : p ∈ L) := (prime_set subL p h).1
  have ph (p) (h : p ∈ H) := (prime_set subH p h).1
  have bd := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ r)
  have pq (p) (h : p ∈ Q) := And.intro (hq p h).1 ((hq p h).2.2.le.trans bd)
  obtain ⟨_,al,ae,rl⟩ := wgt_bounds hl (Subset.rfl : L ⊆ primes l) (by omega : 0 < r)
    (by omega) (by omega)
  obtain ⟨_,ah,_,rh⟩ := wgt_bounds hl subH (by omega : 0 < r) hdr (by omega)
  have gp : 0 < G L * G H := zero_lt_one.trans_le
    (one_le_mul_of_one_le_of_one_le (G_ge pl) (G_ge ph))
  have aq : 0 ≤ harmonic Q := sum_nonneg fun _ _ => by positivity
  have sf {M} (h : periodOf L ∣ M) : Short M (((2:ℝ)^r)^6)
      (fun n => light L n * wgt m r L n) := by
    have s := light_short (fun p hp => ⟨pl p hp,(prime_set subL p hp).2.trans bd⟩) h
    exact (s.mul (wgt_short pl h 0) (by positivity)).mono (by rw [← pow_add])
  constructor
  · have e := cube_bound (f:=fun n => light L n * wgt m r L n)
      (a:=4*((l:ℝ)/r)^2 + 1/(m:ℝ)^10) (by positivity) hl hr pq pl ph hql hqh hlh
      (fun _ _ h => congrArg₂ (· * ·) (light_period L h) (wgt_period m r L h))
      (fun n => mul_nonneg (light_pos ..) (wgt_pos ..)) sf ae ah
    apply e.trans
    rw [le_div_iff₀ (by positivity)]
    have h := hs.trans (mul_le_mul_of_nonneg_left dG hg.le)
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^m * harmonic Q * (G L * G H))]
  · intro b
    have s {M} (h : periodOf L ∣ M) : Short M (((2:ℝ)^r)^6) (wgt m r L) :=
      (wgt_short pl h 0).mono (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide))
    have e := cube_bound (a:=1) zero_le_one hl hr pq pl ph hql hqh hlh (wgt_period m r L)
      (wgt_pos m r L) s (by rwa [one_mul]) ah
    have he := (D_le_cube (b:=b) hq subL subH hql hqh (wgt_pos m r L) (wgt_pos m r H)
      (fun n h => (rl n h).1) (fun n h => (rh n h).1)).trans e
    have eps : 1/(m:ℝ)^10 ≤ 1 := div_le_one_of_le₀
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))) (by positivity)
    have h : (8*1 + 1/(m:ℝ)^10) * d ≤ 10^6 / 16 * (G L * G H) := by
      linarith only [gp,dG,mul_le_mul_of_nonneg_right eps (Nat.cast_nonneg (α:=ℝ) d)]
    apply le_of_mul_le_mul_right _ (pow_pos gp 2)
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^m * harmonic Q * (G L * G H))]

theorem low_error (γ : ℝ) (hg : 0 < γ) : ∀ᶠ A : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ k : ℕ, 8 ≤ k → Large A m k →
    let d := bits A m k
    let r := depth A m k
    let L := primes (low A m k)
    ∀ (X Q : Finset ℕ), dyadic d X → dyadic d Q → Disjoint X Q →
    let H := (primes d \ (X ∪ Q)) \ L
    (∑ x : Input m, light Q (number x) * (light L (number x) * wgt m r L (number x)) *
      wgt m r H (number x)) ≤ γ * 2^m * harmonic Q * (G L * G H)^2 / (m+3:ℝ) ∧
    (∀ b : ℕ, ((D m d b Q).card:ℝ) * d ≤ 10^6 * 2^m * harmonic Q) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 100,ht.eventually (eventually_ge_atTop (10^12/γ))] with A ha hγ
  have hγ' : 10^12 ≤ γ * A := by rw [mul_comm]; exact (div_le_iff₀ hg).mp hγ
  filter_upwards [(tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (10^20))] with m hl
  change 10^20 ≤ log m at hl
  intro k hk hm
  obtain ⟨hlo,_,hr,hn⟩ := scale_bounds ha hk hm hl
  have hpos : 0 < low A m k := by exact_mod_cast (show (0:ℝ) < low A m k by linarith)
  obtain ⟨hd,hld,hdr,hs⟩ := error_scale hg ha hk hγ' hpos hr (moments_bounds (by omega : 64 ≤ A) hk).2 hn
  exact fun _ _ hx hq _ => error_finite hg hl hd hld hdr hr hs hx hq

#print axioms low_error
end LeastPrimeBitBounds.Narrow
