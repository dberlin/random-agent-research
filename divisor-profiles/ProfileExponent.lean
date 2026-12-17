module
public import ProfileBounds
public import PrimeIntervals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section
namespace DivisorProfiles
open Filter Real Finset GrowingBudget
open scoped Classical
noncomputable section
variable {m : ℕ}

def profileNumber (S : Finset (Fin m)) (f : Input m → Bool) :=
  (restrictions univ (merge S) f).card

/-- Each row of the smaller block is a restriction of a row of the larger. -/
theorem enlarge {S T : Finset (Fin m)} (sub : S ⊆ T) (f : Input m → Bool) :
    profileNumber S f ≤ profileNumber T f * 2^T.card := by
  let v (a : Bits T) (x : Bits S) : Bits T := fun i => if h : i.val ∈ S then x ⟨i.val,h⟩ else a i
  let r := restrictions univ (merge T) f
  have h : restrictions univ (merge S) f ⊆ (r ×ˢ (univ : Finset (Bits T))).image
      (fun p => fun x => p.1 (v p.2 x)) := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    let a : Bits T := fun i => if h : i.val ∈ Sᶜ then u ⟨i.val,h⟩ else false
    let b : Bits Tᶜ := fun i => u ⟨i.val,mem_compl.mpr fun h => mem_compl.mp i.property (sub h)⟩
    refine mem_image.mpr ⟨(_,a),mem_product.mpr ⟨mem_image_of_mem _ (mem_univ b),mem_univ a⟩,?_⟩
    funext x
    apply congrArg f; funext i
    by_cases hs : i ∈ S
    · simp [merge,box,v,hs,sub hs]
    · by_cases ht : i ∈ T <;> simp [merge,box,v,a,b,hs,ht]
  simpa only [card_product,card_univ,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    profileNumber,r] using (card_le_card h).trans card_image_le

theorem scale {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*logb 2 x ≤ x^a := by
  have l2 : 0 < log 2 := by positivity
  have c : 0 < |C|+1 := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound (show 0 < log 2 / (|C|+1) by positivity),
    eventually_ge_atTop 1] with x hx ho
  have px : 0 < x := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg ho),abs_of_nonneg (rpow_nonneg px.le a)] at hx
  rw [logb,← mul_div_assoc,div_le_iff₀ l2]
  rw [div_mul_eq_mul_div,le_div_iff₀ c] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right (le_abs_self C) (log_nonneg ho),log_nonneg ho]

private theorem band {Q : ℝ} {d : ℕ} (hQ : 1000 ≤ Q) (low : Q ≤ (2:ℝ)^d) (hi : (2:ℝ)^d ≤ 2*Q)
    (h : ⌊Q/120⌋₊ ≤ 2*d*(intervalPrimes ⌊Q/120⌋₊).card) :
    ∃ P : Finset ℕ, 2^d ≤ 960*d*P.card ∧ ∀ p ∈ P,
      (p.Prime ∧ Odd p ∧ 2^(d-2) ≤ p ∧ p ≤ 2^d) ∧ Q/2 ≤ p ∧ (p:ℝ) ≤ Q := by
  let t := ⌊Q/120⌋₊
  have tl : Q/120 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have tu : (t:ℝ) ≤ Q/120 := Nat.floor_le (by linarith)
  refine ⟨intervalPrimes t,?_,fun p hp => ?_⟩
  · have v : (2:ℝ)^d ≤ 480*t := by linarith
    exact (show 2^d ≤ 480*t by exact_mod_cast v).trans
      ((Nat.mul_le_mul_left 480 h).trans_eq (by unfold t; ring))
  · have pp := (mem_filter.mp hp).2
    have he := mem_Ioc.mp (mem_filter.mp hp).1
    have a : 90*(t:ℝ) < p := by exact_mod_cast he.1
    have b : (p:ℝ) ≤ 120*t := by exact_mod_cast he.2
    have e : 2 ≤ d := le_of_not_gt fun lt => by
      have : (2:ℝ)^d ≤ 2^2 := pow_le_pow_right₀ (by norm_num) lt.le
      linarith
    have pow : (2:ℝ)^(d-2)*2^2 = 2^d := by rw [← pow_add,Nat.sub_add_cancel e]
    exact ⟨⟨pp,pp.odd_of_ne_two (by intro e; rw [e] at a; norm_num at a; linarith),
      by exact_mod_cast (show (2:ℝ)^(d-2) ≤ p by linarith),
      by exact_mod_cast (show (p:ℝ) ≤ 2^d by linarith)⟩,by linarith,by linarith⟩

private theorem budget {P d b e t : ℕ} (hd : 0 < d) (dp : 2^d ≤ 960*d*P)
    (hr : 30720*d*2^b ≤ 2^e) (ht : 1920*d*t ≤ 2^d) :
    2^d * 16 * 2^b + t * 2^e ≤ P * 2^e := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1920*d)
  calc
    _ = 2^d * (30720*d*2^b) + (1920*d*t)*2^e := by ring
    _ ≤ 2^d * 2^e + 2^d*2^e := Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_right _ ht)
    _ ≤ _ := (Nat.add_le_add (Nat.mul_le_mul_right _ dp) (Nat.mul_le_mul_right _ dp)).trans_eq (by ring)

private theorem chargeExponent {n d b e t k R : ℕ} {D δ l : ℝ}
    (hd : 5 ≤ D) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hlo : 4 ≤ δ*l)
    (hl : 4 ≤ l) (hn : (5*D+20)*l ≤ δ*n)
    (d0 : D*l ≤ d) (d1 : (d:ℝ) < D*l+1)
    (b1 : (b:ℝ) < (2+δ)*l+1) (e1 : (e:ℝ) < (2+2*δ)*l+1)
    (k1 : (k:ℝ) < (2*D+1)*l+1) (ht : d*t ≤ n) (ht' : n < (t+1)*d)
    (h : 2^n ≤ 2^(n-(d-2-e)*t) * (R*2^k) * 2^(2*d) * 2^b * 2) :
    (2:ℝ)^((1-2/D-2*δ)*n) ≤ R := by
  have dl : 0 ≤ l := by linarith
  have dm : 0 ≤ D := by linarith
  have de : e+2 ≤ d := by
    have : (e:ℝ)+2 ≤ d := by nlinarith
    exact_mod_cast this
  have rem : (d-2-e)*t ≤ n := (Nat.mul_le_mul_right _ (by omega : d-2-e ≤ d)).trans ht
  have net : (d-2-e)*t ≤ Nat.log 2 R + k + 2*d + b + 1 := by
    have up := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
    have hh := h.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right up (by positivity)) (by positivity)) (by positivity))
      (by positivity)) (by decide))
    rw [← pow_add,← pow_add,← pow_add,← pow_add,← pow_succ] at hh
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
    omega
  have er : (e:ℝ)+2 ≤ (2/D+δ)*d := by
    have pos : 0 ≤ 2/D+δ := by positivity
    have eq : (2/D+δ)*(D*l) = 2*l + δ*l*D := by field_simp
    apply le_trans _ (mul_le_mul_of_nonneg_left d0 pos)
    rw [eq]; nlinarith
  have tt : (d:ℝ)*t ≤ n := by exact_mod_cast ht
  have tt' : (n:ℝ) < ((t:ℝ)+1)*d := by exact_mod_cast ht'
  have nt : ((d:ℝ)-2-e)*t ≤ (Nat.log 2 R:ℝ)+k+2*d+b+1 := by
    have a : ((↑(d-2-e:ℕ)):ℝ)*t ≤ (Nat.log 2 R:ℝ)+k+2*d+b+1 := by exact_mod_cast net
    simpa only [Nat.cast_sub (show e ≤ d-2 by omega),Nat.cast_sub (show 2 ≤ d by omega),Nat.cast_ofNat] using a
  have cost : ((e:ℝ)+2)*t ≤ (2/D+δ)*n := (mul_le_mul_of_nonneg_right er (Nat.cast_nonneg t)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left tt (show 0 ≤ 2/D+δ by positivity))
  have goal : (1-2/D-2*δ)*n ≤ (Nat.log 2 R:ℝ) := by
    linarith only [nt,cost,tt',d1,k1,b1,hn,mul_le_mul_of_nonneg_right hδ' dl,hl]
  have le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) goal
  rw [Real.rpow_natCast] at le
  exact le.trans (by exact_mod_cast Nat.pow_log_le_self 2 (show R ≠ 0 by intro e; simp [e] at h))

/-- The `o(1)` in the profile count: an arbitrarily small fixed loss in
the coefficient is valid eventually, uniformly over all blocks and tests. -/
theorem sharp_profiles {D c ε : ℝ} (hd : 5 ≤ D) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ f : Input m → Bool,
      c*2^((m+1):ℕ) ≤ ((m:ℝ)+1)^2 * (accepted f).card →
      (∀ x, f x = true → ∀ p : ℕ, p.Prime → ((m:ℝ)+1)^D/2 ≤ p → (p:ℝ) ≤ ((m:ℝ)+1)^D → ¬p ∣ value x) →
      ∀ j k : ℕ, k = ⌈(2*D+1)*logb 2 ((m:ℝ)+1)⌉₊ → j+k ≤ m →
      (2:ℝ)^((1-2/D-ε)*((m:ℝ)+1)) ≤ profileNumber (block m j k) f := by
  let δ := min (1/4) (ε/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd' : 0 < D := by linarith
  have hδ' : δ ≤ 1/4 := min_le_left _ _
  have lim : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have qlim := (tendsto_rpow_atTop hd').comp lim
  have plim := (tendsto_rpow_atTop hδ).comp lim
  have llim := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp lim
  obtain ⟨T,hT⟩ := eventually_atTop.1 interval_density
  filter_upwards [qlim.eventually (eventually_ge_atTop (120*(T:ℝ))),qlim.eventually (eventually_ge_atTop 1000),
    plim.eventually (eventually_ge_atTop (1/c)),llim.eventually (eventually_ge_atTop 4),
    llim.eventually (eventually_ge_atTop (4/δ)),lim.eventually (scale hδ (61440*(D+1))),
    lim.eventually (scale (by norm_num : (0:ℝ) < 1) ((5*D+20)/δ)),lim.eventually (eventually_ge_atTop 2000)]
    with m hT' hQ hC hl hlo scaler scale1 hn f mass avoid j k eq hj
  let x := (m:ℝ)+1
  let l := logb 2 x
  let Q := x^D
  let d := ⌈D*l⌉₊
  let b := ⌈(2+δ)*l⌉₊
  let e := ⌈(2+2*δ)*l⌉₊
  let t := (m+1)/d
  change 4 ≤ l at hl
  change 4/δ ≤ l at hlo
  change 2000 ≤ x at hn
  change 1000 ≤ Q at hQ
  change 120*(T:ℝ) ≤ Q at hT'
  change 1/c ≤ x^δ at hC
  change 61440*(D+1)*l ≤ x^δ at scaler
  change (5*D+20)/δ*l ≤ x^(1:ℝ) at scale1
  rw [rpow_one,div_mul_eq_mul_div,div_le_iff₀ hδ,mul_comm x] at scale1
  have xl : 0 < x := by linarith
  have lp : 0 < l := by linarith
  have ceil (a : ℝ) (ha : 0 ≤ a) : a ≤ (⌈a⌉₊:ℝ) ∧ (⌈a⌉₊:ℝ) < a + 1 := ⟨Nat.le_ceil _,Nat.ceil_lt_add_one ha⟩
  obtain ⟨d0,d1⟩ := ceil (D*l) (by positivity)
  obtain ⟨b0,b1⟩ := ceil ((2+δ)*l) (by positivity)
  obtain ⟨_,e1⟩ := ceil ((2+2*δ)*l) (by positivity)
  obtain ⟨k0,k1⟩ := ceil ((2*D+1)*l) (by positivity)
  change k = ⌈(2*D+1)*l⌉₊ at eq
  rw [← eq] at k0 k1
  have kd : 2*d ≤ k := by exact_mod_cast (show 2*(d:ℝ) ≤ k by unfold d; linarith)
  have dp : 0 < d := by exact_mod_cast (show 0 < (d:ℝ) by unfold d; nlinarith)
  have de : e ≤ d-2 := by
    have : (e:ℝ)+2 ≤ d := by unfold e d; nlinarith
    have : e+2 ≤ d := by exact_mod_cast this
    omega
  have exp (a : ℝ) : (2:ℝ)^(a*l) = x^a := by
    rw [mul_comm,rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1; exact Real.rpow_logb (by norm_num) (by norm_num) xl
  have pw (a : ℝ) (ha : 0 ≤ a) : x^a ≤ (2:ℝ)^⌈a*l⌉₊ ∧ (2:ℝ)^⌈a*l⌉₊ ≤ 2*x^a := by
    rw [← exp,← rpow_natCast,mul_comm (2:ℝ) _,← rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    have hh := ceil (a*l) (mul_nonneg ha lp.le)
    exact ⟨rpow_le_rpow_of_exponent_le (by norm_num) hh.1,
      rpow_le_rpow_of_exponent_le (by norm_num) hh.2.le⟩
  obtain ⟨low,high⟩ := pw D hd'.le
  have tq : 120*⌊Q/120⌋₊ ≤ 2^d := by
    have v : (120:ℝ)*⌊Q/120⌋₊ ≤ (2:ℝ)^d := by
      change Q ≤ (2:ℝ)^d at low
      linarith [Nat.floor_le (by positivity : 0 ≤ Q/120)]
    exact_mod_cast v
  obtain ⟨P,hP,hp⟩ := band hQ low high
    (hT _ (Nat.le_floor ((le_div_iff₀ (by norm_num)).mpr (by linarith))) _ tq)
  have ht := Nat.mul_div_le (m+1) d
  have ht' : m+1 < (t+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self t)
  have enough : 1920*d*t ≤ 2^d := by
    have hx : x^2 ≤ Q := by rw [← Real.rpow_two]; exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    have xx : (1920:ℝ)*((m:ℝ)+1) ≤ (2:ℝ)^d := by
      change Q ≤ (2:ℝ)^d at low
      change 1920*x ≤ _; nlinarith
    exact_mod_cast xx
  have hr : 30720*d*2^b ≤ 2^e := by
    have u : 61440*(d:ℝ) ≤ x^δ := by unfold d; linarith
    have v : (30720:ℝ)*d*2^b ≤ 2^e := by
      apply le_trans _ (pw (2+2*δ) (by positivity)).1
      rw [show 2+2*δ = δ+(2+δ) by ring,rpow_add xl]
      refine le_trans (mul_le_mul_of_nonneg_left (pw (2+δ) (by positivity)).2 (by positivity)) ?_
      linarith only [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ x^(2+δ))]
    exact_mod_cast v
  have den : 2^m*2 ≤ (accepted f).card * 2^b := by
    rw [← pow_succ]
    have h : (2:ℝ)^(m+1) ≤ (accepted f).card * (2:ℝ)^b := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (pw (2+δ) (by positivity)).1 (by positivity))
      rw [rpow_add xl,rpow_two]
      have lo : 1 ≤ x^δ*c := (div_le_iff₀ hc).mp hC
      change c*2^(m+1) ≤ x^2 * (accepted f).card at mass
      linarith only [mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (2:ℝ)^(m+1)),
        mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ x^δ)]
    exact_mod_cast h
  have h := block_profiles (w := 2) (fun p i => (hp p i).1) (budget dp hP hr enough) de ht
    (j := j) (by omega) den (fun x hx p i => avoid _ hx _ (hp p i).1.1 (hp p i).2.1 (hp p i).2.2)
  have sub : block m j (2*d) ⊆ block m j k := by
    intro i hi
    have a := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,a.1,a.2.trans_le (Nat.add_le_add_left kd j)⟩
  have en := enlarge sub f
  rw [block_card hj] at en
  have lowr := h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ en)))
  have final := chargeExponent hd hδ hδ' (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hlo) hl
    (by simpa only [Nat.cast_add,Nat.cast_one] using scale1) d0 d1 b1 e1 k1 ht ht'
    (by rw [pow_succ]; exact Nat.mul_le_mul_right 2 lowr)
  push_cast at final
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right (by linarith [show δ ≤ ε/2 from min_le_right _ _] : 1-2/D-ε ≤ 1-2/D-2*δ)
      xl.le)).trans final

/-- Theorem 1, size conclusions for the same class of tests. -/
theorem sharp_sizes {D c : ℝ} (hd : 5 ≤ D) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ f : Input m → Bool,
      c*2^((m+1):ℕ) ≤ ((m:ℝ)+1)^2 * (accepted f).card →
      (∀ x, f x = true → ∀ p : ℕ, p.Prime → ((m:ℝ)+1)^D/2 ≤ p → (p:ℝ) ≤ ((m:ℝ)+1)^D → ¬p ∣ value x) →
      let k := ⌈(2*D+1)*logb 2 ((m:ℝ)+1)⌉₊
      (∀ F : Formula m, F.eval = f → (m+1)^2 ≤ 40*k*F.size) ∧
      (∀ N (P : BP m N), P.eval = f → (m+1)^2 ≤ 64*k*Nat.log 2 (m+1)*N) := by
  have lim : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [sharp_profiles hd hc (by norm_num : (0:ℝ) < 1/4),eventually_ge_atTop (2^64),
    lim.eventually (scale (by norm_num : (0:ℝ) < 1) (4*D+4)),
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp lim).eventually (eventually_ge_atTop 1)]
    with m h hm hu hl f mass avoid
  let l := logb 2 ((m:ℝ)+1)
  let k := ⌈(2*D+1)*l⌉₊
  change 1 ≤ l at hl
  change (4*D+4)*l ≤ ((m:ℝ)+1)^(1:ℝ) at hu
  rw [rpow_one] at hu
  have hk : 0 < k := Nat.ceil_pos.mpr (by nlinarith)
  have fit : 2*k ≤ m+1 := by
    have lo : (k:ℝ) < (2*D+1)*l+1 := Nat.ceil_lt_add_one (by nlinarith)
    exact_mod_cast (show 2*(k:ℝ) ≤ (m:ℝ)+1 by linarith)
  have cnt (j : ℕ) (hj : j+k ≤ m) : 2^((m+1)/4) ≤ profileNumber (block m j k) f := by
    have lo : (1:ℝ)/4 ≤ 1-2/D-1/4 := by
      have := (div_le_iff₀ (by linarith : 0 < D)).mpr (by linarith : 2 ≤ (1/2:ℝ)*D)
      linarith
    have lt : ((↑((m+1)/4:ℕ)):ℝ) ≤ (1-2/D-1/4)*((m:ℝ)+1) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right lo (by positivity))
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (m+1) 4
    have z := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) lt).trans (h f mass avoid j k rfl hj)
    rw [Real.rpow_natCast] at z
    exact_mod_cast z
  constructor
  · intro F e; exact formula_of_profiles F (hm.trans (Nat.le_succ m)) hk fit (by rw [e]; exact cnt)
  · intro N P e; exact program_of_profiles P (hm.trans (Nat.le_succ m)) hk fit (by rw [e]; exact cnt)

#print axioms sharp_sizes
#print axioms sharp_profiles
end
end DivisorProfiles
