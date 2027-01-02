module

public import ChartDirect
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace SphericalCovering.ChartGaussian.Moments

open MeasureTheory Finset Real Dirichlet
open scoped Classical
noncomputable section

variable {n : ℕ} {m a : ℝ}

/-- `false` is the positive cone, `true` the chamber union with exactly one
nonpositive coordinate. The two pieces of its boundary carry opposite signs. -/
def cone (n : ℕ) (j : Bool) := if j then singleCone n else positiveCone n

def Q (m a : ℝ) (x : Vec n) := m * (∑ i, x i ^ 2) + a * (∑ i, x i)^2

def F (m a : ℝ) (v : Fin n → ℕ) (x : Vec n) := monomial v x * density (Q m a) x

def raw (j : Bool) (m a : ℝ) (v : Fin n → ℕ) := ∫ x in cone n j, F m a v x

def up (v : Fin n → ℕ) (i : Fin n) := Function.update v i (v i + 1)

def down (v : Fin n → ℕ) (i : Fin n) := Function.update v i (v i - 1)

def omitAt (v : Fin (n+1) → ℕ) (i : Fin (n+1)) (k : Fin n) := v (i.succAbove k)

def derivF (m a : ℝ) (v : Fin n → ℕ) (i : Fin n) (x : Vec n) :=
  v i * F m a (down v i) x - (m * F m a (up v i) x + a * ∑ j, F m a (up v j) x)

def Decays (j : Bool) (n : ℕ) (m a : ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ x ∈ cone n j,
  c * (∑ i, x i ^ 2) ≤ Q m a x

theorem decays_of_pos (j : Bool) (n : ℕ) (hm : 0 < m) (ha : 0 ≤ a) : Decays j n m a :=
  ⟨m,hm, fun _ _ => le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))⟩

theorem decays_of_grid (g : Direct.Grid) (h : Direct.Coercive g n) (j : ℕ) (hj : j ≤ 24) :
    Decays false n (g.m j) (g.a j) := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,h j hj⟩

private theorem measurable_cone (n : ℕ) (j : Bool) : MeasurableSet (cone n j) := by
  cases j
  · exact open_positiveCone.measurableSet
  · exact measurable_singleCone

private theorem abs_monomial (v : Fin n → ℕ) (x : Vec n) :
    |monomial v x| ≤ 1 + (∑ i, x i^2)^(∑ i, v i) := by
  let s := ∑ i, x i ^ 2
  have hs : 0 ≤ s := by unfold s; positivity
  have h (i : Fin n) : |x i| ≤ max 1 s := by
    have hi : x i ^ 2 ≤ s := single_le_sum (f := fun i => x i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rcases le_total |x i| 1 with he | he
    · exact he.trans (le_max_left _ _)
    · exact (show |x i| ≤ s by nlinarith [sq_abs (x i)]).trans (le_max_right _ _)
  rw [monomial, abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_ :
    ∀ i ∈ univ, |x i ^ v i| ≤ (max 1 s)^v i)).trans ?_
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  rw [prod_pow_eq_pow_sum]
  rcases le_total 1 s with he | he
  · rw [max_eq_right he]; exact le_add_of_nonneg_left zero_le_one
  · rw [max_eq_left he, one_pow]; exact le_add_of_nonneg_right (by positivity)

variable {j : Bool}

theorem integrable (h : Decays j n m a) (v : Fin n → ℕ) :
    IntegrableOn (F m a v) (cone n j) := by
  obtain ⟨c,hc,hcQ⟩ := h
  let S := fun x : Vec n => ∑ i, x i ^ 2
  let G := fun x => c*S x
  have hG : Continuous G := by unfold G S; fun_prop
  have h₀ := density_integrable hG hc (fun _ => le_rfl)
  have h₁ := power_integrable hG hc (fun _ => le_rfl) (f := S) (by unfold S; fun_prop)
    zero_le_one (fun x => by rw [one_mul, abs_of_nonneg (show 0 ≤ S x by unfold S; positivity)])
    (∑ i, v i)
  refine (h₀.add h₁).integrableOn.mono' (Continuous.aestronglyMeasurable
    (by unfold F monomial density Q; fun_prop)) ?_
  filter_upwards [ae_restrict_mem (measurable_cone n j)] with x hx
  rw [F, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < density (Q m a) x from exp_pos _)]
  change _ ≤ density G x + S x ^ (∑ i, v i) * density G x
  rw [← one_add_mul]
  exact mul_le_mul (abs_monomial v x) (exp_le_exp.mpr (by unfold G S; linarith only [hcQ x hx]))
    (exp_pos _).le (by positivity)

theorem integrable_deriv (h : Decays j n m a) (v : Fin n → ℕ) (i : Fin n) :
    IntegrableOn (derivF m a v i) (cone n j) :=
  ((integrable h (down v i)).const_mul _).sub (((integrable h (up v i)).const_mul m).add
    ((integrable_finsetSum _ (fun k _ => integrable h (up v k))).const_mul a))

theorem integral_deriv (h : Decays j n m a) (v : Fin n → ℕ) (i : Fin n) :
    (∫ x in cone n j, derivF m a v i x) = v i * raw j m a (down v i) -
      (m * raw j m a (up v i) + a * ∑ k, raw j m a (up v k)) := by
  have hi := integrable_finsetSum univ (fun k _ => integrable h (up v k))
  have hm := (integrable h (up v i)).const_mul m
  unfold derivF raw
  have hma : IntegrableOn (fun x => m * F m a (up v i) x + a * ∑ k, F m a (up v k) x)
      (cone n j) := hm.add (hi.const_mul a)
  rw [integral_sub ((integrable h (down v i)).const_mul _) hma,
    integral_add hm (hi.const_mul a), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun k _ => integrable h (up v k))]

private theorem up_mul (m a : ℝ) (v : Fin n → ℕ) (x : Vec n) (i : Fin n) :
    F m a (up v i) x = x i * F m a v x := by
  have e (k : Fin n) : x k ^ (up v i k) = (if k = i then x i else 1) * x k ^ v k := by
    by_cases hk : k = i
    · simp [hk, up, pow_succ']
    · simp [up, hk]
  simp only [F, monomial, e, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_assoc]

private def join (i : Fin (n+1)) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm

private theorem at_i (i : Fin (n+1)) (p : ℝ × Vec n) : join i p i = p.1 := by
  simp [join, MeasurableEquiv.piFinSuccAbove_symm_apply]

private theorem at_rest (i : Fin (n+1)) (p : ℝ × Vec n) (k : Fin n) :
    join i p (i.succAbove k) = p.2 k := by
  simp [join, MeasurableEquiv.piFinSuccAbove_symm_apply]

variable (m a : ℝ) (v : Fin (n+1) → ℕ) (i : Fin (n+1))

private theorem split_F (y : Vec n) (z : ℝ) : F m a v (join i (z,y)) =
    z ^ v i * monomial (omitAt v i) y *
      exp (-(m*(z^2 + ∑ k, y k ^ 2) + a*(z + ∑ k, y k)^2)/2) := by
  unfold F monomial density Q
  rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i,
    Fin.sum_univ_succAbove (join i (z,y)) i]
  simp only [at_i, at_rest, omitAt]

private theorem hasDeriv (y : Vec n) (z : ℝ) :
    HasDerivAt (fun t => F m a v (join i (t,y))) (derivF m a v i (join i (z,y))) z := by
  let w := monomial (omitAt v i) y
  let s := ∑ k, y k
  let q := ∑ k, y k ^ 2
  have hd := (hasDerivAt_id' z)
  have h := (((hd.pow (v i)).mul_const w).mul
    ((((((hd.pow 2).add_const q).const_mul m).add (((hd.add_const s).pow 2).const_mul a)).neg.div_const 2).exp))
  simp_rw [split_F]
  convert h using 1
  unfold derivF
  simp only [up_mul, ← sum_mul]
  rw [Fin.sum_univ_succAbove (join i (z,y)) i]
  simp only [at_i, at_rest, split_F, Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
  have he : omitAt (down v i) i = omitAt v i := by
    funext k; simp [omitAt, down, i.succAbove_ne k]
  rw [he, show down v i i = v i - 1 by simp [down]]
  unfold w s q
  ring1

private theorem boundary (y : Vec n) : F m a v (join i (0,y)) =
    (if v i = 0 then F m a (omitAt v i) y else 0) := by
  rw [split_F]; split
  · next h => simp [h, F, density, Q]
  · next h => simp [zero_pow h]

private def above (j : Bool) := cone (n+1) j ∩ {x | 0 < x i}
private def below := singleCone (n+1) ∩ {x | x i ≤ 0}

private theorem above_preimage (j : Bool) :
    join i ⁻¹' above i j = Set.Ioi 0 ×ˢ cone n j := by
  ext p
  simp only [above, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, at_i,
    Set.mem_prod, Set.mem_Ioi]
  cases j
  · change (join i p ∈ positiveCone (n+1) ∧ 0 < p.1) ↔ 0 < p.1 ∧ p.2 ∈ positiveCone n
    constructor
    · exact fun h => ⟨h.2,fun k => (at_rest i p k) ▸ h.1 (i.succAbove k)⟩
    · rintro ⟨h,hp⟩
      refine ⟨fun k => ?_, h⟩
      by_cases hk : k = i
      · rwa [hk, at_i]
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      rw [at_rest]; exact hp l
  · change (join i p ∈ singleCone (n+1) ∧ 0 < p.1) ↔ 0 < p.1 ∧ p.2 ∈ singleCone n
    constructor
    · rintro ⟨⟨k,hk,hu⟩,h⟩
      have hki : k ≠ i := by rintro rfl; rw [at_i] at hk; exact h.not_ge hk
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hki
      rw [at_rest] at hk
      exact ⟨h,l,hk,fun q hq => i.succAbove_right_injective
        (hu (i.succAbove q) (by simpa only [at_rest] using hq))⟩
    · rintro ⟨h,l,hl,hu⟩
      refine ⟨⟨i.succAbove l, by simpa only [at_rest] using hl, fun k hk => ?_⟩, h⟩
      by_cases hki : k = i
      · rw [hki, at_i] at hk; exact (h.not_ge hk).elim
      obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq hki
      rw [at_rest] at hk
      rw [hu q hk]

private theorem below_preimage :
    join i ⁻¹' below i = Set.Iic 0 ×ˢ positiveCone n := by
  ext p
  simp only [below, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, at_i,
    Set.mem_prod, Set.mem_Iic]
  constructor
  · rintro ⟨⟨k,_,hu⟩,h⟩
    refine ⟨h, fun l => lt_of_not_ge fun hl => ?_⟩
    exact i.succAbove_ne l ((hu (i.succAbove l) (by simpa only [at_rest] using hl)).trans
      (hu i (by simpa only [at_i] using h)).symm)
  · rintro ⟨h,hp⟩
    refine ⟨⟨i, by simpa only [at_i] using h, fun k hk => ?_⟩,h⟩
    by_contra hki
    obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq hki
    rw [at_rest] at hk
    exact (hp q).not_ge hk

private theorem slice {S : Set (Vec (n+1))} {T : Set (Vec n)} {I : Set ℝ}
    (hS : join i ⁻¹' S = I ×ˢ T) (hF : IntegrableOn (F m a v) S)
    (hd : IntegrableOn (derivF m a v i) S) (sign : ℝ)
    (ftc : ∀ f f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) → IntegrableOn f I →
      IntegrableOn f' I → (∫ t in I, f' t) = sign * f 0) :
    (∫ x in S, derivF m a v i x) =
      sign * (if v i = 0 then (∫ y in T, F m a (omitAt v i) y) else 0) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hF' := (hm.integrableOn_comp_preimage (join i).measurableEmbedding).mpr hF
  have hd' := (hm.integrableOn_comp_preimage (join i).measurableEmbedding).mpr hd
  rw [← hm.setIntegral_preimage_emb (join i).measurableEmbedding (derivF m a v i)]
  change IntegrableOn (F m a v ∘ join i) (join i ⁻¹' S) at hF'
  change IntegrableOn (derivF m a v i ∘ join i) (join i ⁻¹' S) at hd'
  change (∫ p in join i ⁻¹' S, (derivF m a v i ∘ join i) p) = _
  rw [hS, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hd' hF'
  rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hd']
  have eq : (if v i = 0 then (∫ y in T, F m a (omitAt v i) y) else 0) =
      ∫ y in T, F m a v (join i (0,y)) := by
    by_cases hv : v i = 0 <;> simp [boundary, hv]
  rw [eq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hF'.prod_left_ae, hd'.prod_left_ae] with y hf hg
  exact ftc _ _ (hasDeriv m a v i y) hf hg

private theorem positive_part (h : Decays j (n+1) m a) :
    (∫ x in above i j, derivF m a v i x) =
      -(if v i = 0 then raw j m a (omitAt v i) else 0) := by
  rw [← neg_one_mul]
  refine slice m a v i (above_preimage i j) ((integrable h v).mono_set Set.inter_subset_left)
    ((integrable_deriv h v i).mono_set Set.inter_subset_left) (-1) ?_
  intro f f' hd hf hg
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hd t) hg hf
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hg hl, zero_sub, neg_one_mul]

private theorem negative_part (h : Decays true (n+1) m a) :
    (∫ x in below i, derivF m a v i x) =
      (if v i = 0 then raw false m a (omitAt v i) else 0) := by
  rw [← one_mul (if v i = 0 then raw false m a (omitAt v i) else 0)]
  refine slice m a v i (below_preimage i) ((integrable h v).mono_set Set.inter_subset_left)
    ((integrable_deriv h v i).mono_set Set.inter_subset_left) 1 ?_
  intro f f' hd hf hg
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (fun t _ => hd t) hg hf
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hg hl, sub_zero, one_mul]

/-- The source of the linear system in the raw moments. -/
def source (j : Bool) :=
  if v i = 0 then
    raw j m a (omitAt v i) - (if j then raw false m a (omitAt v i) else 0)
  else (v i : ℝ) * raw j m a (down v i)

theorem ibp (h : Decays j (n+1) m a) :
    m * raw j m a (up v i) + a * (∑ k, raw j m a (up v k)) = source m a v i j := by
  have hd := integral_deriv h v i
  have hp := positive_part m a v i h
  cases j
  · have he : cone (n+1) false = above i false :=
      Set.ext fun _ => ⟨fun hx => ⟨hx,hx i⟩, fun hx => hx.1⟩
    rw [he,hp] at hd
    by_cases hv : v i = 0 <;> simp [hv, source] at hd ⊢ <;> linarith
  · have he : cone (n+1) true = above i true ∪ below i := by
      ext x
      change x ∈ singleCone (n+1) ↔
        (x ∈ singleCone (n+1) ∧ 0 < x i) ∨ (x ∈ singleCone (n+1) ∧ x i ≤ 0)
      exact ⟨fun hx => (lt_or_ge 0 (x i)).imp (And.intro hx) (And.intro hx),
        fun hx => hx.elim And.left And.left⟩
    have dis : Disjoint (above i true) (below i) :=
      Set.disjoint_left.mpr fun x hx hx' =>
        (show 0 < x i from hx.2).not_ge (show x i ≤ 0 from hx'.2)
    have meas : MeasurableSet (below i) :=
      measurable_singleCone.inter (measurableSet_le (measurable_pi_apply i) measurable_const)
    have hi := integrable_deriv h v i
    rw [he, setIntegral_union dis meas (hi.mono_set Set.inter_subset_left)
      (hi.mono_set Set.inter_subset_left), hp, negative_part m a v i h] at hd
    by_cases hv : v i = 0 <;> simp [hv, source] at hd ⊢ <;> linarith

/-- Inversion works for general raised coefficients too, not just `m = 1-a`. -/
theorem recurrence (h : Decays j (n+1) m a) (hm : m ≠ 0)
    (hB : m + (n+1 : ℝ)*a ≠ 0) :
    raw j m a (up v i) =
      (source m a v i j - a * (∑ k, source m a v k j) / (m + (n+1 : ℝ)*a)) / m := by
  let S := ∑ k, raw j m a (up v k)
  have hs : (∑ k, source m a v k j) = (m + (n+1 : ℝ)*a) * S := by
    simp only [← ibp m a v _ h, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, S]
    ring1
  rw [hs, mul_left_comm a, mul_div_cancel_left₀ _ hB, eq_div_iff hm]
  unfold S
  linarith only [ibp m a v i h]

/-- The regular recurrence, including the dimension-one step. -/
theorem regular_recurrence (j : Bool) (ha : 0 ≤ a) (ha' : a < 1) :
    raw j (1-a) a (up v i) = (source (1-a) a v i j -
      a * (∑ k, source (1-a) a v k j) / (1+n*a)) / (1-a) := by
  have hm := sub_pos.mpr ha'
  rw [recurrence _ _ _ _ (decays_of_pos j _ hm ha) hm.ne' (by positivity),
    show 1-a+(n+1 : ℝ)*a = 1+n*a by ring1]

theorem grid_recurrence (g : Direct.Grid) (h : Direct.Coercive g (n+1)) (k : ℕ) (hk : k ≤ 24)
    (hm : g.m k ≠ 0) :
    raw false (g.m k) (g.a k) (up v i) =
      (source (g.m k) (g.a k) v i false - g.a k * (∑ l, source (g.m k) (g.a k) v l false) /
        (g.m k + (n+1 : ℝ)*g.a k)) / g.m k := by
  have hd := decays_of_grid g h k hk
  refine recurrence _ _ _ _ hd hm ?_
  obtain ⟨c,hc,hcQ⟩ := hd
  have he := hcQ (fun _ => 1) (fun _ => zero_lt_one)
  simp only [Q, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one] at he
  have hpos : 0 < (n+1 : ℝ) := by positivity
  exact ne_of_gt (pos_of_mul_pos_left (b := (n+1 : ℝ))
    (by linarith only [he,mul_pos hc hpos]) hpos.le)

/-- The singular rank-one knot is evaluated by disintegration in the sum of
coordinates. It requires no division by the vanishing transverse coefficient. -/
theorem rank_one (hn : 0 < n) (ha : 0 < a) (p : Fin n → ℕ) :
    raw false 0 a p = radial (n + ∑ i, p i) a * (∏ i, ((p i).factorial : ℝ)) /
      ((n - 1 + ∑ i, p i).factorial : ℝ) := by
  have h : Decays false n 0 a := by
    refine ⟨a,ha,fun x hx => ?_⟩
    rw [Q, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg (fun i _ => (hx i).le)) ha.le
  have eq (z : Vec n) (hz : total z = 1) :
      (∫ s in Set.Ioi (0 : ℝ), s ^ (n-1) * F 0 a p (s • z)) =
        radial (n + ∑ i, p i) a * monomial p z := by
    rw [radial, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have he : Q 0 a (s • z) = a*s^2 := by
      rw [Q, zero_mul, zero_add, ← total, total_smul, hz, mul_one]
    rw [F, density, he, neg_mul]
    simp only [monomial, Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib,
      prod_pow_eq_pow_sum, show n + (∑ i, p i) - 1 = n - 1 + ∑ i, p i by omega, pow_add]
    ring1
  change (∫ x in positiveCone n, F 0 a p x) = _
  rw [disintegrate hn (integrable h p), angular_congr hn eq, angular_mul]
  have hu := uniform_monomial hn p
  unfold uniform at hu
  have hu' : angular (monomial p) = (∏ i, ((p i).factorial : ℝ)) /
      ((n - 1 + ∑ i, p i).factorial : ℝ) := by
    apply mul_left_cancel₀ (show ((n-1).factorial : ℝ) ≠ 0 by positivity)
    rw [hu, mul_div_assoc]
  rw [hu', mul_div_assoc]

/-- Base masses in each dimension, including dimension zero. -/
abbrev Base := ℝ → ℝ → ℕ → Bool → ℝ

def mass : Base := fun m a n j => ∫ x in cone n j, density (Q m a) x

abbrev Family := ∀ n : ℕ, Bool → (Fin n → ℕ) → ℝ

def sourceOf (T : Family) (j : Bool) (p : Fin (n+1) → ℕ) (k : Fin (n+1)) :=
  if p k = 0 then
    T n j (omitAt p k) - (if j then T n false (omitAt p k) else 0)
  else (p k : ℝ) * T (n+1) j (down p k)

def pivot (p : Fin n → ℕ) (h : ∃ i, p i ≠ 0) : Fin n :=
  (univ.filter (fun i => p i ≠ 0)).min' (by simpa [Finset.Nonempty] using h)

theorem pivot_ne (p : Fin n → ℕ) (h : ∃ i, p i ≠ 0) : p (pivot p h) ≠ 0 :=
  (mem_filter.mp (min'_mem (univ.filter (fun i => p i ≠ 0)) _)).2

def step (base : Base) (m a : ℝ) (T : Family) : Family
  | 0, j, _ => base m a 0 j
  | n+1, j, p =>
    if h : ∃ k, p k ≠ 0 then
      let i := pivot p h
      let t := sourceOf T j (down p i)
      (t i - a * (∑ k, t k) / (m + (n+1 : ℝ)*a)) / m
    else base m a (n+1) j

def iterate (base : Base) (m a : ℝ) : ℕ → Family
  | 0 => fun n j _ => base m a n j
  | k+1 => step base m a (iterate base m a k)

def evaluate (base : Base) (m a : ℝ) (j : Bool) (p : Fin n → ℕ) :=
  iterate base m a (∑ i, p i) n j p

theorem raw_zero (n : ℕ) (j : Bool) : raw j m a (0 : Fin n → ℕ) = mass m a n j := by
  simp [raw, F, monomial, mass]

private theorem down_degree (k : Fin n) (p : Fin n → ℕ) (hk : p k ≠ 0) :
    (∑ i, down p k i) + 1 = ∑ i, p i := by
  rw [← sum_erase_add _ (down p k) (mem_univ k), ← sum_erase_add _ p (mem_univ k)]
  rw [add_assoc, show down p k k + 1 = p k by simp [down, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]]
  exact congrArg (· + p k) (sum_congr rfl fun i hi => by simp [down, (mem_erase.mp hi).1])

private theorem lower_parameter {m a : ℝ} (hm : 0 < m) (hB : 0 < m + (n+1 : ℝ)*a) :
    0 < m + n*a := by
  rcases le_total 0 a with ha | ha
  · positivity
  · linarith

theorem decays_of_pd {m a : ℝ} (hm : 0 < m) (hB : 0 < m + n*a) (j : Bool) : Decays j n m a := by
  rcases le_total 0 a with ha | ha
  · exact decays_of_pos _ _ hm ha
  refine ⟨_, hB, fun x _ => ?_⟩
  have h : (∑ i, x i)^2 ≤ n * ∑ i, x i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) x
  unfold Q; linarith only [mul_le_mul_of_nonpos_left h ha]

private theorem iterate_eq (hm : 0 < m) (d N : ℕ) (hB : 0 < m + N*a)
    (j : Bool) (p : Fin N → ℕ) (hp : (∑ i, p i) ≤ d) :
    iterate mass m a d N j p = raw j m a p := by
  induction d generalizing N j with
  | zero =>
    have h : p = 0 := funext fun i =>
      Nat.eq_zero_of_le_zero ((single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hp)
    rw [h, raw_zero]; rfl
  | succ d ih =>
    rw [iterate]
    cases N with
    | zero =>
      have h : p = 0 := funext fun i => Fin.elim0 i
      rw [h, raw_zero]; rfl
    | succ N =>
      rw [step]
      split
      · next h =>
        let k := pivot p h
        let q := down p k
        have hk : p k ≠ 0 := pivot_ne p h
        have hq : (∑ i, q i) ≤ d := Nat.le_of_succ_le_succ ((down_degree k p hk).le.trans hp)
        have he : up q k = p := by
          funext i
          by_cases hi : i = k
          · simp [hi, q, up, down, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
          · simp [hi, q, up, down]
        rw [Nat.cast_succ] at hB
        have hb := lower_parameter hm hB
        have eq (l : Fin (N+1)) : sourceOf (iterate mass m a d) j q l = source m a q l j := by
          unfold sourceOf source
          split
          · next hl =>
            have hdeg : (∑ i, omitAt q l i) ≤ d := by
              rw [Fin.sum_univ_succAbove _ l, hl, zero_add] at hq
              exact hq
            rw [ih _ hb j _ hdeg, ih _ hb false _ hdeg]
          · next hl =>
            have hdeg := (Nat.le_succ _).trans ((down_degree l q hl).le.trans hq)
            rw [ih _ (by rw [Nat.cast_succ]; exact hB) j _ hdeg]
        change (sourceOf (iterate mass m a d) j q k -
          a * (∑ l, sourceOf (iterate mass m a d) j q l) / (m+(N+1 : ℝ)*a)) / m = _
        simp only [eq]
        have hr := recurrence m a q k
          (decays_of_pd (n := N+1) hm (by rw [Nat.cast_succ]; exact hB) j) hm.ne' hB.ne'
        rw [he] at hr
        exact hr.symm
      · next h =>
        have h0 : p = 0 := funext fun i => not_not.mp fun hi => h ⟨i,hi⟩
        rw [h0, raw_zero]

theorem evaluate_eq (hm : 0 < m) (hB : 0 < m + n*a) (j : Bool) (p : Fin n → ℕ) :
    evaluate mass m a j p = raw j m a p :=
  iterate_eq m a hm _ _ hB j p le_rfl

/-- This includes the endpoint where the positive-orthant quadratic form
has rank one. -/
def positive (base : Base) (m a : ℝ) (p : Fin n → ℕ) :=
  if m = 0 then radial (n + ∑ i, p i) a * (∏ i, ((p i).factorial : ℝ)) /
      ((n - 1 + ∑ i, p i).factorial : ℝ)
  else evaluate base m a false p

theorem positive_eq (hn : 0 < n) (hm : 0 ≤ m) (hB : 0 < m + n*a) (p : Fin n → ℕ) :
    positive mass m a p = raw false m a p := by
  unfold positive
  split
  · next h =>
    rw [h, zero_add] at hB
    rw [h, rank_one _ hn (pos_of_mul_pos_right hB (Nat.cast_nonneg _)) p]
  · next h => exact evaluate_eq _ _ (lt_of_le_of_ne hm (Ne.symm h)) hB _ _

/-- Every nonsingular raised node can alternatively be evaluated at unit
diagonal. The exponent is the dimension plus the degree of the monomial. -/
theorem raw_scale (h : 0 < m+a) (j : Bool) (p : Fin n → ℕ) :
    raw j m a p = (√(m+a) ^ (n + ∑ i, p i))⁻¹ *
      raw j (1-a/(m+a)) (a/(m+a)) p := by
  let s := √(m+a)
  let T := F (1-a/(m+a)) (a/(m+a)) p
  have hs : 0 < s := sqrt_pos.mpr h
  have hcone (x : Vec n) : s • x ∈ cone n j ↔ x ∈ cone n j := by
    cases j
    · simp only [cone, Bool.false_eq_true, ite_false, positiveCone, Set.mem_ofPred_eq,
        Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs]
    · simp only [cone, ite_true, singleCone, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul,
        ← not_lt, mul_pos_iff_of_pos_left hs]
  have hc : (∫ x in cone n j, T (s • x)) = (s^n)⁻¹ * ∫ x in cone n j, T x := by
    rw [← integral_indicator (measurable_cone _ _), ← integral_indicator (measurable_cone _ _)]
    have he : (cone n j).indicator (fun x => T (s • x)) =
        fun x => (cone n j).indicator T (s • x) := by
      funext x; simp only [Set.indicator,hcone]
    rw [he, Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hs.le),
      Module.finrank_pi, Fintype.card_fin, smul_eq_mul]
  have eq (x : Vec n) : T (s • x) = s^(∑ i, p i) * F m a p x := by
    have e : Q (1-a/(m+a)) (a/(m+a)) (s • x) = Q m a x := by
      simp only [Q, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, show s^2 = m+a from sq_sqrt h.le]
      field_simp; ring1
    simp only [T, F, monomial, density, e, Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib,
      prod_pow_eq_pow_sum, mul_assoc]
  simp_rw [eq] at hc
  rw [integral_const_mul] at hc
  change raw j m a p = (s ^ (n + ∑ i, p i))⁻¹ * ∫ x in cone n j, T x
  rw [raw, pow_add, mul_inv_rev, mul_assoc, ← hc, inv_mul_cancel_left₀ (pow_ne_zero _ hs.ne')]

theorem mass_scale (h : 0 < m+a) (n : ℕ) (j : Bool) :
    mass m a n j = (√(m+a)^n)⁻¹ * mass (1-a/(m+a)) (a/(m+a)) n j := by
  simpa only [Pi.zero_apply, sum_const_zero, add_zero, raw_zero] using
    raw_scale m a h j (0 : Fin n → ℕ)

open Inversion TestData

variable {u : ℝ} {k : ℕ}

/-- Off-diagonal Gram parameter. -/
def off (n : ℕ) (u : ℝ) := (u - 1) / (n - 1 : ℝ)

def regular (base : Base) (u : ℝ) (j : Bool) (p : Fin n → ℕ) :=
  evaluate base (1-off n u) (off n u) j p / base (1-off n u) (off n u) n j

private theorem regular_pd (hn : 1 < n) (hu : 0 < u) (hun : u < n) :
    0 < 1 - off n u ∧ 0 < 1 - off n u + n * off n u := by
  have h₁ : 0 < (n-1 : ℝ) := sub_pos.mpr (by exact_mod_cast hn)
  refine ⟨sub_pos.mpr ((div_lt_one h₁).mpr (by linarith)), ?_⟩
  rw [show 1 - off n u + n * off n u = u by unfold off; field_simp; ring1]
  exact hu

theorem regular_eq (hn : 1 < n) (hu : 0 < u) (hun : u < n) (j : Bool) (p : Fin n → ℕ) :
    regular mass u j p = mean u (cone n j) (Dirichlet.monomial p) := by
  obtain ⟨hm,hB⟩ := regular_pd hn hu hun
  rw [regular, evaluate_eq _ _ hm hB]
  rfl

def pair (f : (Fin n → ℕ) → ℝ) (i j k l : Fin n) :=
  f (up (up (up (up 0 l) k) j) i)

def eValue (f : (Fin n → ℕ) → ℝ) (s : Fin 4 ↪ Fin n) :=
  pair f (s 0) (s 1) (s 0) (s 1) - 2 * pair f (s 0) (s 1) (s 0) (s 2) +
    pair f (s 0) (s 1) (s 2) (s 3)

def lValue (f : (Fin n → ℕ) → ℝ) (s : Fin 4 ↪ Fin n) :=
  eValue f s + (n - 2 : ℝ) * (pair f (s 0) (s 1) (s 0) (s 2) -
    pair f (s 0) (s 1) (s 2) (s 3))

def block (f : (Fin n → ℕ) → ℝ) (σ : Setoid (Slot k)) :=
  if h : ∃ a : Label k n, Setoid.ker a = σ then f (powers h.choose) else 0

theorem block_eq {M : Law n} {f : (Fin n → ℕ) → ℝ}
    (h : ∀ p, f p = M (Dirichlet.monomial p)) (σ : Setoid (Slot k)) :
    block f σ = blockMoment M σ := by
  unfold block blockMoment
  split
  · next hp =>
    rw [h]
    exact congrArg M (funext (labelled_product hp.choose)).symm
  · rfl

theorem pair_eq (hn : 1 < n) (hu : 0 < u) (hun : u < n) (j : Bool) (i l k q : Fin n) :
    pair (regular mass u j) i l k q = pairMoment (mean u (cone n j)) i l k q := by
  let a := off n u
  unfold pair regular pairMoment mean
  obtain ⟨hm,hB⟩ := regular_pd hn hu hun
  rw [evaluate_eq _ _ hm hB]
  congr 1
  refine setIntegral_congr_fun (measurable_cone n j) fun x _ => ?_
  simp only [up_mul]
  simp only [F, Dirichlet.monomial, Pi.zero_apply, pow_zero, prod_const_one, one_mul]
  change _ = _ * density (Q (1-a) a) x
  unfold a; ring1

theorem eValue_eq (hn : 1 < n) (hu : 0 < u) (hun : u < n) (j : Bool) (s : Fin 4 ↪ Fin n) :
    eValue (regular mass u j) s = orbitE (mean u (cone n j)) s := by
  simp only [eValue, pair_eq hn hu hun, orbitE, m22, m211, m1111]

theorem lValue_eq (hn : 1 < n) (hu : 0 < u) (hun : u < n) (j : Bool) (s : Fin 4 ↪ Fin n) :
    lValue (regular mass u j) s = orbitL (mean u (cone n j)) s := by
  simp only [lValue, eValue_eq hn hu hun, pair_eq hn hu hun, orbitL, m211, m1111]

/-- Scalar regular input test using just the two families of zero-degree masses. -/
structure RegularChecks (base : Base) (d : TestData n) (u : ℝ) : Prop where
  e : d.e.Contains (d.p * eValue (regular base u true) d.sample -
    eValue (regular base u false) d.sample / 2)
  ell : d.ell.Contains (d.p * lValue (regular base u true) d.sample -
    lValue (regular base u false) d.sample / 2)
  cubic : ∀ σ, (d.cubic σ).Contains
    (d.q * block (n := n) (regular base u true) σ - block (n := n) (regular base u false) σ / 6)

theorem regularInputs (hn : 1 < n) (hu : 0 < u) (hun : u < n) {d : TestData n}
    (h : RegularChecks mass d u) : d.RegularInputs u := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [eValue_eq hn hu hun] at h₁
  simp only [lValue_eq hn hu hun] at h₂
  simp only [block_eq (regular_eq hn hu hun _)] at h₃
  exact ⟨h₁,h₂,h₃⟩

namespace Grid

open Direct

variable (g : Direct.Grid)

private theorem line (r s x y : ℝ) :
    segment r s x y = segment r s 1 0 * x + segment r s 0 1 * y := by
  unfold Direct.segment Direct.primitive; ring1

def mixedValue (base : Base) (p : Fin n → ℕ) :=
  ∑ k ∈ range 24, segment (node k) (node (k+1))
    (positive base (g.m k) (g.a k) p) (positive base (g.m (k+1)) (g.a (k+1)) p)

def moment (base : Base) (u : ℝ) (p : Fin n → ℕ) :=
  mixedValue g base p / base (1-off n u) (off n u) n false

theorem mixedValue_eq (hn : 0 < n) (hd : Coercive g n) (hm : ∀ k ≤ 24, 0 ≤ g.m k)
    (p : Fin n → ℕ) :
    mixedValue g Moments.mass p =
      ∫ x in positiveCone n, Dirichlet.monomial p x * mixed g x := by
  have hi (k : ℕ) (hk : k ≤ 24) : IntegrableOn (F (g.m k) (g.a k) p) (positiveCone n) :=
    Moments.integrable (decays_of_grid g hd k hk) p
  have he (k : ℕ) (hk : k ≤ 24) : positive Moments.mass (g.m k) (g.a k) p =
      ∫ x in positiveCone n, F (g.m k) (g.a k) p x := by
    obtain ⟨c,hc,h⟩ := decays_of_grid g hd k hk
    have H := h (fun _ => 1) (fun _ => zero_lt_one)
    simp only [Q, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at H
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact positive_eq _ _ hn (hm k hk) (pos_of_mul_pos_left (b := (n : ℝ))
      (by linarith only [H,mul_pos hc hn0]) hn0.le) p
  let f := fun k (x : Vec n) => segment (node k) (node (k+1)) 1 0 * F (g.m k) (g.a k) p x +
    segment (node k) (node (k+1)) 0 1 * F (g.m (k+1)) (g.a (k+1)) p x
  have hf (k) (hk : k ∈ range 24) : IntegrableOn (f k) (positiveCone n) := by
    have := mem_range.mp hk
    exact ((hi k (by omega)).const_mul _).add ((hi (k+1) (by omega)).const_mul _)
  have eq (x : Vec n) : Dirichlet.monomial p x * mixed g x = ∑ k ∈ range 24, f k x := by
    rw [Direct.mixed, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [line]
    unfold f F form Q
    ring1
  simp_rw [eq]
  rw [integral_finsetSum _ hf]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  unfold f
  rw [integral_add ((hi k (by omega)).const_mul _) ((hi (k+1) (by omega)).const_mul _),
    integral_const_mul, integral_const_mul, ← he k (by omega), ← he (k+1) (by omega)]
  exact line _ _ _ _

theorem moment_eq (hn : 0 < n) (hd : Coercive g n) (hm : ∀ k ≤ 24, 0 ≤ g.m k)
    (u : ℝ) (p : Fin n → ℕ) :
    moment g Moments.mass u p = raised g u (Dirichlet.monomial p) := by
  rw [moment, mixedValue_eq g hn hd hm]
  rfl

end Grid

def RaisedChecks (base : Base) (d : Direct.Inputs n) (u : ℝ) :=
  ∀ τ, (d.fourth τ).Contains (Inversion.gamma
    (block (n := n) (Grid.moment d.grid base u)) τ)

theorem raisedInputs (hn : 0 < n) {d : Direct.Inputs n} (hd : Direct.Coercive d.grid n)
    (hm : ∀ k ≤ 24, 0 ≤ d.grid.m k) (h : RaisedChecks mass d u) :
    ∀ τ, (d.fourth τ).Contains (Inversion.gamma
      (blockMoment (Direct.raised (n := n) d.grid u)) τ) := by
  have he : block (k := 4) (Grid.moment d.grid mass u) =
      blockMoment (Direct.raised (n := n) d.grid u) :=
    funext (block_eq (Grid.moment_eq _ hn hd hm u))
  rw [← he]
  exact h

end
end SphericalCovering.ChartGaussian.Moments
