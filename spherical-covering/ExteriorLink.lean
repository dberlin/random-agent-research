module

public import ExteriorIndices
public import ExteriorJensen
public import ExteriorEntropy
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-! # Regular link estimates for the high exterior strip -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.LinkBounds
open ChartGaussian ChartGaussian.Dirichlet Indices Finset Real Set
open scoped Classical Polynomial

variable {d : ℕ} {K u : ℝ}

open Jensen

private def mon (p : Fin d → ℕ) : Fun d := ⟨monomial p,by unfold monomial; fun_prop⟩
private def inc (p : Fin d → ℕ) (i : Fin d) (k : ℕ) := fun j => p j+if j=i then k else 0

private lemma mon_inc (p : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    mon (inc p i k) = mon p*coord i^k := by
  ext z
  simp only [mon,monomial,inc,ContinuousMap.coe_mk,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    pow_add,prod_mul_distrib,coord]
  rw [prod_eq_single i (s := univ) (f := fun j => z j^(if j=i then k else 0))]
  · simp
  · intro j _ hj; simp [hj]
  · simp

private lemma mon_mean (hd : 0 < d) (p : Fin d → ℕ) (i : Fin d) (k : ℕ) (hi : p i = 0) :
    avg hd (mon p*coord i^k) = ((d-1).factorial:ℝ)*(∏ j,((p j).factorial:ℝ))*k.factorial/
      ((d-1+((∑ j,p j)+k)).factorial:ℝ) := by
  rw [← mon_inc,avg_eq]
  change uniform (monomial (inc p i k)) = _
  have he (j : Fin d) : ((inc p i k j).factorial:ℝ) =
      (p j).factorial*(if j=i then (k.factorial:ℝ) else 1) := by
    by_cases hj : j=i <;> simp [inc,hj,hi]
  rw [uniform_monomial hd]
  simp only [he,prod_mul_distrib,prod_ite_eq']
  simp [inc,sum_add_distrib]
  rw [mul_assoc]

/-! Conditioning on a pair of coordinates, proved first for all monomials
of the remaining coordinates and then by uniform approximation. -/
section Pair
variable (i j : Fin d)

def fluct : Fun d := coord i^3+coord j^3-(3:ℝ) • (coord i^2*coord j+coord j^2*coord i)

private lemma ratio (hd : 0 < d) (hij : i ≠ j) (p : Fin d → ℕ) (hi : p i = 0) (hj : p j = 0) :
    avg hd (mon p*coord i^3) = 3*avg hd (mon p*(coord i^2*coord j)) := by
  have he : mon p*(coord i^2*coord j) = mon (inc p i 2)*coord j^1 := by rw [mon_inc,pow_one,mul_assoc]
  rw [he,mon_mean hd p i 3 hi,mon_mean hd _ j 1 (by simp [inc,hij.symm,hj])]
  have hf (l : Fin d) : ((inc p i 2 l).factorial:ℝ) =
      (p l).factorial*(if l=i then (2:ℝ) else 1) := by
    by_cases hl : l=i <;> norm_num [inc,hl,hi]
  simp only [hf,prod_mul_distrib,prod_ite_eq']
  simp [inc,sum_add_distrib]
  rw [Nat.add_assoc _ 2 1]
  norm_num
  ring

private def invariant : Fun d :=
  let s := (univ.erase i).erase j
  (∑ k ∈ s,coord k^2) + (2/3:ℝ) • ((1:Fun d)-∑ k ∈ s,coord k)^2

private lemma invariant_eq (hij : i ≠ j) (z : Vec d) (ht : total z = 1) :
    invariant i j z = sqNorm z - z i^2-z j^2+2/3*(z i+z j)^2 := by
  have he (f : Fin d → ℝ) : ∑ k ∈ (univ.erase i).erase j,f k = (∑ k,f k)-f i-f j := by
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),sum_erase_eq_sub (mem_univ _)]
  simp only [invariant,ContinuousMap.sum_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,coord,ContinuousMap.coe_mk,
    smul_eq_mul,he,sqNorm,show ∑ k,z k = 1 from ht]
  ring

private lemma cancel_pow (hd : 0 < d) (hij : i ≠ j) (k : ℕ) (p : Fin d → ℕ)
    (hi : p i = 0) (hj : p j = 0) : avg hd (mon p*invariant i j^k*fluct i j) = 0 := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero,mul_one,fluct,mul_sub,mul_add,mul_smul_comm,map_sub,map_add,map_smul,smul_eq_mul]
    linarith only [ratio i j hd hij p hi hj,ratio j i hd hij.symm p hj hi]
  | succ k ih =>
    let M := law hd (invariant i j^k*fluct i j)
    have he (f : Fun d) : M f = avg hd (f*invariant i j^k*fluct i j) := by
      rw [avg_eq]
      change uniform (fun z => (invariant i j^k*fluct i j) z*f z) = _
      congr 1; funext z; simp only [ContinuousMap.mul_apply]; ring
    let s := (univ.erase i).erase j
    have aux (q : Fin d → ℕ) (h₁ : q i = 0) (h₂ : q j = 0) :
        M (mon q*((1:Fun d)-∑ l ∈ s,coord l)) = 0 := by
      rw [mul_sub,mul_one,Finset.mul_sum,map_sub,map_sum,he,ih q h₁ h₂]
      suffices (∑ l ∈ s,M (mon q*coord l)) = 0 by rw [this,sub_zero]
      refine sum_eq_zero fun l hl => ?_
      obtain ⟨hlj,hl⟩ := mem_erase.mp hl
      have hli := (mem_erase.mp hl).1
      rw [he,← pow_one (coord l),← mon_inc]
      exact ih _ (by simp [inc,h₁,hli.symm]) (by simp [inc,h₂,hlj.symm])
    have h₀ : M (mon p*invariant i j) = 0 := by
      change M (mon p*((∑ l ∈ s,coord l^2)+(2/3:ℝ) • ((1:Fun d)-∑ l ∈ s,coord l)^2)) = 0
      rw [mul_add,mul_smul_comm,map_add,map_smul,Finset.mul_sum,map_sum]
      have hsq : (∑ l ∈ s,M (mon p*coord l^2)) = 0 := by
        refine sum_eq_zero fun l hl => ?_
        obtain ⟨hlj,hl⟩ := mem_erase.mp hl
        have hli := (mem_erase.mp hl).1
        rw [he,← mon_inc]
        exact ih _ (by simp [inc,hi,hli.symm]) (by simp [inc,hj,hlj.symm])
      rw [hsq,zero_add,sq,← mul_assoc,mul_sub (mon p),mul_one,Finset.mul_sum,sub_mul,Finset.sum_mul,
        map_sub,map_sum,aux p hi hj]
      suffices (∑ l ∈ s,M (mon p*coord l*(1-∑ l ∈ s,coord l))) = 0 by simp [this]
      refine sum_eq_zero fun l hl => ?_
      obtain ⟨hlj,hl⟩ := mem_erase.mp hl
      have hli := (mem_erase.mp hl).1
      rw [← pow_one (coord l),← mon_inc]
      exact aux _ (by simp [inc,hi,hli.symm]) (by simp [inc,hj,hlj.symm])
    rw [he,mul_assoc (mon p),← pow_succ'] at h₀
    exact h₀

private lemma cancel_poly (hd : 0 < d) (hij : i ≠ j) (P : ℝ[X]) :
    avg hd ((∑ k ∈ P.support,P.coeff k • invariant i j^k)*fluct i j) = 0 := by
  rw [Finset.sum_mul,map_sum]
  apply sum_eq_zero
  intro k _
  have he := cancel_pow i j hd hij k (fun _ => 0) rfl rfl
  have hz : mon (fun _ : Fin d => 0) = 1 := by ext; simp [mon,monomial]
  rw [hz,one_mul] at he
  rw [smul_mul_assoc,map_smul,he,smul_zero]

/-- A two-coordinate beta calculation. At fixed sum of the chosen pair
the signed cubic is exactly `3 (xᵢ+xⱼ)` times the displacement of `b`
from its conditional mean. A decreasing tilt can therefore only lower it. -/
theorem pair_cubic (hd : 0 < d) (hij : i ≠ j) {w : Fun d} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (hf : AntitoneOn f (Icc 0 1))
    (hw : ∀ z ∈ positiveCone d, total z = 1 → w z = f (sqNorm z)) :
    law hd w (fluct i j) ≤ 0 := by
  have hi (z : Vec d) (hz : z ∈ positiveCone d) (ht : total z = 1) :
      invariant i j z ∈ Icc (0:ℝ) 1 ∧ sqNorm z ∈ Icc (0:ℝ) 1 := by
    have h₁ (l) : 0 ≤ z l := (hz l).le
    let s := (univ.erase i).erase j
    have h₂ : ∑ l ∈ s,z l = 1-z i-z j := by
      rw [show s = _ from rfl,sum_erase_eq_sub (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
        sum_erase_eq_sub (mem_univ _),show ∑ l,z l = 1 from ht]
    have h₃ := sum_sq_le_sq_sum_of_nonneg (s := s) (f := z) (fun l _ => h₁ l)
    rw [h₂] at h₃
    have h₄ : 0 ≤ 1-z i-z j := h₂ ▸ sum_nonneg (s := s) (fun l _ => h₁ l)
    have h₅ := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := z) (fun l _ => h₁ l)
    rw [show ∑ l,z l = 1 from ht,one_pow] at h₅
    refine ⟨?_,sum_nonneg fun l _ => sq_nonneg _,h₅⟩
    simp only [invariant,ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.pow_apply,
      ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      coord,ContinuousMap.coe_mk,show (univ.erase i).erase j = s from rfl,h₂]
    refine ⟨by positivity,?_⟩
    linarith only [h₃,sq_nonneg (z i+z j),mul_nonneg h₄ (add_nonneg (h₁ i) (h₁ j))]
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:Vec d)) (b := 1)).exists_bound_of_continuousOn
    (fluct i j).continuous.continuousOn
  by_contra! h
  let ε := law hd w (fluct i j)/(|M|+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn _ _ f hc ε hε
  let q : Fun d := ∑ k ∈ P.support,P.coeff k • invariant i j^k
  have he (z : Vec d) : q z = P.eval (invariant i j z) := by
    simp [q,Polynomial.eval_eq_sum,Polynomial.sum_def]
  have hle : avg hd (w*fluct i j) ≤ avg hd (q*fluct i j+(ε*|M|) • (1:Fun d)) := by
    apply avg_mono hd
    intro z hz ht
    have h₁ := hi z hz ht
    have h₂ := hP _ h₁.1
    rw [← he] at h₂
    have h₃ : z ∈ Icc (0:Vec d) 1 :=
      ⟨fun l => (hz l).le,fun l => (single_le_sum (f := z) (fun k _ => (hz k).le)
        (mem_univ l)).trans (show ∑ k,z k = 1 from ht).le⟩
    have h₄ : |fluct i j z| ≤ |M| := by simpa only [Real.norm_eq_abs] using (hM z h₃).trans (le_abs_self _)
    have h₅ := mul_le_mul h₂.le h₄ (abs_nonneg _) hε.le
    rw [← abs_mul] at h₅
    have he' : fluct i j z = 3*(z i+z j)*(sqNorm z-invariant i j z) := by
      rw [invariant_eq i j hij z ht]
      simp only [fluct,coord,ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
        ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.add_apply,smul_eq_mul]
      ring
    have h₆ : f (sqNorm z)*fluct i j z ≤ f (invariant i j z)*fluct i j z := by
      rw [he']
      rcases le_total (invariant i j z) (sqNorm z) with h'|h'
      · exact mul_le_mul_of_nonneg_right (hf h₁.1 h₁.2 h')
          (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hz i).le (hz j).le)) (sub_nonneg.mpr h'))
      · exact mul_le_mul_of_nonpos_right (hf h₁.2 h₁.1 h')
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (add_nonneg (hz i).le (hz j).le))
            (sub_nonpos.mpr h'))
    simp only [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      smul_eq_mul,ContinuousMap.one_apply,hw z hz ht]
    linarith only [h₆,(abs_le.mp h₅).1]
  have he' : avg hd (w*fluct i j) = law hd w (fluct i j) := avg_eq hd _
  rw [he',map_add,show avg hd (q*fluct i j) = 0 from cancel_poly i j hd hij P,
    map_smul,avg_one,smul_eq_mul,mul_one,zero_add] at hle
  have he'' : ε*(|M|+1) = law hd w (fluct i j) := div_mul_cancel₀ _ (by positivity)
  linarith only [hε,hle,he'']

end Pair

/-! ## Simplex moments and the tilted pair -/

def b₂ (d : ℕ) := ∑ i : Fin d,coord i^2
def b₃ (d : ℕ) := ∑ i : Fin d,coord i^3
def center (d : ℕ) := b₂ d - (1/(d:ℝ)) • (1:Fun d)
def alpha (d : ℕ) := ((d:ℝ)/(d-1:ℝ)) • center d

lemma b₂_apply (z : Vec d) : b₂ d z = sqNorm z := by simp [b₂,sqNorm,coord]
lemma b₃_apply (z : Vec d) : b₃ d z = ∑ i,z i^3 := by simp [b₃,coord]
lemma center_apply (z : Vec d) : center d z = sqNorm z-1/d := by simp [center,b₂_apply]

lemma b₂_bounds (hd : 0 < d) {z : Vec d} (hz : z ∈ positiveCone d) (ht : total z = 1) :
    sqNorm z ∈ Icc (1/(d:ℝ)) 1 := by
  have hu : ∑ i,z i = 1 := ht
  refine ⟨(div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr ?_,?_⟩
  · rw [mul_comm]
    exact sub_nonneg.mp (spread_nonneg ht)
  · simpa only [hu,one_pow,sqNorm] using sum_sq_le_sq_sum_of_nonneg (s := univ) (f := z)
      (fun i _ => (hz i).le)

lemma b₃_lower {z : Vec d} (hz : z ∈ positiveCone d) (ht : total z = 1) :
    sqNorm z ^ 2 ≤ b₃ d z := by
  have he := sum_nonneg (s := univ) fun i _ => mul_nonneg (hz i).le (sq_nonneg (z i-sqNorm z))
  simp only [show ∀ t : ℝ,t*(t-sqNorm z)^2 = t^3-2*sqNorm z*t^2+sqNorm z^2*t from fun t => by ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum,show ∑ i,z i = 1 from ht,
    show ∑ i,z i^2 = sqNorm z from rfl] at he
  rw [b₃_apply]; linarith only [he]

theorem mean_b₂ (hd : 0 < d) : avg hd (b₂ d) = 2/(d+1:ℝ) := by
  have he (i : Fin d) : avg hd (coord i^2) = 2/(d*(d+1:ℝ)) := by
    rw [avg_eq]; exact uniform_sq hd i
  simp only [b₂,map_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

def B₂ (d : ℕ) := 4*((d:ℝ)+5)/((d+1:ℝ)*(d+2:ℝ)*(d+3:ℝ))

theorem mean_sq (hd : 0 < d) : avg hd (b₂ d^2) = B₂ d := by
  let h := ((d-1).factorial:ℝ)/((d-1+4).factorial:ℝ)
  have hm : mon (fun _ : Fin d => 0) = 1 := by ext; simp [mon,monomial]
  have he (i j : Fin d) : avg hd (coord i^2*coord j^2) = (4+if i=j then 20 else 0)*h := by
    by_cases hij : i=j
    · subst j
      have ht := mon_mean hd (fun _ => 0) i 4 rfl
      rw [hm,one_mul] at ht
      rw [← pow_add,ht]
      norm_num [h]
      ring
    let p := inc (fun _ : Fin d => 0) i 2
    have hp : mon p = coord i^2 := by rw [show p = _ from rfl,mon_inc,hm,one_mul]
    have ht := mon_mean hd p j 2 (by simp [p,inc,Ne.symm hij])
    have hf (l : Fin d) : ((p l).factorial:ℝ) = if l=i then 2 else 1 := by
      by_cases hl : l=i <;> norm_num [p,inc,hl]
    rw [hp] at ht
    simp only [hf,prod_ite_eq'] at ht
    rw [ht]
    norm_num [p,inc,h,hij]
    ring
  rw [b₂,sq,Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum,he,← Finset.sum_mul,sum_add_distrib,sum_const,sum_ite_eq,
    Finset.mem_univ,ite_true,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hfac : ((d-1+4).factorial:ℝ) = (d+3:ℝ)*(d+2:ℝ)*(d+1:ℝ)*d*(d-1).factorial := by
    rw [show d-1+4 = d+3 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,
      show d.factorial = d*(d-1).factorial by simpa [Nat.sub_add_cancel hd] using Nat.factorial_succ (d-1)]
    push_cast;ring
  unfold h B₂
  rw [hfac]
  field_simp
  ring

section Tilt
variable (g : Range (d+1) K u)
local notation "a₀" => ExteriorHigh.a (d+1) K

def eta (d : ℕ) (K : ℝ) := ExteriorHigh.a (d+1) K + 1/d
def scale (d : ℕ) (K : ℝ) := (1-ExteriorHigh.a (d+1) K)*eta d K
def peak (d : ℕ) (K : ℝ) := (d/2:ℝ)/scale d K
def radial (d : ℕ) (K p x : ℝ) :=
  ((1-ExteriorHigh.a (d+1) K)*(ExteriorHigh.a (d+1) K+x))^p

lemma eta_pos (g : Range (d+1) K u) : 0 < eta d K := by
  have := g.pos;unfold eta;positivity

lemma scale_pos (g : Range (d+1) K u) : 0 < scale d K :=
  mul_pos (sub_pos.mpr (g.mono.trans_lt g.lt_one)) (eta_pos g)

lemma peak_pos (g : Range (d+1) K u) : 0 < peak d K :=
  div_pos (by have := g.dpos; positivity) (scale_pos g)

lemma deriv_radial (g : Range (d+1) K u) (z : Vec d) :
    derivative g z = (d/2:ℝ)*radial d K (-(d:ℝ)/2-1) (sqNorm z) := by
  change regularZ (d+1) K z ^ (-(d:ℝ)/2)*(d/2:ℝ)/regularZ (d+1) K z =
    (d/2:ℝ)*regularZ (d+1) K z ^ (-(d:ℝ)/2-1)
  rw [rpow_sub_one (g.zpos z).ne']; ring

include g
lemma tilted_pair (i j : Fin d) (hij : i ≠ j) : law g.dpos (derivative g) (fluct i j) ≤ 0 := by
  have hs := sub_pos.mpr (g.mono.trans_lt g.lt_one)
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < (1-a₀)*(a₀+x) :=
    mul_pos hs (add_pos_of_pos_of_nonneg g.pos hx.1)
  apply pair_cubic i j g.dpos hij (f := fun x => (d/2:ℝ)*radial d K (-(d:ℝ)/2-1) x)
  · exact continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (he x hx).ne'))
  · intro x hx y _ hxy
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (he x hx)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxy) hs.le) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      (by positivity)
  · exact fun z _ _ => deriv_radial g z

lemma derivative_pos (z : Vec d) : 0 < derivative g z := by
  have hd := g.dpos
  exact div_pos (mul_pos (rpow_pos_of_pos (g.zpos z) _) (by positivity)) (g.zpos z)

lemma tilted_cube : (d+2:ℝ)*law g.dpos (derivative g) (b₃ d) ≤
    3*law g.dpos (derivative g) (b₂ d) := by
  let M := law g.dpos (derivative g)
  have he (i : Fin d) : ∑ j, M (fluct i j) ≤ -4*M (coord i^3) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hs : ∑ j ∈ univ.erase i, M (fluct i j) ≤ 0 :=
      sum_nonpos fun j hj => tilted_pair g i j (mem_erase.mp hj).1.symm
    have hi : fluct i i = (-4:ℝ) • coord i^3 := by
      ext z
      simp only [fluct,ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.add_apply,
        ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul]
      ring
    rw [hi,map_smul,smul_eq_mul]
    exact add_le_of_nonpos_right hs
  have hs := sum_le_sum (s := univ) fun i _ => he i
  have ht (i : Fin d) : ∑ j, M (coord i^2*coord j) = M (coord i^2) := by
    rw [← map_sum,← Finset.mul_sum]
    change uniform _ = uniform _
    rw [uniform,uniform,angular_congr g.dpos (G := fun z => derivative g z*(coord i^2) z) _]
    intro z hz
    simp [coord,show ∑ j,z j = 1 from hz]
  simp only [fluct,map_sub,map_add,map_smul,smul_eq_mul,sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hs
  have hu : ∑ i, ∑ j, M (coord j^2*coord i) = ∑ i,M (coord i^2) := by
    rw [sum_comm];simp only [ht]
  simp only [ht,hu] at hs
  change (d+2:ℝ)*M (b₃ d) ≤ 3*M (b₂ d)
  simp only [b₂,b₃,map_sum]
  linarith only [hs]

private lemma mean_shift : avg g.dpos (center d) = 2/(d+1:ℝ)-1/d := by
  rw [center,map_sub,map_smul,mean_b₂,avg_one,smul_eq_mul,mul_one]

private lemma weighted (f w : Fun d) : avg g.dpos (w*f) = law g.dpos w f := avg_eq _ _

lemma weight_pos (z : Vec d) : 0 < weight g z := rpow_pos_of_pos (g.zpos z) _

lemma mass : avg g.dpos (weight g) = regularLink d K := avg_eq _ _

lemma mass_nonneg : 0 ≤ regularLink d K := by
  rw [← mass g,← map_zero (avg g.dpos)]
  exact avg_mono _ fun z _ _ => (weight_pos g z).le

lemma centered_nonneg (z : Vec d) (hz : z ∈ positiveCone d) (ht : total z = 1) : 0 ≤ center d z := by
  rw [center_apply]; exact sub_nonneg.mpr (b₂_bounds g.dpos hz ht).1

lemma regularZ_eq (z : Vec d) : regularZ (d+1) K z = scale d K*(1+(1/eta d K)*center d z) := by
  have hp := eta_pos g
  rw [scale,mul_assoc,mul_add,← mul_assoc (eta d K),mul_div_cancel₀ _ hp.ne',center_apply]
  unfold regularZ eta sqNorm
  ring

lemma deriv_le (z : Vec d) (hz : z ∈ positiveCone d) (ht : total z = 1) :
    derivative g z ≤ peak d K*weight g z := by
  have h₁ := scale_pos g
  have h₂ := eta_pos g
  have h₃ := centered_nonneg g z hz ht
  have he : scale d K ≤ regularZ (d+1) K z := by
    rw [regularZ_eq g]
    exact le_mul_of_one_le_right h₁.le (le_add_of_nonneg_right (by positivity))
  unfold peak
  rw [div_mul_eq_mul_div,mul_comm ((d:ℝ)/2)]
  exact div_le_div_of_nonneg_left (mul_nonneg (weight_pos g z).le (by positivity)) h₁ he

/-- The decreasing tilt diminishes every increasing spread moment. -/
theorem tilt_upper (F : Fun d) (f : ℝ → ℝ) (hf : MonotoneOn f (Icc 0 1))
    (hF : ∀ z : Vec d, F z = f (sqNorm z)) :
    law g.dpos (weight g) F ≤ regularLink d K*avg g.dpos F := by
  have hw (x y : Vec d) (hxy : sqNorm x ≤ sqNorm y) : weight g y ≤ weight g x := by
    apply rpow_le_rpow_of_nonpos (g.zpos x) _ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hxy) (sub_nonneg.mpr (g.mono.trans g.lt_one.le))
  have hs (x : Vec d) (hx : x ∈ positiveCone d) (ht : total x = 1) :
      weight g x*F x + avg g.dpos (weight g*F) ≤ weight g x*avg g.dpos F + F x*avg g.dpos (weight g) := by
    have he : avg g.dpos ((weight g x*F x) • (1:Fun d)+weight g*F) ≤
        avg g.dpos (weight g x • F + F x • weight g) := by
      apply avg_mono
      intro y hy hy'
      have h₁ (y : Vec d) (hy : y ∈ positiveCone d) (hy' : total y = 1) : sqNorm y ∈ Icc (0:ℝ) 1 :=
        ⟨by unfold sqNorm; positivity,(b₂_bounds g.dpos hy hy').2⟩
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
        ContinuousMap.mul_apply,smul_eq_mul,hF]
      rcases le_total (sqNorm x) (sqNorm y) with h|h
      · linarith only [mul_nonneg (sub_nonneg.mpr (hw x y h))
          (sub_nonneg.mpr (hf (h₁ x hx ht) (h₁ y hy hy') h))]
      · linarith only [mul_nonneg (sub_nonneg.mpr (hw y x h))
          (sub_nonneg.mpr (hf (h₁ y hy hy') (h₁ x hx ht) h))]
    simpa only [map_add,map_smul,smul_eq_mul,avg_one,mul_one] using he
  have he : avg g.dpos (weight g*F+avg g.dpos (weight g*F) • (1:Fun d)) ≤
      avg g.dpos (avg g.dpos F • weight g+avg g.dpos (weight g) • F) := by
    apply avg_mono
    intro z hz ht
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      ContinuousMap.mul_apply,smul_eq_mul]
    linarith only [hs z hz ht]
  simp only [map_add,map_smul,smul_eq_mul,avg_one,mul_one,mass,weighted g] at he
  linarith only [he]

lemma tilt_b : law g.dpos (weight g) (b₂ d) ≤ regularLink d K*(2/(d+1:ℝ)) := by
  rw [← mean_b₂ g.dpos]
  exact tilt_upper g _ id (fun _ _ _ _ h => h) b₂_apply

lemma deriv_bound (F : Fun d) (hf : ∀ z ∈ positiveCone d,total z = 1 → 0 ≤ F z) :
    law g.dpos (derivative g) F ≤ peak d K*law g.dpos (weight g) F := by
  rw [← weighted g,← weighted g,← smul_eq_mul (peak d K),← map_smul]
  apply avg_mono
  intro z hz ht
  simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (deriv_le g z hz ht) (hf z hz ht)

lemma weight_mass : law g.dpos (weight g) 1 = regularLink d K := by rw [← weighted g,mul_one,mass]

lemma tilt_bDeriv : law g.dpos (derivative g) (b₂ d) ≤ regularLink d K*peak d K*(2/(d+1:ℝ)) := by
  refine (deriv_bound g _ (fun z _ _ => by rw [b₂_apply]; unfold sqNorm; positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (tilt_b g) (peak_pos g).le).trans_eq (by ring)

lemma tilt_sqDeriv : law g.dpos (derivative g) (b₂ d^2) ≤ regularLink d K*peak d K*B₂ d := by
  have he := tilt_upper g (b₂ d^2) (fun x => x^2)
    (fun _ hx _ _ h => pow_le_pow_left₀ hx.1 h 2) (fun z => by rw [ContinuousMap.pow_apply,b₂_apply])
  rw [mean_sq] at he
  refine (deriv_bound g _ (fun z _ _ => by rw [ContinuousMap.pow_apply]; positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left he (peak_pos g).le).trans_eq (by ring)

omit g in
def w (d : ℕ) (K : ℝ) := 1/(1+(1/eta d K)*(2/(d+1:ℝ)-1/d))

lemma tilt_mass : regularLink d K*peak d K*w d K ≤ law g.dpos (derivative g) 1 := by
  have hd := g.dpos
  have hp := peak_pos g
  have hη := eta_pos g
  have he := scale_pos g
  let m := 2/(d+1:ℝ)-1/d
  let A := 1+(1/eta d K)*m
  have hm : 0 ≤ m := by
    rw [show m = avg hd (center d) from (mean_shift g).symm,← map_zero (avg hd)]
    exact avg_mono _ (centered_nonneg g)
  have hA : 0 < A := by unfold A;positivity
  have hx : avg hd (((peak d K*(2*A-1)) • weight g) -
        (peak d K*(1/eta d K)) • (weight g*center d)) ≤ avg hd (A^2 • derivative g) := by
    apply avg_mono
    intro z hz ht
    let y := 1+(1/eta d K)*center d z
    have h₁ := centered_nonneg g z hz ht
    have hy : 0 < y := by unfold y;positivity
    have hy' : derivative g z = peak d K*weight g z/y := by
      change weight g z*(d/2:ℝ)/regularZ (d+1) K z = _
      rw [regularZ_eq g,peak,← div_div]
      unfold y; ring
    simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
      smul_eq_mul,hy']
    rw [← mul_div_assoc (A^2),le_div_iff₀ hy]
    have ht' := mul_nonneg (mul_pos hp (weight_pos g z)).le (sq_nonneg (A-y))
    unfold y at ht' ⊢
    linarith only [ht']
  rw [map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mass,weighted g] at hx
  have hc := tilt_b g
  rw [center,map_sub,map_smul,smul_eq_mul,weight_mass] at hx
  rw [← weighted g,mul_one,show w d K = 1/A from rfl,← mul_div_assoc,mul_one,div_le_iff₀ hA]
  refine le_of_mul_le_mul_right ?_ hA
  unfold A m at hx ⊢
  linarith only [hx,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ peak d K*(1/eta d K))]

omit g in
def x (d : ℕ) := 1/(d+1:ℝ)

omit g in
def m₁ (d : ℕ) := 2/(d+1:ℝ)-1/d

omit g in
def r₁ (d : ℕ) := (B₂ d-2*(1/(d:ℝ))*(2/(d+1:ℝ))+(1/(d:ℝ))^2)/m₁ d

omit g in
def upperMass (d : ℕ) (K : ℝ) :=
  1-(m₁ d/r₁ d)*(1-(1+(1/eta d K)*r₁ d)^(-(d:ℝ)/2))

omit g in
def g₀ (d : ℕ) (K : ℝ) :=
  (1+(1/eta d K)*r₁ d)^(-(d:ℝ)/2-1)/upperMass d K

omit g in
lemma center_pos (hd : 4 ≤ d) : 0 < m₁ d ∧ 0 < r₁ d := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 0 < m₁ d := by unfold m₁; field_simp; linarith
  refine ⟨h₁,div_pos ?_ h₁⟩
  unfold B₂
  field_simp
  linarith only [mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr hp),hp,
    mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) d)]

lemma center_second (hd : 4 ≤ d) : avg g.dpos (center d^2) = m₁ d*r₁ d := by
  have he : center d^2 = b₂ d^2 - (2*(1/(d:ℝ))) • b₂ d + (1/(d:ℝ))^2 • (1:Fun d) := by
    ext z
    simp only [center,ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
    ring
  rw [he,map_add,map_sub,map_smul,map_smul,avg_one,smul_eq_mul,smul_eq_mul,mul_one,
    mean_sq,mean_b₂,r₁,mul_div_cancel₀ _ (center_pos hd).1.ne']

lemma alpha_bounds (hd : 4 ≤ d) (z : Vec d) (hz : z ∈ positiveCone d) (ht : total z = 1) :
    alpha d z ∈ Icc (0:ℝ) 1 := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (0:ℝ) < d-1 := by linarith
  rw [alpha,ContinuousMap.smul_apply,smul_eq_mul]
  refine ⟨mul_nonneg (by positivity) (centered_nonneg g z hz ht),?_⟩
  rw [div_mul_eq_mul_div,div_le_one h₁,center_apply,mul_sub,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  exact sub_le_sub (mul_le_of_le_one_right (by positivity) (b₂_bounds g.dpos hz ht).2) le_rfl

omit g in
lemma norm_alpha (hd : 4 ≤ d) : (d:ℝ)/(d-1:ℝ)*m₁ d = x d := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (0:ℝ) < d-1 := by linarith
  unfold m₁ x;field_simp;ring

theorem alpha_top (hd : 4 ≤ d) : law g.dpos (weight g) (alpha d) ≤ regularLink d K*x d := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 0 ≤ (d:ℝ)/(d-1:ℝ) := div_nonneg (by positivity) (by linarith)
  have h := mul_le_mul_of_nonneg_left (tilt_b g) h₁
  rw [alpha,center,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,weight_mass,← norm_alpha hd,m₁]
  linarith only [h]

theorem alpha_Dtop (hd : 4 ≤ d) :
    law g.dpos (derivative g) (alpha d) ≤ regularLink d K*peak d K*x d :=
  (deriv_bound g _ (fun z hz ht => (alpha_bounds g hd z hz ht).1)).trans
    ((mul_le_mul_of_nonneg_left (alpha_top g hd) (peak_pos g).le).trans_eq (by ring))

/-- The two Jensen estimates with tilt `z = b-1/d`. The arguments `r₁`
and `m₁/r₁` are respectively `E z² / E z` and `(E z)² / E z²`. -/
lemma jensen_pair (hd : 4 ≤ d) :
    regularLink d K ≤ power d (scale d K)*upperMass d K ∧
    power d (scale d K)*peak d K*m₁ d*(1+1/eta d K*r₁ d)^(-(d:ℝ)/2-1) ≤
      law g.dpos (derivative g) (center d) := by
  have hs := scale_pos g
  have hη := eta_pos g
  have hp := peak_pos g
  have hw : 0 < power d (scale d K) := rpow_pos_of_pos hs _
  have hm := center_pos hd
  have h₀ := centered_nonneg g
  let Q := (power d (scale d K))⁻¹ • weight g
  let R := (power d (scale d K)*peak d K)⁻¹ • derivative g
  have eq (z : Vec d) (hz : z ∈ positiveCone d) (ht : total z = 1) :
      Q z = (1+1/eta d K*center d z)^(-(d:ℝ)/2) := by
    have h := h₀ z hz ht
    change (power d (scale d K))⁻¹ * power d (regularZ (d+1) K z) = _
    rw [regularZ_eq g,power,power,mul_rpow hs.le (by positivity)]
    exact inv_mul_cancel_left₀ hw.ne' _
  have er (z : Vec d) (hz : z ∈ positiveCone d) (ht : total z = 1) :
      R z = (1+1/eta d K*center d z)^(-(d:ℝ)/2-1) := by
    have h := h₀ z hz ht
    have hy : 0 < 1+1/eta d K*center d z := by positivity
    rw [rpow_sub_one hy.ne',← eq z hz ht]
    change (power d (scale d K)*peak d K)⁻¹ * (weight g z*(d/2:ℝ)/regularZ (d+1) K z) =
      ((power d (scale d K))⁻¹ * weight g z)/_
    rw [regularZ_eq g,peak]
    have hd₀ := g.dpos
    field_simp
  have hU := Jensen.upper g.dpos (w := (1:Fun d)) (fun _ _ _ => zero_le_one) h₀ eq
    (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d]) hm.2
    (m := m₁ d) (by rw [one_mul,avg_one,one_mul]; exact mean_shift g)
    (by rw [one_mul,avg_one,one_mul]; exact center_second g hd)
  have hL := Jensen.lower g.dpos h₀ h₀ er (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) hm.2.le
    (by rw [← sq,center_second g hd,mean_shift g];rfl)
  unfold Q at hU
  rw [one_mul,map_smul,smul_eq_mul,mass,avg_one,one_mul,inv_mul_le_iff₀ hw] at hU
  unfold R at hL
  rw [mul_comm (center d),smul_mul_assoc,map_smul,smul_eq_mul,weighted g,mean_shift g,
    le_inv_mul_iff₀ (mul_pos hw hp)] at hL
  exact ⟨hU,by rw [mul_assoc (power d (scale d K)*peak d K)];exact hL⟩

theorem alpha_floor (hd : 4 ≤ d) :
    regularLink d K*peak d K*x d*g₀ d K ≤ law g.dpos (derivative g) (alpha d) := by
  have hp := peak_pos g
  have h₀ : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : 0 ≤ (d:ℝ)/(d-1:ℝ) := div_nonneg (by positivity) (by linarith)
  have hm := (center_pos hd).2
  have hη := eta_pos g
  have hs := scale_pos g
  have hw : 0 < power d (scale d K) := rpow_pos_of_pos hs _
  have hy : 0 < (1+1/eta d K*r₁ d)^(-(d:ℝ)/2-1) := rpow_pos_of_pos (by positivity) _
  obtain ⟨hl,hr⟩ := jensen_pair g hd
  have hU : 0 < upperMass d K := by
    have hW : 0 < regularLink d K := by
      have hmin : 0 < power d ((1-a₀)*(a₀+1)) :=
        rpow_pos_of_pos (mul_pos (sub_pos.mpr (g.mono.trans_lt g.lt_one)) (by have := g.pos; positivity)) _
      have he : avg g.dpos (power d ((1-a₀)*(a₀+1)) • (1:Fun d)) ≤ avg g.dpos (weight g) := by
        apply avg_mono
        intro z hz ht
        rw [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
        exact rpow_le_rpow_of_nonpos (g.zpos z)
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (b₂_bounds g.dpos hz ht).2)
            (sub_nonneg.mpr (g.mono.trans g.lt_one.le))) (by linarith)
      rw [map_smul,avg_one,smul_eq_mul,mul_one,mass] at he
      exact hmin.trans_le he
    exact pos_of_mul_pos_right (hW.trans_le hl) hw.le
  have hg : 0 < g₀ d K := div_pos hy hU
  have hx : 0 < x d := by unfold x;positivity
  rw [alpha,map_smul,smul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hr h₁)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl hp.le) hx.le) hg.le)
  rw [← norm_alpha hd,g₀]
  apply le_of_eq
  field_simp
end Tilt

/-! ## Sampling without replacement -/
section Sampling
variable {hd : 0 < d} {f : Fun d} {A B C : ℝ}

private lemma congr_law (hd : 0 < d) (w : Fun d) {f h : Fun d}
    (he : ∀ z : Vec d,total z = 1 → f z = h z) : law hd w f = law hd w h := by
  change uniform _ = uniform _
  rw [uniform,uniform]
  congr 1
  apply angular_congr hd
  intro z hz
  rw [he z hz]

private lemma sum_coord (hd : 0 < d) (w F : Fun d) :
    ∑ i,law hd w (F*coord i) = law hd w F := by
  rw [← map_sum,← Finset.mul_sum]
  apply congr_law
  intro z hz; simp [coord,show ∑ i,z i = 1 from hz]

private lemma law_nonneg (hd : 0 < d) (hf : ∀ z,0 ≤ f z) {F : Fun d}
    (hF : ∀ z ∈ positiveCone d, 0 ≤ F z) : 0 ≤ law hd f F := by
  have h : avg hd 0 ≤ avg hd (f*F) :=
    avg_mono _ fun z hz _ => mul_nonneg (hf z) (hF z hz)
  rw [map_zero,avg_eq] at h
  exact h

lemma two_formula (hd' : 4 ≤ d) (h : Two (law hd f) A B) :
    d*A = law hd f (alpha d) ∧ (d:ℝ)^2*B = law hd f (1-alpha d) := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd'
  have hx : (0:ℝ) < d-1 := by linarith
  have he : law hd f (b₂ d) = d*(A+B) := by
    have eq (i : Fin d) : law hd f (coord i^2) = A+B := by rw [sq,h];simp [δ]
    simp only [b₂,map_sum,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm := h.sq (1:Vec d)
  have ht : law hd f (lin (1:Vec d)^2) = law hd f 1 := by
    apply congr_law; intro z hz; simp [lin,coord,show ∑ i,z i = 1 from hz]
  rw [ht] at hm
  simp only [Pi.one_apply,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hm
  simp only [alpha,center,map_smul,map_sub,smul_eq_mul,he,hm]
  constructor <;> field_simp <;> ring

lemma three_formula (h : Three (law hd f) A B C) :
    law hd f 1 = d*A+3*(d:ℝ)^2*B+(d:ℝ)^3*C ∧
    law hd f (b₂ d) = d*(A+((d:ℝ)+2)*B+d*C) ∧
    law hd f (b₃ d) = d*(A+3*B+C) := by
  have ht : law hd f (lin (1:Vec d)^3) = law hd f 1 := by
    apply congr_law; intro z hz; simp [lin,coord,show ∑ i,z i = 1 from hz]
  have hm := h.cube (1:Vec d)
  rw [ht] at hm
  simp only [Pi.one_apply,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hm
  have he (i : Fin d) : law hd f (coord i^2) = A+((d:ℝ)+2)*B+d*C := by
    rw [← sum_coord hd f (coord i^2)]
    have eq (j : Fin d) : law hd f (coord i^2*coord j) =
        A*δ i j+B*(1+δ i j+δ i j)+C := by rw [sq,h];simp [δ]
    simp only [eq,sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp [δ];ring
  refine ⟨by linarith only [hm],by simp only [b₂,map_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul],?_⟩
  have hv (i : Fin d) : law hd f (coord i^3) = A+3*B+C := by
    rw [pow_succ,sq,h];simp [δ];ring
  simp only [b₃,map_sum,hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma skew_formula (hd' : 4 ≤ d) (h : Three (law hd f) A B C) :
    d*(3*A+3*d*B) = 3*law hd f (alpha d) := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd'
  have hx : (0:ℝ) < d-1 := by linarith
  obtain ⟨hm,hb,_⟩ := three_formula h
  rw [alpha,center,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,hm,hb]
  field_simp;ring

lemma three_sign (hd' : 4 ≤ d) (hf : ∀ z,0 ≤ f z) (h : Three (law hd f) A B C) :
    0 ≤ B ∧ 0 ≤ C := by
  let i := i₀ hd'
  let j := i₁ hd'
  let k := i₂ hd'
  have hij : i ≠ j := by simp [i,j,i₀,i₁]
  have hik : i ≠ k := by simp [i,k,i₀,i₂]
  have hjk : j ≠ k := by simp [j,k,i₁,i₂]
  have he : law hd f (coord i*coord j*coord k) = C := by
    rw [h];simp [δ,hij.symm,hik.symm,hjk.symm]
  have h₁ : law hd f (coord i*coord i*coord k) = B+C := by rw [h];simp [δ,hik.symm]
  have h₂ : law hd f (coord j*coord j*coord k) = B+C := by rw [h];simp [δ,hjk.symm]
  have ht : 0 ≤ law hd f ((coord i-coord j)^2*coord k) :=
    law_nonneg hd hf (fun z hz => mul_nonneg (sq_nonneg _) (hz k).le)
  rw [show (coord i-coord j)^2*coord k = coord i*coord i*coord k+coord j*coord j*coord k-
      (coord i*coord j*coord k+coord i*coord j*coord k) by ring,map_sub,map_add,map_add,h₁,h₂,he] at ht
  exact ⟨by linarith only [ht],he ▸ law_nonneg hd hf
    (F := coord i*coord j*coord k) (fun z hz => mul_nonneg (mul_nonneg (hz i).le (hz j).le) (hz k).le)⟩

/-- Bound an ordered sample by adjoining a fresh coordinate and dropping
the collision terms. -/
private lemma fresh (hd : 0 < d) (hf : ∀ z,0 ≤ f z) {F : Fun d}
    (hF : ∀ z ∈ positiveCone d,0 ≤ F z) (s : Finset (Fin d)) {t : ℝ}
    (h : ∀ i ∉ s, t ≤ law hd f (F*coord i)) :
    ((d:ℝ)-s.card)*t ≤ law hd f F := by
  have hn (i) (_ : i ∈ Finset.univ) : 0 ≤ law hd f (F*coord i) :=
    law_nonneg hd hf fun z hz => mul_nonneg (hF z hz) (hz i).le
  have hle := sum_le_sum (s := Finset.univ \ s) (f := fun _ => t) fun i hi => h i (mem_sdiff.mp hi).2
  have hsub := hle.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ => hn i hi))
  rw [sum_coord,sum_const,card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (card_le_univ s |>.trans_eq (Fintype.card_fin d))] at hsub
  exact hsub

lemma fourth_sampling (hd' : 4 ≤ d) (hf : ∀ z,0 ≤ f z) (h : Four (law hd f) A B C) :
    0 ≤ B+C ∧ 0 ≤ C ∧
    d*(d-1:ℝ)*(A+2*B+C) ≤ law hd f (b₂ d^2) ∧
    d*(d-1:ℝ)*(d-2:ℝ)*(B+C) ≤ law hd f (b₂ d) ∧
    d*(d-1:ℝ)*(d-2:ℝ)*(d-3:ℝ)*C ≤ law hd f 1 := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd'
  have he (i j : Fin d) (hij : j ≠ i) :
      law hd f (coord i^2*coord j^2) = A+2*B+C := by
    rw [show coord i^2*coord j^2 = coord i*coord j*(coord i*coord j) by ring,h _ _ _ _ hij.symm hij.symm]
    simp [δ,hij,hij.symm];ring
  have hs (i j k : Fin d) (hij : j ≠ i) (hik : k ≠ i) (hjk : k ≠ j) :
      law hd f (coord i^2*coord j*coord k) = B+C := by
    rw [show coord i^2*coord j*coord k = coord i*coord j*(coord i*coord k) by ring,h _ _ _ _ hij.symm hik.symm]
    simp [δ,hij.symm,hik,hjk]
  have hq (i j k l : Fin d) (hij : j ≠ i) (hik : k ≠ i) (hjk : k ≠ j)
      (hil : l ≠ i) (hjl : l ≠ j) (hkl : l ≠ k) :
      law hd f (coord i*coord j*coord k*coord l) = C := by
    rw [mul_assoc (coord i*coord j),h _ _ _ _ hij.symm hkl.symm]
    simp [δ,hik,hjk,hil,hjl]
  have h₁ : 0 ≤ B+C := by
    rw [← hs (i₀ hd') (i₁ hd') (i₂ hd') (by simp [i₀,i₁]) (by simp [i₀,i₂]) (by simp [i₁,i₂])]
    exact law_nonneg hd hf (fun z hz => mul_nonneg (mul_nonneg (sq_nonneg _) (hz _).le) (hz _).le)
  have h₂ : 0 ≤ C := by
    rw [← hq (i₀ hd') (i₁ hd') (i₂ hd') (i₃ hd') (by simp [i₀,i₁]) (by simp [i₀,i₂])
      (by simp [i₁,i₂]) (by simp [i₀,i₃]) (by simp [i₁,i₃]) (by simp [i₂,i₃])]
    exact law_nonneg hd hf (fun z hz => mul_nonneg
      (mul_nonneg (mul_nonneg (hz _).le (hz _).le) (hz _).le) (hz _).le)
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · have hr (i : Fin d) : (d-1:ℝ)*(A+2*B+C) ≤ law hd f (coord i^2*b₂ d) := by
      rw [b₂,Finset.mul_sum,map_sum,← add_sum_erase _ _ (mem_univ i)]
      have h₀ : 0 ≤ law hd f (coord i^2*coord i^2) :=
        law_nonneg hd hf (fun z _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      apply le_add_of_nonneg_of_le h₀
      rw [sum_congr rfl (fun j hj => he i j (mem_erase.mp hj).1),sum_const,card_erase_of_mem
        (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hd,Nat.cast_one]
    have hh := sum_le_sum (s := univ) fun i _ => hr i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← map_sum,← Finset.sum_mul,← b₂,← sq,← mul_assoc] at hh
    exact hh
  · have hr (i : Fin d) : (d-1:ℝ)*((d-2:ℝ)*(B+C)) ≤ law hd f (coord i^2) := by
      rw [show (d-1:ℝ) = (d:ℝ)-({i}:Finset (Fin d)).card by simp]
      apply fresh hd hf (F := coord i^2) (fun z _ => sq_nonneg _) {i}
      intro j hj
      have hij : j ≠ i := by simpa using hj
      have hcard : (({i,j}:Finset (Fin d)).card:ℝ) = 2 := by simp [hij.symm]
      rw [← hcard]
      apply fresh hd hf (F := coord i^2*coord j) (fun z hz => mul_nonneg (sq_nonneg _) (hz j).le) {i,j}
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      exact (hs i j k hij hk.1 hk.2).ge
    have hh := sum_le_sum (s := univ) fun i _ => hr i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← map_sum,← b₂] at hh
    exact (by simpa only [mul_assoc] using hh)
  · simp only [mul_assoc]
    have ht := fresh hd hf (F := 1) (fun _ _ => zero_le_one) ∅ (t := (d-1:ℝ)*((d-2:ℝ)*((d-3:ℝ)*C)))
    simp only [Finset.card_empty,Nat.cast_zero,sub_zero,one_mul] at ht
    apply ht
    intro i _
    have hcard₁ : (({i}:Finset (Fin d)).card:ℝ) = 1 := by simp
    rw [← hcard₁]
    apply fresh hd hf (F := coord i) (fun z hz => (hz i).le) {i}
    intro j hj
    have hij : j ≠ i := by simpa using hj
    have hcard₂ : (({i,j}:Finset (Fin d)).card:ℝ) = 2 := by simp [hij.symm]
    rw [← hcard₂]
    apply fresh hd hf (F := coord i*coord j) (fun z hz => mul_nonneg (hz i).le (hz j).le) {i,j}
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    have hcard₃ : (({i,j,k}:Finset (Fin d)).card:ℝ) = 3 := by
      simp [hij.symm,Ne.symm hk.1,Ne.symm hk.2]
    rw [← hcard₃]
    apply fresh hd hf (F := coord i*coord j*coord k)
      (fun z hz => mul_nonneg (mul_nonneg (hz i).le (hz j).le) (hz k).le) {i,j,k}
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
    exact (hq i j k l hij hk.1 hk.2 hl.1 hl.2.1 hl.2.2).ge

end Sampling

/-! ## The published L6 coefficients -/

/-- The edge-pair bound `B₂` in L6. -/
def edge (d : ℕ) := 2*B₂ d+2/((d-1:ℝ)*(d-2:ℝ))
def incident (d : ℕ) := x d*d/(d-1:ℝ)
def cube (d : ℕ) := 2*(d:ℝ)^2/((d-1:ℝ)*(d-2:ℝ))*(3/(d+2:ℝ)-1/d)

section Bounds
variable (g : Range (d+1) K u) (hd : 4 ≤ d) {A B C : ℝ}

local notation "M" => law g.dpos (derivative g)
local notation "R₀" => regularLink d K
local notation "Q₀" => (regularLink d K*peak d K)

lemma mass_upper : M 1 ≤ Q₀ := by
  have h := deriv_bound g 1 (fun _ _ _ => zero_le_one)
  rw [weight_mass,mul_comm] at h
  exact h

lemma mass_pos : 0 ≤ M 1 := law_nonneg g.dpos (fun z => (derivative_pos g z).le)
  (fun _ _ => zero_le_one)

include hd

lemma cube_abs (h : Three M A B C) : |A| * d ≤ Q₀*x d*cube d := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (0:ℝ) < d := by linarith
  have h₁ : (0:ℝ) < d-1 := by linarith
  have h₂ : (0:ℝ) < d-2 := by linarith
  obtain ⟨hm,hb,hc⟩ := three_formula h
  have hlow : M 1 ≤ d*M (b₂ d) := by
    rw [← smul_eq_mul,← map_smul,← weighted g,← weighted g]
    apply avg_mono
    intro z hz ht
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,b₂_apply]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (spread_nonneg ht)) (derivative_pos g z).le
  have hhi : 2*d*M (b₂ d) ≤ (d:ℝ)^2*M (b₃ d)+M 1 := by
    rw [← smul_eq_mul (2*(d:ℝ)),← smul_eq_mul ((d:ℝ)^2),← map_smul,← map_smul,← map_add,
      ← weighted g,← weighted g]
    apply avg_mono
    intro z hz ht
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,
      ContinuousMap.one_apply,b₂_apply]
    apply mul_le_mul_of_nonneg_left _ (derivative_pos g z).le
    linarith only [sq_nonneg (d*sqNorm z-1),mul_le_mul_of_nonneg_left (b₃_lower hz ht) (sq_nonneg (d:ℝ))]
  have he : A*d*((d-1:ℝ)*(d-2:ℝ)) = (d:ℝ)^2*M (b₃ d)-3*d*M (b₂ d)+2*M 1 := by
    rw [hm,hb,hc];ring
  have ha : |A| * d*((d-1:ℝ)*(d-2:ℝ)) ≤ (d:ℝ)^2*M (b₃ d)-d*M (b₂ d) := by
    rw [show |A| * d*((d-1:ℝ)*(d-2:ℝ)) = |A*d*((d-1:ℝ)*(d-2:ℝ))| by
      rw [abs_mul,abs_mul,abs_of_pos h₀,abs_of_pos (mul_pos h₁ h₂)],he]
    exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlow]⟩
  have hq : M (b₃ d) ≤ 3/(d+2:ℝ)*M (b₂ d) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [tilted_cube g]
  have hl : 0 ≤ 3/(d+2:ℝ)-1/d := by field_simp;linarith
  have hbound := mul_le_mul_of_nonneg_left (tilt_bDeriv g)
    (mul_nonneg (sq_nonneg (d:ℝ)) hl)
  refine le_of_mul_le_mul_right (ha.trans ?_) (mul_pos h₁ h₂)
  calc
    _ ≤ (d:ℝ)^2*(3/(d+2:ℝ)-1/d)*M (b₂ d) := by
      have hdiv : (d:ℝ)^2*(1/d) = d := by field_simp
      linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (d:ℝ)),congrArg (· * M (b₂ d)) hdiv]
    _ ≤ _ := hbound.trans_eq (by unfold x cube;field_simp)

lemma skew_abs (h : Three M A B C) : |3*A+3*d*B| * d ≤ 3*Q₀*x d := by
  have hd₀ : 0 < (d:ℝ) := by positivity
  have hl : 0 ≤ M (alpha d) := by
    rw [← weighted g,← map_zero (avg g.dpos)]
    exact avg_mono _ (fun z hz ht => mul_nonneg (derivative_pos g z).le (alpha_bounds g hd z hz ht).1)
  rw [show |3*A+3*d*B| * d = |d*(3*A+3*d*B)| by
    rw [abs_mul,abs_of_pos hd₀,mul_comm],skew_formula hd h,abs_of_nonneg (by positivity)]
  linarith only [alpha_Dtop g hd]

lemma mixed_bound (h : Three M A B C) :
    0 ≤ B ∧ 2*(d:ℝ)^2*(B-C) ≤ Q₀*(4*incident d) := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : (0:ℝ) < d-1 := by linarith
  have hf := fun z => (derivative_pos g z).le
  obtain ⟨hb,hc⟩ := three_sign hd hf h
  have h₁ : 0 ≤ A+3*B+C := by
    let i := i₀ hd
    have he := h i i i
    simp [δ] at he
    have hn : 0 ≤ M (coord i*coord i*coord i) := law_nonneg _ hf
      (fun z hz => mul_nonneg (mul_nonneg (hz i).le (hz i).le) (hz i).le)
    linarith only [he,hn]
  have h₂ : d*(d-1:ℝ)*(B-C) ≤ M (b₂ d) := by
    rw [(three_formula h).2.1]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h₁,mul_nonneg
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h₀.le) hc]
  refine ⟨hb,le_of_mul_le_mul_right ?_ h₀⟩
  have he := mul_le_mul_of_nonneg_left (h₂.trans (tilt_bDeriv g)) (Nat.cast_nonneg (α := ℝ) d)
  rw [incident,← mul_assoc,mul_assoc (Q₀*4),div_mul_cancel₀ _ h₀.ne',x]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

lemma fourth_bounds (h : Four M A B C) :
    2*A*(d-1:ℝ)*d+4*B*d ≤ Q₀*edge d ∧
    4*B*((d:ℝ)-2)*(d:ℝ)^2+4*C*(d:ℝ)^2 ≤ Q₀*(8*incident d) := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (0:ℝ) < d-1 := by linarith
  have h₂ : (0:ℝ) < d-2 := by linarith
  obtain ⟨hb,hc,hb₂,hb₃,hb₄⟩ := fourth_sampling hd (fun z => (derivative_pos g z).le) h
  have h₃ : (d:ℝ)*(d-3:ℝ)*C ≤ Q₀/((d-1:ℝ)*(d-2:ℝ)) := by
    rw [le_div_iff₀ (mul_pos h₁ h₂)]
    linarith only [hb₄.trans (mass_upper g)]
  constructor
  · rw [edge,mul_add]
    simp only [div_eq_mul_inv] at h₃ ⊢
    linarith only [h₃,hb₂.trans (tilt_sqDeriv g),mul_nonneg
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h₂.le) hb]
  · refine le_of_mul_le_mul_right ?_ h₁
    have he := mul_le_mul_of_nonneg_left (hb₃.trans (tilt_bDeriv g)) (Nat.cast_nonneg (α := ℝ) d)
    have hu := mul_nonneg (mul_nonneg (sq_nonneg (d:ℝ)) h₁.le)
      (mul_nonneg (by linarith : 0 ≤ (d:ℝ)-3) hc)
    rw [incident,← mul_assoc,mul_assoc (Q₀*8),div_mul_cancel₀ _ h₁.ne',x]
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he,hu]

end Bounds

/-! ## L7. Preserve the published normalization before the exponential
multiplier. `peak = n C` and `x = 1/n`, so `omega * peak + H h²` is
exactly the cost `n C P` in both coefficients. -/

def slopeLoss (d : ℕ) (K u : ℝ) :=
  (1-2*ExteriorHigh.a (d+1) K-1/d)*gap (d+1) K u

def coeff₂ (d : ℕ) (K h : ℝ) := 1+4*h*ExteriorHigh.a (d+1) K
def coeff₃ (d : ℕ) (u h : ℝ) := 2*h+2*ExteriorHigh.a (d+1) u*h^2

def omega (d : ℕ) (K u h r : ℝ) :=
  max 0 (h^2*(slopeLoss d K u-r/peak d K)-4*h*gap (d+1) K u)

def cost (d : ℕ) (K u h H r : ℝ) := omega d K u h r*peak d K+H*h^2

def variance (d : ℕ) (K u h H r : ℝ) :=
  coeff₂ d K h*peak d K*x d*g₀ d K-cost d K u h H r*x d-
    coeff₃ d u h*peak d K*x d*cube d*width (d+1) K u-h^2/4*peak d K*edge d

def rows (d : ℕ) (K u h H r : ℝ) :=
  coeff₂ d K h*peak d K*(w d K-x d)-cost d K u h H r-
    coeff₃ d u h*peak d K*drift (d+1) K u-(8*h+2*h^2)*peak d K*incident d

def cross (d : ℕ) (K u h : ℝ) := 3*peak d K*x d*coeff₃ d u h*s (d+1) K

/-- All inputs are scalar, and no regular integral is a test. The variable
`r` is the entropy shift `g C L y`; `u-K` is `D y`. -/
structure Bounds (d : ℕ) (K u : ℝ) (k : Coeff) (h H r : ℝ) : Prop where
  dim : 4 ≤ d
  trial : k.P = .entropy h H r
  slope : 0 ≤ h
  charge : 0 ≤ H
  shift : 0 ≤ r
  loss : 0 ≤ slopeLoss d K u
  base : k.L ≤ 1+r-peak d K*slopeLoss d K u
  sigma : k.Lσ ≤ variance d K u h H r
  rho : k.Lρ*(d+1:ℕ) ≤ rows d K u h H r
  mixed : cross d K u h ≤ k.J

section Transfer
variable {k : Coeff} {h H r : ℝ} (p : Bounds d K u k h H r) (g : Range (d+1) K u)
local notation "M" => law g.dpos (derivative g)
local notation "W₀" => law g.dpos (weight g)
local notation "N" => (d+1:ℕ)
local notation "R₀" => regularLink d K
local notation "Q₀" => (regularLink d K*peak d K)

include g in
lemma gap_nonneg : 0 ≤ gap N K u := by
  have hp := g.dpos
  rw [gap,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact div_nonneg (sub_nonneg.mpr g.order) (by positivity)

lemma gap_eq : ExteriorHigh.a N u-ExteriorHigh.a N K = gap N K u := by
  rw [ExteriorHigh.a,ExteriorHigh.a,gap,← sub_div];ring

include g in
lemma offset_le {z : Vec d} (hz : z ∈ positiveCone d) (ht : total z = 1) :
    -slopeLoss d K u ≤ offset d K u z := by
  have hb := sub_nonneg.mpr (b₂_bounds g.dpos hz ht).1
  have hq := gap_nonneg g
  have he : offset d K u z = -slopeLoss d K u+gap N K u^2+gap N K u*(sqNorm z-1/d) := by
    unfold offset slopeLoss regularZ sqNorm
    rw [← gap_eq];ring
  rw [he]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (mul_nonneg hq hb)

include p g

lemma Bounds.base_bound : R₀*k.L ≤ uniform (weight g + Weights.shift g k.P) := by
  rw [p.trial,← mass g,← avg_eq g.dpos,mul_comm _ k.L,← smul_eq_mul k.L,← map_smul]
  apply avg_mono
  intro z hz ht
  have h₁ := mul_le_mul_of_nonneg_right p.base (weight_pos g z).le
  have h₂ := mul_le_mul_of_nonneg_left (offset_le g hz ht) (derivative_pos g z).le
  have h₃ := mul_le_mul_of_nonneg_left (deriv_le g z hz ht) p.loss
  change k.L*weight g z ≤ weight g z+(derivative g z*offset d K u z+r*weight g z)
  linarith only [h₁,h₂,h₃]

lemma Bounds.second_lower {z : Vec d} (hz : z ∈ positiveCone d) (ht : total z = 1) :
    coeff₂ d K h*derivative g z-cost d K u h H r*weight g z ≤ second g k.P 0 z := by
  have hp := peak_pos g
  have hd := (derivative_pos g z).le
  have hw := (weight_pos g z).le
  have hc := deriv_le g z hz ht
  have hr : r/peak d K*derivative g z ≤ r*weight g z := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hc p.shift]
  have hq := mul_le_mul_of_nonneg_left (offset_le g hz ht) hd
  have hω : h^2*(slopeLoss d K u-r/peak d K)-4*h*gap N K u ≤ omega d K u h r :=
    le_max_right _ _
  have h₁ := mul_le_mul_of_nonneg_right hω hd
  have h₂ := mul_le_mul_of_nonneg_left hc (show 0 ≤ omega d K u h r from le_max_left _ _)
  rw [p.trial,coeff₂,cost]
  change _ ≤ h^2*(derivative g z*offset d K u z+r*weight g z)+
    (1+2*ExteriorHigh.a N u*(2*h)-0+0*(1-2*s N K-ExteriorHigh.a N u))*derivative g z-H*h^2*weight g z
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hr (sq_nonneg h),
    mul_le_mul_of_nonneg_left hq (sq_nonneg h),congrArg (fun a => 4*h*a*derivative g z) (gap_eq (d := d) (u := u) (K := K))]

lemma Bounds.second_test {F : Fun d} (hf : ∀ z ∈ positiveCone d,total z = 1 → 0 ≤ F z) :
    coeff₂ d K h*M F-cost d K u h H r*W₀ F ≤ law g.dpos (second g k.P 0) F := by
  rw [← weighted g,← weighted g,← weighted g,← smul_eq_mul (coeff₂ d K h),← smul_eq_mul (cost d K u h H r),
    ← map_smul,← map_smul,← map_sub]
  apply avg_mono
  intro z hz ht
  simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.mul_apply,ContinuousMap.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right (p.second_lower g hz ht) (hf z hz ht)]

lemma Bounds.pos : 0 ≤ coeff₂ d K h ∧ 0 ≤ coeff₃ d u h ∧ 0 ≤ cost d K u h H r := by
  have h₁ := g.pos
  have h₂ := g.pos.trans_le g.mono
  have h₃ := p.slope
  have h₄ := p.charge
  have h₅ := peak_pos g
  have h₆ : 0 ≤ omega d K u h r := le_max_left _ _
  unfold coeff₂ coeff₃ cost
  exact ⟨by positivity,by positivity,by positivity⟩

lemma Bounds.two_bounds {A B : ℝ} (hs : Two (law g.dpos (second g k.P 0)) A B) :
    R₀*(coeff₂ d K h*peak d K*x d*g₀ d K-cost d K u h H r*x d) ≤ d*A ∧
    R₀*(coeff₂ d K h*peak d K*(w d K-x d)-cost d K u h H r) ≤ (d:ℝ)^2*B := by
  obtain ⟨hc,_,hP⟩ := p.pos g
  obtain ⟨ha,hb⟩ := two_formula p.dim hs
  rw [ha,hb]
  constructor
  · have he := p.second_test g (F := alpha d) fun z hz ht => (alpha_bounds g p.dim z hz ht).1
    linarith only [he,mul_le_mul_of_nonneg_left (alpha_floor g p.dim) hc,
      mul_le_mul_of_nonneg_left (alpha_top g p.dim) hP]
  · have he := p.second_test g (F := 1-alpha d) fun z hz ht =>
      sub_nonneg.mpr (alpha_bounds g p.dim z hz ht).2
    have ha' : 0 ≤ W₀ (alpha d) := by
      rw [← weighted g,← map_zero (avg g.dpos)]
      exact avg_mono _ fun z hz ht => mul_nonneg (weight_pos g z).le (alpha_bounds g p.dim z hz ht).1
    rw [map_sub,map_sub,weight_mass] at he
    linarith only [he,mul_le_mul_of_nonneg_left (tilt_mass g) hc,
      mul_le_mul_of_nonneg_left (alpha_Dtop g p.dim) hc,mul_nonneg hP ha']

private lemma Bounds.budget {i : Index} (hi : i.Matches g k.P) (ht : i.t = 0) :
    R₀*k.Lσ ≤ i.variance d K u k.P ∧ R₀*k.Lρ*N ≤ i.rows d K u k.P ∧
    i.mixed d u k.P*s N K ≤ R₀*k.J := by
  have hm := mass_nonneg g
  have hh := p.slope
  have hn : 0 ≤ (d:ℝ) := by positivity
  have hw : 0 ≤ width N K u := add_nonneg (sub_nonneg.mpr (g.mono.trans g.lt_one.le)) (sqrt_nonneg _)
  have hd : 0 ≤ drift N K u := add_nonneg (sqrt_nonneg _) (gap_nonneg g)
  have hs : 0 ≤ s N K := by
    rw [s,sub_nonneg,div_le_one (by positivity)]
    exact g.order.trans g.upper.le
  have hc := (p.pos g).2.1
  have htwo := hi.two
  rw [ht] at htwo
  obtain ⟨h₁,h₂⟩ := p.two_bounds g htwo
  obtain ⟨h₃,h₄⟩ := mixed_bound g p.dim hi.three
  obtain ⟨h₅,h₆⟩ := fourth_bounds g p.dim hi.four
  have hcube := cube_abs g p.dim hi.three
  have hmean : |i.mean d| ≤ Q₀ := by
    have he : i.mean d = M 1 := by
      rw [Index.mean,(three_formula hi.three).1]
    rw [he,abs_of_nonneg (mass_pos g)]
    exact mass_upper g
  have hskew : |i.skew d| * d ≤ 3*Q₀*x d := skew_abs g p.dim hi.three
  have he : i.cubeCoeff N u k.P = coeff₃ d u h := by
    rw [Index.cubeCoeff,ht,p.trial,Weights.slope,square,sub_zero,coeff₃]
  have hσ := mul_le_mul_of_nonneg_left p.sigma hm
  have hρ := mul_le_mul_of_nonneg_left p.rho hm
  have hJ := mul_le_mul_of_nonneg_left p.mixed hm
  unfold variance at hσ
  unfold rows at hρ
  unfold cross at hJ
  rw [Index.variance,Index.rows,Index.mixed,he,abs_mul,abs_mul,abs_mul,abs_of_nonneg hc]
  simp only [Index.quadTerm,p.trial,Weights.slope,square,mul_zero,sub_zero,zero_add]
  refine ⟨?_,?_,?_⟩
  · linarith only [hσ,h₁,mul_le_mul_of_nonneg_left hcube (mul_nonneg hc hw),
      mul_le_mul_of_nonneg_left h₅ (sq_nonneg h),mul_nonneg (mul_nonneg hh hn) h₃]
  · linarith only [hρ,h₂,mul_le_mul_of_nonneg_left hmean (mul_nonneg hc hd),
      mul_le_mul_of_nonneg_left h₄ hh,mul_le_mul_of_nonneg_left h₆ (sq_nonneg h)]
  · linarith only [hJ,mul_le_mul_of_nonneg_left hskew (mul_nonneg hc hs)]

/-- L7 with the exact tensor contractions of the regular link. -/
theorem Bounds.link : Nonempty (Weights.Link g k) := by
  have h := matches_index p.dim g k.P (t := 0) le_rfl
  obtain ⟨h₁,h₂,h₃⟩ := p.budget g h rfl
  exact ⟨⟨_,h,p.base_bound g,h₁,h₂,h₃⟩⟩

end Transfer

/-! ## Scalar interface in the normalization of L7 -/

def C (d : ℕ) (K : ℝ) := peak d K*x d
def P (d : ℕ) (K u h H r : ℝ) := omega d K u h r+H*h^2*x d/C d K
def G₁ (d : ℕ) (K u h H r : ℝ) :=
  coeff₂ d K h*g₀ d K-coeff₃ d u h*(width (d+1) K u*cube d)-
    P d K u h H r-h^2*(d+1:ℝ)*edge d/4
def G₂ (d : ℕ) (K u h H r : ℝ) :=
  coeff₂ d K h*(w d K-x d)-coeff₃ d u h*drift (d+1) K u-
    (8*h+2*h^2)*incident d-P d K u h H r
def J₀ (d : ℕ) (K u h : ℝ) := 3*coeff₃ d u h*s (d+1) K

section Published
variable {h H r : ℝ} (g : Range (d+1) K u)

lemma C_eq (hd : 0 < d) : C d K = D (d+1)^3/(2*s (d+1) K*(K/(d+1:ℝ))) := by
  rw [C,peak,x,scale,eta,ExteriorHigh.a,D,s,Nat.cast_add,Nat.cast_one]
  have he : (d:ℝ)+1-1 = d := by ring
  rw [he]
  rw [show 1-(K-1)/d = (((d:ℝ)+1)-K)/d by field_simp; ring,
    show (K-1)/d+1/d = K/d by ring,
    show 1-K/(d+1:ℝ) = ((d+1:ℝ)-K)/(d+1:ℝ) by field_simp]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

lemma loss_eq (hd : 0 < d) :
    slopeLoss d K u = ((2*s (d+1) K-1)/D (d+1))*gap (d+1) K u := by
  rw [slopeLoss,s,D,ExteriorHigh.a,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  congr 1
  field_simp; ring

lemma moment_ratio (hd : 4 ≤ d) :
    r₁ d = (1+5*x d-12*x d^2)/((d:ℝ)*(1+x d)*(1+2*x d)) ∧
    m₁ d/r₁ d = ((1-4*x d^2)*(1+x d))/(1+5*x d-12*x d^2) := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hi : 0 < (d:ℝ) := by linarith
  have he := (center_pos hd).1
  have hs : 0 < x d := by unfold x;positivity
  have ht : r₁ d = (1+5*x d-12*x d^2)/((d:ℝ)*(1+x d)*(1+2*x d)) := by
    unfold r₁
    rw [div_eq_div_iff he.ne' (by positivity)]
    unfold B₂ m₁ x
    field_simp
    ring
  refine ⟨ht,?_⟩
  rw [ht,div_div_eq_mul_div]
  congr 1
  unfold m₁ x
  field_simp
  ring

/-- Equivalent positive-power form of the two Jensen bounds used by the
published scalar tests. -/
lemma g₀_eq (hd : 4 ≤ d) (hK : 0 < K) :
    let W := (1-4*x d^2)*(1+x d)/(1+5*x d-12*x d^2)
    let t := 1+x d*((1+5*x d-12*x d^2)/((K/(d+1:ℝ))*(1+x d)*(1+2*x d)))
    g₀ d K = 1/((1-W)*t^(((d:ℝ)+2)/2)+W*t) := by
  dsimp only
  have h₀ : 0 < (d:ℝ) := by positivity
  have hη : eta d K = K/d := by
    rw [eta,ExteriorHigh.a,Nat.cast_add,Nat.cast_one,add_sub_cancel_right];ring
  let t := 1+1/eta d K*r₁ d
  have ht : 0 < t := by
    have hr := (center_pos hd).2
    unfold t;rw [hη];positivity
  have h₁ : t = 1+x d*((1+5*x d-12*x d^2)/((K/(d+1:ℝ))*(1+x d)*(1+2*x d))) := by
    unfold t
    have hx : 0 < x d := by unfold x;positivity
    rw [hη,(moment_ratio hd).1]
    congr 1
    field_simp
    unfold x
    field_simp
  rw [← h₁,← (moment_ratio hd).2,g₀,upperMass]
  let W := m₁ d/r₁ d
  change t^(-(d:ℝ)/2-1)/(1-W*(1-t^(-(d:ℝ)/2))) = 1/((1-W)*t^(((d:ℝ)+2)/2)+W*t)
  have he : (1-W)*t^(((d:ℝ)+2)/2)+W*t = (1-W*(1-t^(-(d:ℝ)/2)))*t^(((d:ℝ)+2)/2) := by
    have hh : t^(-(d:ℝ)/2)*t^(((d:ℝ)+2)/2) = t := by
      rw [← rpow_add ht,show -(d:ℝ)/2+((d:ℝ)+2)/2 = 1 by ring,rpow_one]
    linarith only [congrArg (W*·) hh]
  rw [he,show -(d:ℝ)/2-1 = -(((d:ℝ)+2)/2) by ring,rpow_neg ht.le,one_div,mul_inv,div_eq_mul_inv,mul_comm]

include g

lemma cost_eq (h H r : ℝ) : peak d K*P d K u h H r = cost d K u h H r := by
  have hp := peak_pos g
  have hx : 0 < x d := by unfold x;positivity
  rw [P,cost,C,mul_add]
  field_simp

lemma variance_eq (h H r : ℝ) : C d K*G₁ d K u h H r = variance d K u h H r := by
  rw [C,G₁,variance,← cost_eq g]
  have he : x d*((d:ℝ)+1) = 1 := div_mul_cancel₀ _ (by positivity)
  linarith only [congrArg (fun a => peak d K*h^2*edge d*a) he]

lemma rows_eq (h H r : ℝ) : C d K*G₂ d K u h H r*(d+1:ℕ) = rows d K u h H r := by
  rw [C,mul_right_comm,mul_assoc (peak d K),Nat.cast_add,Nat.cast_one,
    show x d*((d:ℝ)+1) = 1 from div_mul_cancel₀ _ (by positivity),G₂,rows,← cost_eq g]
  ring

end Published

/-- L4 and L7, with no simplex moments or function inequalities left to
test. `r` is the shift of the entropy trial, not the cap radius. -/
structure Inputs (d : ℕ) (K u : ℝ) (k : Coeff) : Prop where
  dim : 4 ≤ d
  loss : 0 ≤ slopeLoss d K u
  checks : ∃ h H r : ℝ, k.P = .entropy h H r ∧ Entropy.Test (d+1) K h H ∧ 0 ≤ r ∧
    k.L ≤ 1+r-peak d K*slopeLoss d K u ∧ k.Lσ ≤ C d K*G₁ d K u h H r ∧
    k.Lρ ≤ C d K*G₂ d K u h H r ∧ C d K*J₀ d K u h ≤ k.J

namespace Inputs
variable {k : Coeff}

theorem valid (p : Inputs d K u k) (_g : Range (d+1) K u) : k.P.Valid (d+1) K := by
  obtain ⟨h,H,r,hk,he,_⟩ := p.checks
  rw [hk];exact he.valid r

theorem link (p : Inputs d K u k) (g : Range (d+1) K u) : Nonempty (Weights.Link g k) := by
  obtain ⟨h,H,r,hk,he,hr,hL,hσ,hρ,hJ⟩ := p.checks
  have hH : 0 ≤ H := by
    rcases he.charge with ⟨_,hc⟩|⟨j,_,hc⟩
    · linarith only [hc,mul_nonneg he.nonneg he.right]
    · linarith only [hc,Nat.cast_nonneg (α := ℝ) j]
  rw [variance_eq g] at hσ
  have hrow := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) (d+1))
  rw [rows_eq g] at hrow
  have hj : cross d K u h ≤ k.J := by
    rw [cross]
    rw [C,J₀] at hJ
    linarith only [hJ]
  exact Bounds.link (h := h) (H := H) (r := r)
    ⟨p.dim,hk,he.nonneg,hH,hr,p.loss,hL,hσ,hrow,hj⟩ g

end Inputs
end SphericalCovering.ExteriorHigh.Weights.LinkBounds
end
