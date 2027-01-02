module

public import ChartEarlySharpSlopes
public import ChartEarlySharpCells

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp.Band
open Real Set ChartConcentration ChartFixed Concentration ChartMesh ChartProjection
open FixedBox (nat nat_at point point_at)

/-! The exit reference is unchanged, so the four checked meshes apply
again. All four new dimensions share one mean error and one squared mass;
only the price line and the displacement rounding depend on dimension. -/

def drift : ℕ → ℤ
  | 42 => 1227000000
  | 43 => 1211000000
  | 44 => 1197000000
  | _ => 1183000000

def candidate (n : ℕ) : Cell :=
  ⟨site n,6002500000000,((limits n).cap:ℤ)*1000000000-((limits n).slope:ℤ)*1250000000,
    117500000000,9520000000,drift n⟩

def tests (n : ℕ) (p : Cell) :=
  p.pass n && le (((nat (limits n).slope).mul (p.tail n)).mul (point 6003750000000).sq)
    (((nat n).mul (p.C n)).mul (p.h n).sq) &&
  le (point 2900000000000) (((p.C n).mul (p.h n).sq).mul (p.slope n))

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

variable {n : ℕ} {r K u ρ : ℝ}

lemma pass (hn : 42 ≤ n) (hu : n ≤ 45) : tests n (candidate n) = true := by
  interval_cases n <;> decide +kernel

noncomputable section

private lemma mass (s : Reference n) (hq : 2.9 ≤ s.Q) :
    s.eta 0.1175 < 1 ∧ s.fSq 0.1175/s.Q+s.eta 0.1175 ≤ 1 ∧ s.fSq 0.1175 ≤ 0.1188 := by
  have hη : s.eta 0.1175 ≤ 0.202 := by
    rw [Reference.eta,div_le_iff₀ s.hpos,sqrt_le_iff,div_le_iff₀ s.curvature_pos]
    unfold Reference.Q at hq
    exact ⟨by have := s.hpos; positivity,by linarith only [hq,mul_nonneg (sq_nonneg s.h) s.knonneg]⟩
  have h₁ : s.step 0.1175 (s.eta 0.1175) ≤ 0.0128 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (mul_pos (mul_pos (by norm_num) s.Q_pos)
      (by linarith))).mpr ?_)
    linarith only [mul_le_mul (by linarith only [hq] : 11.6 ≤ 4*s.Q)
      (sub_le_sub_left hη 1) (by norm_num) (by linarith only [hq])]
  have h₂ : s.step 0.1175 (s.step 0.1175 (s.eta 0.1175)) ≤ 0.0103 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (mul_pos (mul_pos (by norm_num) s.Q_pos)
      (by linarith))).mpr ?_)
    linarith only [mul_le_mul (by linarith only [hq] : 11.6 ≤ 4*s.Q)
      (sub_le_sub_left h₁ 1) (by norm_num) (by linarith only [hq])]
  have hf : s.fSq 0.1175 ≤ 0.1188 := by
    rw [Reference.fSq,div_le_iff₀ (by linarith only [h₂])]; linarith only [h₂]
  have hw : s.fSq 0.1175/s.Q ≤ 0.05 := (div_le_iff₀ s.Q_pos).mpr (by linarith only [hf,hq])
  exact ⟨by linarith,by linarith,hf⟩

variable (hn : 42 ≤ n) (hu : n ≤ 45)
include hn hu

private lemma budget (s : Reference n) (hK : K ∈ Icc (2401/400:ℝ) (4803/800))
    (hd : slope n*s.ψ⁻¹*(4803/800)^2 ≤ n*s.C*s.h^2)
    (hb : (apex n-slope n/800)*s.ψ⁻¹-n+n*s.C*s.h*(s.h/(2401/400)-s.l) ≤ 0.1175) :
    s.budget K ≤ 0.1175 := by
  have hk : 0 < K := by linarith only [hK.1]
  have hs : 0 < s.ψ := s.ψpos
  have hv : slope n*s.ψ⁻¹*(K*(2401/400)) ≤ n*s.C*s.h^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold slope; positivity)) hd
    rw [sq]
    exact mul_le_mul hK.2 (by norm_num) (by norm_num) (by norm_num)
  have hm : slope n*s.ψ⁻¹*(K-2401/400) ≤ n*s.C*s.h*(s.h/(2401/400)-s.h/K) := by
    have hh := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hK.1)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < K*(2401/400))
    rw [mul_assoc ((n:ℝ)*s.C*s.h),sub_mul,show s.h/K*(K*(2401/400)) = s.h*(2401/400) by field_simp]
    linarith only [hh]
  have hp := mul_le_mul_of_nonneg_right (price_bound hn hu hK) (inv_nonneg.mpr hs.le)
  rw [Reference.budget,div_eq_mul_inv]
  linarith only [hb,hp,hm]

lemma coverage : (n:ℝ)*val (drift n) ≤ 6.057-4803/800 := by
  interval_cases n <;> norm_num [val,drift,FixedBox.S]

omit hn hu in
private lemma measured (p : Cell) (h : Initial n r) (ht : h.t = p.t)
    (a : tests n p = true) :
    2.9 ≤ h.ref.Q ∧ (limits n).slope*h.ref.ψ⁻¹*(4803/800)^2 ≤ n*h.ref.C*h.ref.h^2 ∧
    val p.price*h.ref.ψ⁻¹-n+n*h.ref.C*h.ref.h*(h.ref.h/val p.K-h.ref.l) ≤ val p.delta ∧
    h.ref.b*val p.delta/h.ref.C ≤ (val p.error)^2 ∧
    ((√(val p.delta/h.ref.C)+√(n:ℝ)*val p.error)/(n*h.ref.l))^2 ≤ val p.drift := by
  simp only [tests,Cell.pass,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hv⟩,hz⟩,_⟩,hb⟩,_⟩,hm⟩,hg⟩,hd⟩,hq⟩ := a
  have hi := ChartExitGrid.ref_mem h
  have hh : (p.h n).Contains h.ref.h := by
    change (p.h n).Contains (exitH (n-1) h.t)
    rw [ht] at hi ⊢
    have h' := (ChartFixed.pair hv).1
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h'
    exact fun _ => h'.mean hi
  have hH : (p.H n).Contains (exitH n h.t) := by
    rw [ht] at hi ⊢
    have h' := (ChartFixed.pair hv).2
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h'
    exact fun _ => h'.mean hi
  have hc : p.c.Contains h.t := by
    rw [ht]; simpa only [Cell.c,Cell.t,Int.cast_natCast,Nat.cast_ofNat] using grid_at 2000 p.site
  have h₀ : (mean (n-1) 2000 0).Contains (exitH (n-1) 0) := by
    have h' := (ChartFixed.pair hz).1
    norm_num at h'
    exact fun _ => h'.mean (by norm_num)
  have he : (p.ell n).Contains h.ref.l :=
    hh.mul (one.sub (((((nat_at n).sub one).div (nat_at n)).mul hc).div hH))
  have hs : (p.slope n).Contains h.ref.b :=
    ((one.div (nat_at n)).sub (hH.mul he)).div (hH.mul (hh.sub hc))
  have hm' : (p.C n).Contains h.ref.C := one.div ((hh.sub hc).mul (he.add (hh.mul hs)))
  have hp : (p.tail n).Contains (h.ref.ψ⁻¹) := by
    change (p.tail n).Contains ((exitPsi n h.t)⁻¹)
    rw [psi_inv h.dim h.ht]
    exact ((pow_at (one.sub hc.sq).sqrt _).mul h₀).div (two.mul hh)
  have hq' : 2.9 ≤ h.ref.Q := by
    have hd := le_sound hq (point_at 2900000000000) ((hm'.mul hh.sq).mul hs)
    norm_num [FixedBox.S] at hd ⊢; exact hd
  have hd' := le_sound hd (((nat_at (limits n).slope).mul hp).mul (point_at 6003750000000).sq)
    (((nat_at n).mul hm').mul hh.sq)
  have hb' := le_sound hb ((((point_at p.price).mul hp).sub (nat_at n)).add
    ((((nat_at n).mul hm').mul hh).mul ((hh.div (point_at p.K)).sub he))) (point_at p.delta)
  have h₁ := le_sound hm ((hs.mul (point_at p.delta)).div hm') (point_at p.error).sq
  have hgap := le_sound hg ((((point_at p.delta).div hm').sqrt.add
    ((nat_at n).sqrt.mul (point_at p.error))).div ((nat_at n).mul he)).sq (point_at p.drift)
  refine ⟨hq',?_,hb',h₁,hgap⟩
  norm_num [FixedBox.S] at hd' ⊢; exact hd'

omit hn hu in
private lemma price_cast (c s : ℕ) :
    val ((c:ℤ)*1000000000-(s:ℤ)*1250000000) = c/1000-(s:ℝ)/800 := by
  unfold val FixedBox.S
  push_cast; ring

omit hn hu in
private lemma params (h : Initial n r) (ht : h.t = (candidate n).t)
    (a : tests n (candidate n) = true) :
    2.9 ≤ h.ref.Q ∧ slope n*h.ref.ψ⁻¹*(4803/800)^2 ≤ n*h.ref.C*h.ref.h^2 ∧
    (apex n-slope n/800)*h.ref.ψ⁻¹-n+n*h.ref.C*h.ref.h*(h.ref.h/(2401/400)-h.ref.l) ≤ 0.1175 ∧
    h.ref.b*0.1175/h.ref.C ≤ 0.00952^2 ∧
    ((√(0.1175/h.ref.C)+√(n:ℝ)*0.00952)/(n*h.ref.l))^2 ≤ val (drift n) := by
  have hm := measured _ h ht a
  rw [show val (candidate n).price = apex n-slope n/800 from price_cast _ _,
    show val (candidate n).K = 2401/400 by norm_num [candidate,val,FixedBox.S],
    show val (candidate n).delta = 0.1175 by norm_num [candidate,val,FixedBox.S],
    show val (candidate n).error = 0.00952 by norm_num [candidate,val,FixedBox.S]] at hm
  exact hm

omit hn hu in
private lemma gap_formula (z : Initial n r) :
    z.gap = ((√(z.Δ/z.ref.C)+√(n:ℝ)*z.e)/(n*z.ref.l))^2 := by
  rw [Initial.gap,displacement,add_zero,one_pow,sub_self,mul_zero,add_zero]

omit hn hu in
private lemma update (h : Initial n r)
    (hb₀ : h.ref.budget (capParameter n r) ≤ 0.1175)
    (hq : 2.9 ≤ h.ref.Q) (he : h.ref.b*0.1175/h.ref.C ≤ 0.00952^2) :
    ∃ z : Initial n r, z.t = h.t ∧ z.ref = h.ref ∧ z.Δ = 0.1175 ∧ z.e = 0.00952 := by
  obtain ⟨hη,hcost,_⟩ := mass h.ref hq
  let z : Initial n r := { h with
    Δ := 0.1175
    e := 0.00952
    positive := by norm_num
    checks := ⟨hb₀,hη,Or.inl ⟨hcost,he⟩⟩ }
  exact ⟨z,rfl,rfl,rfl,rfl⟩

omit hn hu in
private lemma revised (h : Initial n r) (hq' : 2.9 ≤ h.ref.Q)
    (hb₀ : h.ref.budget (capParameter n r) ≤ 0.1175) (he : h.ref.b*0.1175/h.ref.C ≤ 0.00952^2)
    (hgap : ((√(0.1175/h.ref.C)+√(n:ℝ)*0.00952)/(n*h.ref.l))^2 ≤ val (drift n)) :
    ∃ z : Initial n r, z.t = h.t ∧ z.Δ = 0.1175 ∧ z.e = 0.00952 ∧
      z.ref.fSq z.Δ ≤ 0.1188 ∧ z.gap ≤ val (drift n) := by
  obtain ⟨z,hz,href,hΔ,he'⟩ := update h hb₀ hq' he
  refine ⟨z,hz,hΔ,he',?_,?_⟩
  · rw [href,hΔ]
    exact (mass h.ref hq').2.2
  · rw [gap_formula,href,hΔ,he']
    exact hgap

omit hn hu in
private lemma site_eq : (cell n).t = (candidate n).t := by
  change (site n:ℝ)/2000 = _
  rfl

private lemma revised_budget (hK : capParameter n r ∈ Icc (2401/400:ℝ) (4803/800))
    (h : Initial n r) (ht : h.t = (candidate n).t)
    (a : tests n (candidate n) = true) :
    ∃ z : Initial n r, z.t = h.t ∧ z.Δ = 0.1175 ∧ z.e = 0.00952 ∧
      z.ref.fSq z.Δ ≤ 0.1188 ∧ z.gap ≤ val (drift n) := by
  have e := params h ht a
  have hb := budget hn hu h.ref hK e.2.1 e.2.2.1
  exact revised h e.1 hb e.2.2.2.1 e.2.2.2.2

theorem tighten (hK : capParameter n r ∈ Icc (2401/400:ℝ) (4803/800))
    (h : Initial n r) (ht : h.t = (cell n).t) :
    ∃ z : Initial n r, z.t = (cell n).t ∧ z.Δ = 0.1175 ∧ z.e = 0.00952 ∧
      z.ref.fSq z.Δ ≤ 0.1188 ∧ z.gap ≤ val (drift n) := by
  rw [← ht]
  exact revised_budget hn hu hK h (ht.trans site_eq) (pass hn hu)

omit hn hu in
private lemma rescale {s : Reference n} {F : ℝ → ℝ} {a e e' : ℝ}
    (h : Charge s F a 0.306 e) (he : 0 ≤ e')
    (hcost : e^2*0.1188 ≤ e'^2*0.306) : Charge s F a 0.1188 e' := by
  obtain ⟨D,x,hd,hm,ht⟩ := h.budget
  refine ⟨he,D,x,?_,hm,ht⟩
  linarith only [hd,hcost]

open ExitMesh (frame data data42 data43 data44 data45 hull start)

variable {h : Initial n r}

lemma charges (ht : h.t = (cell n).t) (hb : u ∈ Icc (6:ℝ) 6.057) :
    Charges h u (ChartHighTree.atGrid (start n)) 0.1188 0.00037386 0.046732 0.056078 0.008101 := by
  have ht' : u ∈ Icc (6:ℝ) 6.09 := ⟨hb.1,by linarith only [hb.2]⟩
  obtain ⟨hk,hl,ht,hj⟩ := ExitMesh.charges (by omega) hu ht ht'
  exact ⟨rescale hk (by norm_num) (by norm_num),rescale hl (by norm_num) (by norm_num),
    rescale ht (by norm_num) (by norm_num),rescale hj (by norm_num) (by norm_num)⟩

def costs (n : ℕ) : ChartRadiusBox.Box :=
  let j := (n:ℝ)-42
  ⟨0.129+0.0032*j,-1.19,0.269+0.0034*j,0.608+0.0074*j,1.042+0.0127*j,0.0666⟩

lemma components (K : ℝ) :
    Components n (hull n K) (costs n) 0.00952 0.00037386 0.046732 0.056078 0.008101 := by
  have hv : nu n ≤ 1.4 := by interval_cases n <;> rw [nu,sqrt_le_iff] <;> norm_num
  have hk : 0.05386-0.00063*((n:ℝ)-42) ≤ √(hull n K).k₁.lo := by
    apply le_sqrt_of_sq_le
    interval_cases n <;> norm_num [hull,frame,data,data42,data43,data44,data45,ChartFixed.box,FixedBox.S]
  have hp : 0 < √(hull n K).k₁.lo := by
    exact lt_of_lt_of_le (by linarith only [show (n:ℝ) ≤ 45 by exact_mod_cast hu]) hk
  constructor
  all_goals try rw [div_le_iff₀ (by positivity)]
  all_goals interval_cases n <;>
    norm_num [hull,frame,data,data42,data43,data44,data45,ChartFixed.box,costs,FixedBox.S] at hv hk ⊢
  all_goals linarith only [hv,hk]

/-- Uniform schedule for the first signed row, with the same 0.03
increment from the n=41 comparison. -/
def small (n : ℕ) : ℝ := 1.18+0.03*((n:ℝ)-41)

def outer (n : ℕ) : ℝ := 1.22+0.025*((n:ℝ)-42)

omit hn hu in
private lemma row {σ R : ℝ} (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ (n:ℝ)-2) (hp : 0 < σ)
    (hb : σ^2+2*(costs n).a₄*σ ≤ 2-1.415*(costs n).a₁-
      (costs n).a₂*ρ^2-(costs n).a₃*ρ-ρ^2/n)
    (hc : (costs n).a₅*σ+(costs n).a₆*ρ ≤ R*σ^2) : Row (costs n) n ρ ρ 1.415 σ R := by
  have hd : 0 < (n:ℝ) := by linarith only [hr',sq_nonneg ρ]
  refine ⟨hr,by norm_num,?_,hp,?_,hc⟩
  · have h := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)-ρ^2 by linarith)
      (show (n:ℝ)-ρ^2 ≤ n by linarith [sq_nonneg ρ]) 2
    nlinarith only [h,sq_nonneg (n:ℝ)]
  · refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_max_left _ _)) hd.le) le_rfl)
    have h := mul_le_mul_of_nonneg_left hb hd.le
    rw [mul_sub (n:ℝ) _ (ρ^2/n),mul_div_cancel₀ _ hd.ne'] at h
    linarith only [h]

lemma small_row (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ (n:ℝ)-2) (ht : ρ ≤ 0.04) :
    Row (costs n) n ρ ρ 1.415 (0.867-0.006*((n:ℝ)-42)) (small n) := by
  have hh := pow_le_pow_left₀ hr ht 2
  refine row hr hr' ?_ ?_ ?_
  all_goals interval_cases n <;> norm_num [costs,small]
  all_goals linarith only [hh,ht,sq_nonneg ρ]

lemma outer_row (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ (n:ℝ)-2) :
    Row (costs n) n ρ ρ 1.415 (0.855-0.006*((n:ℝ)-42)+0.063*ρ) (outer n) := by
  refine row hr hr' ?_ ?_ ?_
  all_goals interval_cases n <;> norm_num [costs,outer]
  all_goals nlinarith only [sq_nonneg (ρ-0.2),sq_nonneg (ρ-0.1),hr]

lemma step {σ R : ℝ} (hK : capParameter n r ∈ Icc (2401/400:ℝ) (4803/800))
    (ht : h.t = (cell n).t) (he : h.e = 0.00952) (hf : h.ref.fSq h.Δ ≤ 0.1188)
    (hb : u ∈ Icc (6:ℝ) 6.057) (hs : Row (costs n) n ρ ρ 1.415 σ R) :
    ChartAssembly.Step h u ρ (2*cos r^2-1) R := by
  have hc := components hn hu (capParameter n r)
  rw [← he] at hc
  have hi : (hull n (capParameter n r)).Contains n h.t (capParameter n r) := by
    rw [ht]; exact ExitMesh.inside (by omega) hu _
  have hlow : ChartHighTree.atGrid (start n) ≤ 2*cos r^2-1 := by
    have hk := hK.1
    interval_cases n <;>
      norm_num [ChartHighTree.atGrid,start,data,data42,data43,data44,data45,capParameter] at hk ⊢ <;>
      linarith only [hk]
  exact ChartEarly.step hc hi hf hlow (charges hn hu ht hb) ⟨le_rfl,le_rfl⟩ hs

theorem first (hK : capParameter n r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ∃ h : Initial n r, h.t = (cell n).t ∧ h.gap ≤ val (drift n) ∧
      ∀ u ∈ Icc (capParameter n r) (capParameter n r+n*h.gap),
        u ≤ 6.057 ∧ ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ (n:ℝ)-2 →
          ChartAssembly.Radius h u ρ χ (outer n) ∧
            (ρ ≤ 0.04 → ChartAssembly.Radius h u ρ χ (small n)) := by
  obtain ⟨base,ht,_,_⟩ := ExitMesh.first (by omega) hu hK
  obtain ⟨z,hz,_,he,hf,hg⟩ := tighten hn hu hK base ht
  refine ⟨z,hz,hg,?_⟩
  intro u hb
  have hd := (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) n)).trans (coverage hn hu)
  have hh : u ∈ Icc (6:ℝ) 6.057 := ⟨by linarith only [hK.1,hb.1],by linarith only [hK.2,hb.2,hd]⟩
  exact ⟨hh.2,fun ρ _ hr hr' => ⟨.initial (step hn hu hK hz he hf hh (outer_row hn hu hr hr')),
    fun hm => .initial (step hn hu hK hz he hf hh (small_row hn hu hr hr' hm))⟩⟩

omit hn hu in
/-- Every opening chart gets a true radius on the first signed row and
a separate estimate valid at all other row norms. -/
theorem all_first (hl : 41 ≤ n) (hh : n ≤ 45)
    (hK : capParameter n r ∈ Icc (2401/400:ℝ) (4803/800)) :
    ∃ z : Initial n r, ∀ u ∈ Icc (capParameter n r) (capParameter n r+n*z.gap),
      u ≤ 6.057 ∧ ∀ ρ χ : ℝ, 0 ≤ ρ → ρ^2 ≤ (n:ℝ)-2 →
        ChartAssembly.Radius z u ρ χ (if n = 41 then 1.18 else outer n) ∧
        (ρ ≤ 0.04 → ChartAssembly.Radius z u ρ χ (small n)) := by
  by_cases he : n = 41
  · subst n
    obtain ⟨z,_,_,hw⟩ := Sharp.first hK
    refine ⟨z,?_⟩
    intro u hu'
    rw [Nat.cast_ofNat] at hu'
    obtain ⟨hb,hrow⟩ := hw u hu'
    refine ⟨hb,?_⟩
    intro ρ χ hr hr'
    norm_num at hr'
    have hR := (hrow ρ χ hr hr').1
    rw [ite_eq_left rfl,show small 41 = 1.18 by norm_num [small]]
    exact ⟨hR,fun _ => hR⟩
  obtain ⟨z,_,_,hw⟩ := first (by omega : 42 ≤ n) hh hK
  rw [ite_eq_right he]
  exact ⟨z,hw⟩

end
end SphericalCovering.ChartEarly.Sharp.Band
