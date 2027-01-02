module

public import ChartMiddleHats
public import ChartShared

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartMiddle
open Real Set ChartGaussian ChartGaussian.TestData ChartGaussian.Envelope ChartGaussian.Inversion
open ChartAssembly ChartConcentration ChartShared

variable {n k N i j : ℕ} {r u ρ δ : ℝ} {q : ChartRadiusBox.Box} {s : Five Witness}

def over (n : ℕ) : ℚ := if n = 100 then 1/10 else 3/20

def top (n k : ℕ) : ℚ := k+1+over n

def cut (k i : ℕ) : ℝ := k+(i:ℝ)/4

def slab (n k i : ℕ) := Icc (cut k i) (if i = 4 then (top n k:ℝ) else cut k (i+1))

def edge (n N j : ℕ) := √((n:ℝ)-2)*j/N

private lemma locate (f : ℕ → ℝ) (h : 0 < N) (hx : ρ ∈ Icc (f 0) (f N)) :
    ∃ j < N, ρ ∈ Icc (f j) (f (j+1)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases le_total (f N) ρ with he | he
    · exact ⟨N,by omega,he,hx.2⟩
    by_cases hN : N = 0
    · subst N; exact ⟨0,by decide,hx⟩
    obtain ⟨j,hj,hx⟩ := ih (by omega) ⟨hx.1,he⟩
    exact ⟨j,by omega,hx⟩

lemma slab_locate (hu : u ∈ Icc (k:ℝ) (top n k)) : ∃ i < 5, u ∈ slab n k i := by
  rcases le_total (cut k 4) u with h|h
  · exact ⟨4,by decide,h,hu.2⟩
  obtain ⟨i,hi,hs⟩ := locate (cut k) (by decide : 0 < 4) ⟨by simpa [cut] using hu.1,h⟩
  exact ⟨i,by omega,by simpa [slab,hi.ne] using hs⟩

lemma row_locate (hN : 0 < N) (hρ : 0 ≤ ρ) (hm : ρ^2 ≤ (n:ℝ)-2) :
    ∃ j < N, ρ ∈ Icc (edge n N j) (edge n N (j+1)) := by
  apply locate _ hN
  have hp : (N:ℝ) ≠ 0 := by positivity
  simp only [edge,Nat.cast_zero,mul_zero,zero_div,mul_div_cancel_right₀ _ hp]
  exact ⟨hρ,le_sqrt_of_sq_le hm⟩

/-- The choice of tangent and the signed moment boxes may vary from one
quarter to another, but the overhang always uses this band's quartic. -/
structure Choice (n : ℕ) where
  index : ℕ
  sample : Fin 4 ↪ Fin n
  e : Enclosure
  ell : Enclosure
  cubic : Setoid (Slot 3) → Enclosure

def Choice.input (c : Choice n) (k : ℕ) (δ : ℝ) : TestData n where
  l := k
  U := top n k
  δ := δ
  tangent := c.index/2
  p := tangentP (c.index/2)
  q := tangentQ (c.index/2)
  nodes := nodes
  poly := polynomial n (top n k)
  sample := c.sample
  e := c.e
  ell := c.ell
  cubic := c.cubic

def Choice.band (c : Choice n) (k N j : ℕ) (δ R : ℝ) (s : Five Witness) : Band n where
  input := c.input k δ
  R := R
  m := min R (((n:ℝ)-k+n*δ)/((n:ℝ)-1))
  y := edge n N (j+1)
  a := ((j:ℝ)/N)^2
  b := (((j+1:ℕ):ℝ)/N)^2
  degrees := Finset.range 5
  coeff := bounds s

/-- A positive lower witness for the damped root replaces evaluation of
that root by two elementary inequalities on the six concentration costs. -/
structure RadiusCheck (q : ChartRadiusBox.Box) (n N j : ℕ) (z R : ℝ) : Prop where
  pos : 0 < z
  lower : z^2 + 2*q.a₄*z ≤ q.beta n (edge n N j) (edge n N (j+1))
  upper : q.a₅/z + q.a₆*edge n N (j+1)/z^2 ≤ R

lemma RadiusCheck.radius {z R : ℝ} {h : Initial n r} (hc : Costs h u q)
    (hr : ρ ∈ Icc (edge n N j) (edge n N (j+1))) (b : RadiusCheck q n N j z R) :
    Radius h u ρ (√(ρ^2/((n:ℝ)-2))) R := by
  obtain ⟨κ,L,T,J,eκ,eL,eT,eJ,hb,hq⟩ := hc
  let β := q.beta n (edge n N j) (edge n N (j+1))
  have hκ := hq.kappa
  have hn := hq.dim
  have h₄ : 0 ≤ q.a₄ := (div_nonneg (mul_nonneg hq.op hq.fluct) (by positivity)).trans hq.h₄
  have h₅ : 0 ≤ q.a₅ := (div_nonneg hq.errT (sqrt_nonneg _)).trans hq.h₅
  have h₆ : 0 ≤ q.a₆ := (div_nonneg hq.errJ (by positivity)).trans hq.h₆
  have hz := b.pos
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) b.lower
  have hl : z ≤ ChartRadiusBox.root β q.a₄ := by
    unfold ChartRadiusBox.root
    rw [le_sub_iff_add_le]
    apply le_sqrt_of_sq_le
    unfold β; linarith only [b.lower]
  refine .initial ⟨κ,L,T,J,eκ,eL,eT,eJ,_,_,hr,hb,q,Or.inl ⟨hq,?_,hβ,?_⟩⟩
  · unfold edge; positivity
  · apply le_trans _ b.upper
    exact add_le_add (div_le_div_of_nonneg_left h₅ hz hl)
      (div_le_div_of_nonneg_left (by unfold edge; positivity) (by positivity)
        (pow_le_pow_left₀ hz.le hl 2))

structure Test (n k N : ℕ) (δ : ℝ) (q : ChartRadiusBox.Box) (s : Five Witness) : Prop where
  mesh : 0 < N
  hats : valid n (top n k) s = true
  nonneg : 0 ≤ δ
  drift : n*δ ≤ (over n:ℝ)
  small : n*δ < k
  below : (top n k:ℝ) < n
  rows : ∀ j < N, ∃ z R, RadiusCheck q n N j z R ∧ ∀ i < 5, ∃ c : Choice n,
    (∀ v ∈ slab n k i, Moments.Certified (fun f => Moments.RegularChecks f (c.input k δ) v)) ∧
    let b := c.band k N j δ R s
    b.input.radialFactor * b.quartic + b.cubic < min (b.second b.a) (b.second b.b)

private lemma edge_sq (hn : 2 < (n:ℝ)) (N j : ℕ) :
    (edge n N j)^2 / ((n:ℝ)-2) = ((j:ℝ)/N)^2 := by
  have hp := sub_pos.mpr hn
  rw [edge,div_pow,mul_pow,sq_sqrt hp.le,div_pow]
  rw [mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']

lemma Test.shared {h : Initial n r} (ht : Test n k N δ q s) (hn : n ≤ 100)
    (hk : capParameter n r ∈ Icc (k:ℝ) (k+1)) (hu : capParameter n r ≤ u)
    (he : u ≤ capParameter n r + n*δ) (hc : Costs h u q)
    (hρ : 0 ≤ ρ) (hm : ρ^2 ≤ (n:ℝ)-2) :
    let χ := √(ρ^2/((n:ℝ)-2))
    ∃ R, Radius h u ρ χ R ∧ Shared n r u ρ χ R := by
  have hn' := h.dim
  have hp : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hU : u ≤ (top n k:ℝ) := by
    unfold top; push_cast; linarith only [he,hk.2,ht.drift]
  obtain ⟨i,hi,hs⟩ := slab_locate (n := n) (k := k) ⟨hk.1.trans hu,hU⟩
  obtain ⟨j,hj,hr⟩ := row_locate ht.mesh hρ hm
  obtain ⟨z,R,hR,tests⟩ := ht.rows j hj
  obtain ⟨c,hc',htest⟩ := tests i hi
  refine ⟨R,hR.radius hc hr,c.band k N j δ R s,?_,hk.1,hU,he,hc' u hs,le_rfl,
    min_le_min le_rfl (entry hn' hk.1 hu he),hr.2,?_⟩
  · exact ⟨hk.1.trans (hu.trans hU),ht.below,ht.nonneg,ht.small,le_rfl,rfl,
      interpolates hn _ rfl rfl,support,fun _ hj => valid_sound ht.hats hj,htest⟩
  · have hd := (sub_pos.mpr hp).le
    have hx : 0 ≤ edge n N j := by unfold edge; positivity
    rw [sq_sqrt (div_nonneg (sq_nonneg _) hd)]
    exact ⟨(edge_sq hp N j).symm.le.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hr.1 2) hd),
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hr.2 2) hd).trans
        (edge_sq hp N (j+1)).le⟩

theorem Test.inputs (ht : Test n k N δ q s) (hn : 46 ≤ n) (hn' : n ≤ 100)
    (hk : capParameter n r ∈ Icc (k:ℝ) (k+1)) (h : Initial n r) (hg : h.gap ≤ δ)
    (hc : ∀ u ∈ Icc (capParameter n r) (capParameter n r+n*h.gap), Costs h u q) :
    Inputs n r := by
  refine ⟨h,fun u hu _ ρ hρ hm _ => ?_⟩
  simp only [RowCheck, ite_eq_right (by omega : ¬ n ≤ 45)]
  exact ht.shared hn' hk hu.1 (hu.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hg (by positivity)))) (hc u hu) hρ hm

end SphericalCovering.ChartMiddle
