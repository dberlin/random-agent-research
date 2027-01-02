module

public import ChartMiddleCoupledRows

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartMiddle.Coupled
open Real Set ChartGaussian ChartGaussian.TestData ChartGaussian.Moments ChartGaussian.Envelope
open ChartGaussian.Inversion ChartQuotient ChartAssembly ChartConcentration ChartShared
open Cost (Pattern)

variable {n k N j i : ℕ} {r u z a c δ ρ : ℝ} {b : Table} {F : Base} {A : Ball}
  {q : ChartRadiusBox.Box} {s : Five Witness}

/-- A single normalized law on the whole chart, before tangent contraction. -/
structure Law where
  e : Bool → Ball
  ell : Bool → Ball
  cubic : Bool → Pattern → Ball

structure Law.Checks (g : Law) (b : Table) (n : ℕ) : Prop where
  e : ∀ j, Close (E b n j) (b n j []) (g.e j)
  ell : ∀ j, Close (L b n j) (b n j []) (g.ell j)
  cubic : ∀ j p, p.SortedGE → (∀ i ∈ p, 0 < i) → p.sum = 6 →
    Close (b n j p) (b n j []) (g.cubic j p)

/-- Signed tangent data, still polynomial in the shared variable. -/
structure Signed where
  e : Ball
  ell : Ball
  cubic : Pattern → Ball

def combine (q d : ℝ) (X Y : Ball) :=
  ((Ball.scalar q).mul X).sub ((Ball.scalar (1/d)).mul Y)

def Law.signed (g : Law) (t : ℕ) : Signed :=
  ⟨combine (tangentP (t/2)) 2 (g.e true) (g.e false),
   combine (tangentP (t/2)) 2 (g.ell true) (g.ell false),
   fun p => combine (tangentQ (t/2)) 6 (g.cubic true p) (g.cubic false p)⟩

def point (A : Ball) (z : ℝ) : Enclosure := ⟨A.poly.eval z-A.err,A.poly.eval z+A.err⟩

def select (n : ℕ) (f : Pattern → Enclosure) (σ : Setoid (Slot 3)) : Enclosure := by
  classical
  exact if h : ∃ p, Cost.represents n σ p then f h.choose else ⟨0,0⟩

theorem compatible (n : ℕ) (f : Pattern → Enclosure) : Cost.Compatible n (select n f) f := by
  classical
  intro w p hs hp he
  have h : ∃ p, Cost.represents n (Setoid.ker w) p := ⟨p,w,rfl,hs,hp,he⟩
  let d : Pattern → Cost.Box := fun q => if q = p then ⟨1,1⟩ else ⟨0,0⟩
  have ht := Cost.select_compatible n d w p hs hp he
  rw [Cost.select,dite_eq_left h] at ht
  rw [select,dite_eq_left h]
  by_cases hx : h.choose = p
  · rw [hx]
  · have hh := congrArg Enclosure.lo ht
    simp [d,hx,Cost.Box.real] at hh

def Signed.choice (g : Signed) (t : ℕ) (w : Fin 4 ↪ Fin n) (z : ℝ) : Choice n :=
  ⟨t,w,point g.e z,point g.ell z,select n (fun p => point (g.cubic p) z)⟩

lemma combine_at {x y : ℝ} {B : Ball} (hx : A.Has z x) (hy : B.Has z y) (hz : |z| ≤ 1)
    (q d : ℝ) : (point (combine q d A B) z).Contains (q*x-y/d) := by
  have hh := ((Ball.scalar_has z q).mul hx hz).sub ((Ball.scalar_has z (1/d)).mul hy hz)
  change (combine q d A B).Has z (q*x-1/d*y) at hh
  rw [show 1/d*y = y/d by ring] at hh
  unfold Ball.Has at hh
  unfold point Enclosure.Contains; dsimp only
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem Law.Checks.regular {g : Law} (h : g.Checks b n) (hh : Context b A F n a u z c)
    (t : ℕ) (w : Fin 4 ↪ Fin n) (k : ℕ) (δ : ℝ) :
    RegularChecks F ((((g.signed t).choice t w z).input k δ)) u := by
  have apply {j : Bool} {B D : Ball} {x : ℝ} (hk : Close B (b n j []) D)
      (hy : (Ratio.mk B (b n j [])).Has z x) : D.Has z x := by
    obtain ⟨_,_,hn,hd,rfl⟩ := hy
    exact hk.sound hh.unit hn hd
  have he (j : Bool) := apply (h.e j) (hh.orbit j w).1
  have hl (j : Bool) := apply (h.ell j) (hh.orbit j w).2
  refine ⟨combine_at (he true) (he false) hh.unit _ _,
    combine_at (hl true) (hl false) hh.unit _ _,?_⟩
  intro σ
  dsimp only [Choice.input,Signed.choice]
  unfold block
  split
  · next hw =>
    let w' : Label 3 n := hw.choose
    obtain ⟨p,hs,hp,he⟩ := Regular.to_pattern (powers w')
    have hsum : p.sum = 6 := by simpa [List.sum_ofFn,powers_sum,List.sum_replicate] using he.sum_eq.symm
    have hq (j : Bool) := apply (h.cubic j p hs hp hsum)
      (hh.raw j (Regular.shape_of_perm hp he) hs (Or.inr hsum))
    have hker : Setoid.ker w' = σ := hw.choose_spec
    have eq := compatible n (fun p => point ((g.signed t).cubic p) z) w' p hs hp he
    rw [hker] at eq
    rw [eq]
    exact combine_at (hq true) (hq false) hh.unit _ _
  · next hw =>
    have h' : ¬ ∃ p, Cost.represents n σ p := by rintro ⟨_,w,e,_⟩; exact hw ⟨w,e⟩
    simp [select,h',Enclosure.Contains]

/-- The slab is selected first. Its choice of enclosures may still depend
on the actual cap parameter, so cancellation is retained across patterns. -/
structure Test (n k N : ℕ) (δ : ℝ) (q : ChartRadiusBox.Box) (s : Five Witness) : Prop where
  mesh : 0 < N
  hats : valid n (top n k) s = true
  nonneg : 0 ≤ δ
  drift : n*δ ≤ (over n:ℝ)
  small : n*δ < k
  below : (top n k:ℝ) < n
  rows : ∀ j < N, ∃ z R, RadiusCheck q n N j z R ∧ ∀ i < 5, ∀ v ∈ slab n k i,
    ∃ d : Choice n, Certified (fun f => RegularChecks f (d.input k δ) v) ∧
    let B := d.band k N j δ R s
    B.input.radialFactor * B.quartic + B.cubic < min (B.second B.a) (B.second B.b)

lemma Test.of_uniform (h : ChartMiddle.Test n k N δ q s) : Test n k N δ q s := by
  refine ⟨h.mesh,h.hats,h.nonneg,h.drift,h.small,h.below,fun j hj => ?_⟩
  obtain ⟨z,R,hr,ht⟩ := h.rows j hj
  refine ⟨z,R,hr,fun i hi v hv => ?_⟩
  obtain ⟨d,hc,hd⟩ := ht i hi
  exact ⟨d,hc v hv,hd⟩

theorem Test.inputs (ht : Test n k N δ q s) (hn' : n ≤ 100)
    (hk : capParameter n r ∈ Icc (k:ℝ) (k+1)) (h : Initial n r) (hg : h.gap ≤ δ)
    (hc : ∀ u ∈ Icc (capParameter n r) (capParameter n r+n*h.gap), Costs h u q) :
    Inputs n r := by
  refine ⟨h,fun u hu _ ρ hρ hm _ => ?_⟩
  have direct (R : ℝ) (hd : Shared n r u ρ (√(ρ^2/((n:ℝ)-2))) R) :
      RowCheck n r u ρ (√(ρ^2/((n:ℝ)-2))) R := by
    unfold RowCheck
    split
    · exact .inl hd
    · exact hd
  have he := hu.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity)))
  have hp : (2:ℝ) < n := by exact_mod_cast (show 2 < n by have := h.dim; omega)
  have hU : u ≤ (top n k:ℝ) := by
    unfold top; push_cast; linarith only [he,hk.2,ht.drift]
  obtain ⟨i,hi,hs⟩ := slab_locate (n := n) (k := k) ⟨hk.1.trans hu.1,hU⟩
  obtain ⟨j,hj,hr⟩ := row_locate ht.mesh hρ hm
  obtain ⟨z,R,hR,tests⟩ := ht.rows j hj
  obtain ⟨d,hd,htest⟩ := tests i hi u hs
  refine ⟨R,hR.radius (hc u hu) hr,direct R ⟨d.band k N j δ R s,?_,hk.1,hU,he,hd,le_rfl,
    min_le_min le_rfl (entry h.dim hk.1 hu.1 he),hr.2,?_⟩⟩
  · exact ⟨hk.1.trans (hu.1.trans hU),ht.below,ht.nonneg,ht.small,le_rfl,rfl,
      interpolates hn' _ rfl rfl,support,fun _ hj => valid_sound ht.hats hj,htest⟩
  · have hr' := (sub_pos.mpr hp).le
    have hx : 0 ≤ edge n N j := by unfold edge; positivity
    have edge_sq (j : ℕ) : (edge n N j)^2 / ((n:ℝ)-2) = ((j:ℝ)/N)^2 := by
      rw [edge,div_pow,mul_pow,sq_sqrt hr',div_pow,mul_div_assoc,mul_div_cancel_left₀ _ (sub_pos.mpr hp).ne']
    rw [sq_sqrt (div_nonneg (sq_nonneg _) hr')]
    exact ⟨(edge_sq j).symm.le.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hr.1 2) hr'),
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hr.2 2) hr').trans
        (edge_sq (j+1)).le⟩

end SphericalCovering.ChartMiddle.Coupled
end
