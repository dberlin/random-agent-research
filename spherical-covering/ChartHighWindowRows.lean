module

public import ChartHighTemplateBudget
public import ChartHighWindowRowsMoment

@[expose] public section
namespace SphericalCovering.ChartHighWindowRows
open ChartMiddle ChartGaussian ChartGaussian.Envelope ChartGaussian.Moments
open ChartHighTemplate ChartHighRegularWindow ChartShared Real

/-- One integer lower endpoint for the radial comparison, not for the
regular ledger: only the actual window `[card.left,card.U]` is required. -/
structure Rule where
  k : ℕ
  rad : ℚ
  samples : Samples

def Rule.valid (r : Rule) (s : Card) (q : ChartHighTemplate.Costs) :=
  decide (100 < s.n ∧ r.k ≤ s.left ∧ s.left ≤ s.U ∧ s.U < s.n ∧ 0 ≤ s.δ ∧
    s.n*s.δ < r.k ∧ 0 ≤ q.first ∧ 0 ≤ q.third ∧ 0 ≤ q.fourth ∧ 0 ≤ q.fifth ∧ 0 ≤ q.sixth) &&
    r.samples.valid s.n s.U

structure Quote where
  z : ℚ
  R : ℚ
  Y : ℚ
  Z : ℚ

def beta (q : ChartHighTemplate.Costs) (n N j : ℕ) (Y : ℚ) : ℚ :=
  2-Y^2/n-Cost.rt*q.first-q.second*(((n:ℚ)-2)*((j:ℚ)/N)^2)-q.third*Y

def Quote.data (p : Quote) (s : Card) (r : Rule) (b : Bounds) := row b p.R p.Y p.Z s.δ r.rad

def Quote.pass (p : Quote) (s : Card) (q : ChartHighTemplate.Costs) (r : Rule) (b : Bounds)
    (N j : ℕ) :=
  decide (0 < p.z ∧ p.z^2+2*q.fourth*p.z ≤ beta q s.n N j p.Y ∧
    q.fifth/p.z+q.sixth*p.Y/p.z^2 ≤ p.R) &&
    Cost.valid s.n r.k N j r.samples.ticks (p.data s r b)

/-- Only a proposal. The test uses squared inequalities and never relies on
any property of the floor approximation. -/
def rootTick (x : ℚ) : ℚ := (Nat.sqrt (x.num.natAbs*10^18/x.den):ℚ)/10^9

def propose (s : Card) (q : ChartHighTemplate.Costs) (r : Rule) (N j : ℕ) : Quote :=
  let n := (s.n:ℚ)
  let Y := (rootTick (n-2)+1/10^9)*((j:ℚ)+1)/N
  let z := rootTick (beta q s.n N j Y + q.fourth^2) - q.fourth
  let R := q.fifth/z+q.sixth*Y/z^2
  let m := min R ((n-r.k+n*s.δ)/(n-1))
  ⟨z,R,Y,rootTick ((1-4/n)*R^2+m^2)+1/10^9⟩

/-- Adaptive dyadic cells: split only where the common cost envelope
cannot be paid on a coarser interval. -/
inductive Mesh where
  | leaf
  | split (left right : Mesh)

def Mesh.accepts (s : Card) (q : ChartHighTemplate.Costs) (r : Rule) (b : Bounds) :
    Mesh → ℕ → ℕ → Bool
  | .leaf,N,j => (propose s q r N j).pass s q r b N j
  | .split l h,N,j => l.accepts s q r b (2*N) (2*j) && h.accepts s q r b (2*N) (2*j+1)

def verify (s : Card) (q : ChartHighTemplate.Costs) (b : Bounds) (r : Rule) (m : Mesh) :=
  r.valid s q && m.accepts s q r b 1 0

noncomputable section
variable {s : Card} {q : ChartHighTemplate.Costs} {r : Rule} {b : Bounds} {p : Quote}
  {N j n : ℕ}

private lemma edge_sq (hn : 2 < (n:ℝ)) (N j : ℕ) :
    edge n N j ^ 2 = ((n:ℝ)-2)*((j:ℝ)/N)^2 := by
  rw [edge,mul_div_assoc,mul_pow,sq_sqrt (sub_nonneg.mpr hn.le)]

private lemma radius (hv : r.valid s q = true) (hp : p.pass s q r b N j = true) :
    0 < q.real.beta s.n (edge s.n N j) (edge s.n N (j+1)) ∧
    q.real.radius (q.real.beta s.n (edge s.n N j) (edge s.n N (j+1))) (edge s.n N (j+1)) ≤ p.R := by
  simp only [Rule.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨hn,_,_,_,_,_,h₁,h₃,h₄,h₅,h₆⟩ := hv.1
  have hn' : 2 < (s.n:ℝ) := by exact_mod_cast (show 2 < s.n by omega)
  simp only [Quote.pass,Bool.and_eq_true,decide_eq_true_eq,Cost.valid] at hp
  obtain ⟨hz,hz',hr⟩ := hp.1
  obtain ⟨_,_,_,_,_,hy,hy',_⟩ := hp.2
  have hY : edge s.n N (j+1) ≤ (p.Y:ℝ) := by
    apply le_of_sq_le_sq _ (Rat.cast_nonneg.mpr hy)
    rw [edge_sq hn']
    replace hy' := Rat.cast_le (K := ℝ) |>.mpr hy'
    push_cast at hy' ⊢
    exact hy'
  have he : 0 ≤ edge s.n N (j+1) := by unfold edge; positivity
  have ht : √2 ≤ (Cost.rt:ℝ) := Real.sqrt_le_iff.mpr (by norm_num [Cost.rt])
  replace h₁ := Rat.cast_nonneg (K := ℝ) |>.mpr h₁
  replace h₃ := Rat.cast_nonneg (K := ℝ) |>.mpr h₃
  replace h₄ := Rat.cast_nonneg (K := ℝ) |>.mpr h₄
  replace h₅ := Rat.cast_nonneg (K := ℝ) |>.mpr h₅
  replace h₆ := Rat.cast_nonneg (K := ℝ) |>.mpr h₆
  have hb : (beta q s.n N j p.Y:ℝ) ≤ q.real.beta s.n (edge s.n N j) (edge s.n N (j+1)) := by
    rw [ChartRadiusBox.Box.beta,edge_sq hn' N j]
    simp only [beta,ChartHighTemplate.Costs.real]
    push_cast
    gcongr
  replace hz := Rat.cast_pos (K := ℝ) |>.mpr hz
  replace hz' := Rat.cast_le (K := ℝ) |>.mpr hz'
  replace hr := Rat.cast_le (K := ℝ) |>.mpr hr
  replace hb := hz'.trans hb
  push_cast at hb hr
  have hlo : (p.z:ℝ) ≤ ChartRadiusBox.root
      (q.real.beta s.n (edge s.n N j) (edge s.n N (j+1))) (q.fourth:ℝ) := by
    rw [ChartRadiusBox.root,le_sub_iff_add_le]
    apply le_sqrt_of_sq_le
    linarith only [hb]
  refine ⟨lt_of_lt_of_le (by positivity) hb,le_trans ?_ hr⟩
  unfold ChartRadiusBox.Box.radius
  change (q.fifth:ℝ)/ChartRadiusBox.root _ (q.fourth:ℝ) +
    q.sixth*edge s.n N (j+1)/(ChartRadiusBox.root _ (q.fourth:ℝ))^2 ≤ _
  have := he.trans hY
  gcongr

def band (s : Card) (r : Rule) (b : Bounds) (p : Quote) (N j : ℕ) (w : Fin 4 ↪ Fin s.n) :
    Band s.n :=
  let x := (p.data s r b).band w r.k N j r.samples.ticks
  { x with input := { x.input with U := s.U, poly := quartic s.n s.U } }

private lemma scalar (hv : r.valid s q = true) (hp : p.pass s q r b N j = true)
    (w : Fin 4 ↪ Fin s.n) : (band s r b p N j w).Scalar := by
  simp only [Rule.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨hn,hl,hu,hu',hd,hd',_⟩ := hv.1
  have hc := (Bool.and_eq_true _ _ |>.mp hp).2
  refine ⟨?_,?_,?_,?_,le_rfl,rfl,interpolation hn _ rfl rfl rfl,
    ChartHighWindowRows.support,Samples.coefficients hv.2,Cost.comparison hc (by omega) w⟩
  · change (r.k:ℝ) ≤ s.U; exact_mod_cast hl.trans hu
  · change (s.U:ℝ) < s.n; exact_mod_cast hu'
  · change (0:ℝ) ≤ s.δ; exact_mod_cast hd
  · change s.n*(s.δ:ℝ) < r.k; exact_mod_cast hd'

private theorem one (hv : r.valid s q = true) (h : b.Inputs s.n s.left s.U)
    (hp : p.pass s q r b N j = true) :
    Rows s.n s.left s.U s.δ q.real (edge s.n N j) (edge s.n N (j+1)) := by
  have hc := hv
  simp only [Rule.valid,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hn,hl,_⟩ := hc.1
  have hn' : 2 < (s.n:ℝ) := by exact_mod_cast (show 2 < s.n by omega)
  let w : Fin 4 ↪ Fin s.n := Fin.castLEEmb (by omega)
  obtain ⟨hpos,hr⟩ := radius hv hp
  have hk : (r.k:ℝ) ≤ s.left := by exact_mod_cast hl
  have he (i : ℕ) : edge s.n N i ^ 2 / ((s.n:ℝ)-2) = ((i:ℝ)/N)^2 := by
    rw [edge_sq hn',mul_div_cancel_left₀ _ (sub_pos.mpr hn').ne']
  refine .leaf ⟨band s r b p N j w,by unfold edge; positivity,hpos,hr,?_,le_rfl,
    (he j).ge,(he (j+1)).le,hk,le_rfl,le_rfl,scalar hv hp w,?_⟩
  · refine min_le_min le_rfl ?_
    exact div_le_div_of_nonneg_right (add_le_add (sub_le_sub_left hk _) le_rfl) (by linarith)
  · intro u hu
    obtain ⟨entries,valid,verified⟩ := h u hu
    exact ⟨entries,valid,fun F hf => checks (verified F hf) w r.k p.R p.Y p.Z s.δ r.rad s.U⟩

private theorem cover (hv : r.valid s q = true) (h : b.Inputs s.n s.left s.U)
    {m : Mesh} (hm : m.accepts s q r b N j = true) :
    Rows s.n s.left s.U s.δ q.real (edge s.n N j) (edge s.n N (j+1)) := by
  induction m generalizing N j with
  | leaf => exact one hv h hm
  | split l u ihl ihu =>
    simp only [Mesh.accepts,Bool.and_eq_true] at hm
    have he (i : ℕ) : edge s.n (2*N) (2*i) = edge s.n N i := by
      unfold edge
      push_cast
      rw [mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_assoc]
    have hh := Rows.split (ihl hm.1) (ihu hm.2)
    rw [he,show 2*j+1+1 = 2*(j+1) by omega,he] at hh
    exact hh

/-- Every radial row and the exact high-dimensional interpolant, with no
external assumptions about the rounded roots, costs or polynomial. -/
theorem rows {m : Mesh} (ok : verify s q b r m = true) (h : b.Inputs s.n s.left s.U) :
    Rows s.n s.left s.U s.δ q.real 0 (√((s.n:ℝ)-2)) := by
  simp only [verify,Bool.and_eq_true] at ok
  simpa only [edge,Nat.cast_one,Nat.cast_zero,mul_zero,mul_one,div_one,
    show 0+1 = (1:ℕ) from rfl] using cover ok.1 h ok.2

end
end SphericalCovering.ChartHighWindowRows
