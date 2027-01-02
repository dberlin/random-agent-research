module

public import ChartEarlySharpData

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly.Sharp.Band
open Real Set ChartGaussian.Moments ChartGaussian.Moments.Mass
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartGaussian.Moments.Mass.Taylor.JetBall Concentration Concentration.Jet

variable {n m N J : ℕ} {s t : Starts}

structure Measures (n : ℕ) : Prop where
  x : X n false (entry n)*10^35 ≤ (limits n).x
  y : ((limits n).y:ℝ) ≤ X n true (entry n)*10^35
  a : ((limits n).a:ℝ) ≤ X (n-2) false (End.target n)*10^35
  b : X (n-2) true (End.target n)*10^35 ≤ (limits n).b
  c : ((limits n).c:ℝ) ≤ X n false (End.target n)*10^35
  d : X n true (End.target n)*10^35 ≤ (limits n).d

private lemma measure (hs : Chain m (panel N J (entry n) s)) (ht : Chain m (panel N J (End.target n) t))
    (ha : Active m n) (hb : Active m (n-2)) (hc : checks n s t = true) : Measures n := by
  simp only [checks,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hc
  exact ⟨upper_at (at_center hs ha false) h₁,lower_at (at_center hs ha true) h₂,
    lower_at (at_center ht hb false) h₃,upper_at (at_center ht hb true) h₄,
    lower_at (at_center ht ha false) h₅,upper_at (at_center ht ha true) h₆⟩

private lemma odd (ha : Active 45 n) (hb : Active 45 (n-2)) (h : accept 365 n = true)
    (hr : End.rangeTest 365 n = true) (hc : oddChecks n = true) : Measures n :=
  measure (entry_chain ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ Odd.stage18 h)
    (odd_chain hr) ha hb hc

private lemma even (ha : Active 46 n) (hb : Active 46 (n-2)) (h : accept 364 n = true)
    (hr : End.rangeTest 364 n = true) (hc : evenChecks n = true) : Measures n :=
  measure (entry_chain ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ ChartMiddle.Regular.stage18 h)
    (even_chain hr) ha hb hc

theorem measures (hn : 42 ≤ n) (hu : n ≤ 45) : Measures n := by
  interval_cases n
  · exact even ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide +kernel) (by decide +kernel) anchors42
  · exact odd ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide +kernel) (by decide +kernel) anchors43
  · exact even ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide +kernel) (by decide +kernel) anchors44
  · exact odd ⟨by decide,by decide⟩ ⟨by decide,by decide⟩ (by decide +kernel) (by decide +kernel) anchors45

def gap (n : ℕ) := ((limits n).y:ℝ)/(limits n).x - ((limits n).b:ℝ)/(limits n).a

def ratioFloor (n : ℕ) := ((limits n).a:ℝ)/(limits n).x

def factorFloor (m : ℕ) :=
  let r : ℝ := End.target (m+2)
  ((m:ℝ)+2)*(m+1)/(4*3.142*B (m+2) r*B (m+1) r)

def apex (n : ℕ) := ((limits n).cap:ℝ)/1000

def slope (n : ℕ) := ((limits n).slope:ℝ)

structure Test (m : ℕ) : Prop where
  left : (entry (m+2):ℝ) ∈ Ioo (0:ℝ) 1
  right : (End.target (m+2):ℝ) ∈ Ioo (0:ℝ) 1
  ordered : (entry (m+2):ℝ) ≤ (End.target (m+2):ℝ)
  posX : 0 < ((limits (m+2)).x:ℝ)
  posA : 0 < ((limits (m+2)).a:ℝ)
  posC : 0 < ((limits (m+2)).c:ℝ)
  posGap : 0 ≤ gap (m+2)
  speed : slope (m+2)*((m:ℝ)+1) ≤ factorFloor m * ratioFloor (m+2) * gap (m+2)
  top : ((limits (m+2)).d:ℝ)/(limits (m+2)).c ≤ apex (m+2)

lemma test (hm : 40 ≤ m) (hu : m ≤ 43) : Test m := by
  interval_cases m <;> constructor <;>
    norm_num [entry,End.target,limits,gap,ratioFloor,factorFloor,B,apex,slope]

private lemma quotient_lower {v w x y : ℝ} (hv : 0 < v) (hx : 0 < x) (hy : 0 ≤ y)
    (hw : y ≤ w*10^35) (hu : v*10^35 ≤ x) : y/x ≤ w/v := by
  rw [div_le_div_iff₀ hx hv]
  have hp : 0 ≤ w := by linarith only [hy,hw]
  linarith only [mul_le_mul_of_nonneg_right hw hv.le,mul_le_mul_of_nonneg_left hu hp]

private lemma quotient_upper {v w x y : ℝ} (hv : 0 < v) (hx : 0 < x) (hy : 0 ≤ y)
    (hw : w*10^35 ≤ y) (hu : x ≤ v*10^35) : w/v ≤ y/x := by
  rw [div_le_div_iff₀ hv hx]
  linarith only [mul_le_mul_of_nonneg_right hw hx.le,mul_le_mul_of_nonneg_left hu hy]

private lemma coefficient (hm : 40 ≤ m) (ht : Test m) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hu : x ≤ (End.target (m+2):ℝ)) :
    factorFloor m ≤ ((m:ℝ)+2)*(m+1)/(4*π*B (m+2) x*B (m+1) x) := by
  have ha := (good (by omega : 1 < m+2) hx).2
  have hb := (good (by omega : 1 < m+1) hx).2
  have hr := (good (by omega : 1 < m+2) ht.right).2
  have mono {n : ℕ} (hn : 1 ≤ n) : B n x ≤ B n (End.target (m+2)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (by exact_mod_cast hn)))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul (mul_le_mul (by linarith only [Real.pi_lt_d4] : 4*π ≤ 4*3.142) (mono (by omega))
    ha.le (by norm_num)) (mono (by omega)) hb.le (by positivity)

private lemma estimate (hm : 40 ≤ m) (ht : Test m) (v : Measures (m+2)) {x : ℝ}
    (hx : x ∈ Icc (entry (m+2):ℝ) (End.target (m+2))) :
    slope (m+2)*((m:ℝ)+1) ≤ speed m x := by
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨ht.left.1.trans_le hx.1,hx.2.trans_lt ht.right.2⟩
  have hu := (ratio (by omega : 1 < m+2) hi).1
  have hd := (ratio (by omega : 1 < m) hi).1
  have hr : ratioFloor (m+2) ≤ X m false x/X (m+2) false x := by
    have hb := falling (by omega : 1 < m-2) hi ht.right hx.2
    rw [Nat.sub_add_cancel (by omega : 2 ≤ m)] at hb
    have he := falling (by omega : 1 < m) ht.left hi hx.1
    exact quotient_lower hu ht.posX (by positivity)
      (v.a.trans (mul_le_mul_of_nonneg_right hb (by norm_num)))
      ((mul_le_mul_of_nonneg_right he (by norm_num)).trans v.x)
  have hg : gap (m+2) ≤ price (m+2) x - price m x := by
    have ha := (ratio (by omega : 1 < m+2) ht.left).1
    have hb := (ratio (by omega : 1 < m) ht.right).1
    exact sub_le_sub ((quotient_lower ha ht.posX (by positivity) v.y v.x).trans
        (rising (by omega : 3 ≤ m+2) ht.left hi hx.1))
      ((rising (by omega : 3 ≤ m) hi ht.right hx.2).trans
        (quotient_upper hb ht.posA (by positivity) v.b v.a))
  have hp := (good (by omega : 1 < m+2) hi).2
  have hq := (good (by omega : 1 < m+1) hi).2
  exact ht.speed.trans (mul_le_mul (mul_le_mul (coefficient hm ht hi hx.2) hr
    (by unfold ratioFloor; positivity) (by positivity)) hg ht.posGap (by positivity))

private lemma bound (hm : 40 ≤ m) (ht : Test m) (v : Measures (m+2)) {K : ℝ}
    (hK : K ∈ Icc (2401/400:ℝ) (4803/800)) :
    regularPrice (m+2) K ≤ apex (m+2)+slope (m+2)*(K-4803/800) := by
  let a := (K-1)/((m:ℝ)+1)
  let I := Icc (entry (m+2):ℝ) (End.target (m+2))
  have he : (entry (m+2):ℝ) = (2401/400-1)/((m:ℝ)+1) := by
    norm_num [entry]; ring
  have ht' : (End.target (m+2):ℝ) = (4803/800-1)/((m:ℝ)+1) := by
    norm_num [End.target]; ring
  have ha : a ∈ I := by
    unfold I; rw [he,ht']
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub hK.1 le_rfl) (by positivity),
      div_le_div_of_nonneg_right (sub_le_sub hK.2 le_rfl) (by positivity)⟩
  have inside {x : ℝ} (hx : x ∈ I) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨ht.left.1.trans_le hx.1,hx.2.trans_lt ht.right.2⟩
  let d := slope (m+2)*((m:ℝ)+1)
  have h (x) (hx : x ∈ I) := (speed_deriv (by omega : 1 < m) (inside hx)).sub
    ((hasDerivAt_id' x).const_mul d)
  have mono : MonotoneOn (price (m+2) - fun y => d*y) I := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(h x (interior_subset hx)).deriv,mul_one]
    exact sub_nonneg.mpr (estimate hm ht v (interior_subset hx))
  have hu := mono ha (show (End.target (m+2):ℝ) ∈ I from ⟨ht.ordered,le_rfl⟩) ha.2
  have hq := (ratio (by omega : 1 < m+2) (inside ha)).2
  rw [show B (m+2) a = K by unfold B a; push_cast; field_simp; ring] at hq
  rw [← hq]
  have hp : price (m+2) (End.target (m+2)) ≤ apex (m+2) :=
    (quotient_upper (ratio (by omega : 1 < m+2) ht.right).1 ht.posC
      (by positivity) v.d v.c).trans ht.top
  change price (m+2) a-d*a ≤ price (m+2) (End.target (m+2))-d*(End.target (m+2):ℝ) at hu
  have cancel (z : ℝ) : d*(z/((m:ℝ)+1)) = slope (m+2)*z := by unfold d; field_simp
  rw [show d*a = slope (m+2)*(K-1) from cancel _,
    show d*(End.target (m+2):ℝ) = slope (m+2)*(4803/800-1) by rw [ht',cancel]] at hu
  linarith only [hu,hp]

/-- Coupled price bound on the whole opening interval in the other four
low dimensions. The cancellation is certified at real K, not sampled. -/
theorem price_bound (hn : 42 ≤ n) (hu : n ≤ 45) {K : ℝ}
    (hK : K ∈ Icc (2401/400:ℝ) (4803/800)) :
    regularPrice n K ≤ apex n+slope n*(K-4803/800) := by
  have hv := measures hn hu
  have h : Measures (n-2+2) := by rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)]
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ n)] using
    bound (by omega : 40 ≤ n-2) (test (by omega) (by omega)) h hK

end SphericalCovering.ChartEarly.Sharp.Band
