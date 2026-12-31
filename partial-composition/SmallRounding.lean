module

public import SmallCascade

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Smooth Form Disk
open scoped Classical
variable {I J Ω : Type} {x : J → Ω → ℝ} {A : ℕ → I → Ω → ℝ} {F : Field Ω I}
  {g : Ω → ℝ} {Y : I → Ω → ℝ} {d l : ℕ}

def Precision (A : ℕ → I → Ω → ℝ) (Y : I → Ω → ℝ) (g : Ω → ℝ) :=
  ∀ j i z, |A j i z - Y i z| * g z ^ (4^(j+1) : ℕ) ≤ err j

lemma Precision.rapid (e : Precision A Y g) (hg : ∀ z, 1 ≤ g z) : Rapid A g := by
  intro j i z
  have pos := zero_le_one.trans (hg z)
  refine (mul_le_mul_of_nonneg_right (abs_sub_le (A (j+1) i z) (Y i z) (A j i z))
    (pow_nonneg pos _)).trans ?_
  rw [add_mul,two_mul,abs_sub_comm (Y i z)]
  apply add_le_add _ (e j i z)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ((e (j+1) i z).trans (err_step j))
  exact pow_le_pow_right₀ (hg z) (Nat.pow_le_pow_right (by decide) (by omega))

lemma tube_bound (f : Form x d 0 F)
    (unit : ∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ 1)
    (bound : ∀ i z, |Y i z| ≤ 1) (e : Precision A Y g) (hg : ∀ z, 1 ≤ g z)
    (j : ℕ) (z : Ω) (w : I → ℂ) (hw : ∀ i, ‖w i - (A j i z:ℂ)‖ ≤ δ j) :
    ‖F z w‖ ≤ 2^(k d j+1) := by
  refine le_trans ?_ (radius_power j d)
  apply Ellipse.growth f z (unit z) _ (radius_gt j) w (fun i => Y i z) (fun i => bound i z)
  intro i
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A j i z:ℂ) _).trans ((add_le_add (hw i) ?_).trans (tube j))
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (hg z))).trans (e j i z)

lemma finish (f : Form x d 0 F)
    (unit : ∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ 1)
    (bound : ∀ i z, |Y i z| ≤ 1) (e : Precision A Y g) (hg : ∀ z, 1 ≤ g z)
    (m : ℕ) (z : Ω) :
    ‖F z (fun i => Y i z) - eval F A (d+m) z‖ * g z ^ m ≤ u (d+m)/256 := by
  let j := d+m
  let y := fun i z => Y i z - A j i z
  let w := fun i => (A j i z:ℂ)
  have c := f.line_poly y z w
  have h (s : ℂ) (hs : ‖s‖ ≤ reach j (g z)) :
      ‖(series (line F y z w)).eval s‖ ≤ 2^(k d j+1) := by
    rw [c.eval]
    apply tube_bound f unit bound e hg j z
    intro i
    dsimp only [w,y]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
    rw [reach,mul_left_comm]
    have hr : 0 ≤ R j := by linarith [large j]
    refine (mul_le_mul_of_nonneg_left ((e j i z).trans (by linarith [err_pos j] : err j ≤ 2*err j)) hr).trans ?_
    exact (space j).trans (sub_le_self _ (by unfold δ; positivity))
  have a := Disk.tail (0+1) (reach_le j (hg z)) h
  rw [partial_succ,c.eval,c.eval] at a
  have one : line F y z w 1 = F z (fun i => Y i z) := by
    rw [line]; congr 1; funext i; simp [w,y]
  have zero : line F y z w 0 = eval F A j z := by simp [line,eval,w]
  simp only [one,zero,partialSum,range_zero,sum_empty,add_zero,zero_add,pow_one] at a
  have gp : 0 < g z := by linarith [hg z]
  have hr : 0 < reach j (g z) := by linarith [reach_le j (hg z)]
  obtain ⟨hk,hm⟩ := stop d m
  refine (mul_le_mul a (pow_le_pow_right₀ (hg z) hm) (by positivity) (by positivity)).trans ?_
  have eq : k d j = 0 := hk
  have r := drop_error j d 1 zero_le_one
  rw [eq,pow_one,one_mul,one_mul,pow_one] at r
  rw [eq,pow_one,mul_assoc,reach,div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity)]
  exact r

/-- Additive precision reserve: linear degree in d+m; a uniform 1/32
    bound everywhere and a further exponential saving wherever g>1. -/
theorem rounding (f : Form x d 0 F)
    (unit : ∀ z, ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → ‖F z (fun i => y i)‖ ≤ 1)
    (D : ∀ j i, Deg x (l*4^j) (A j i)) (bound : ∀ i z, |Y i z| ≤ 1)
    (e : Precision A Y g) (hg : ∀ z, 1 ≤ g z) (m : ℕ) :
    ∃ p, Deg x ((9*d+m)*l) p ∧ ∀ z, ‖F z (fun i => Y i z)-(p z:ℂ)‖ * g z ^ m ≤ 1/32 := by
  have q : near F A d (d+m) (fun _ => 1) := by
    intro i _ z w hw
    rw [one_mul]
    exact tube_bound f unit bound e hg i z w fun t =>
      (hw t).trans (sub_le_self _ (by unfold δ; positivity))
  obtain ⟨n,p,hp,cost,price⟩ := cascade D hg (e.rapid hg) f (fun _ => zero_le_one) q m
  refine ⟨p,hp.mono (((Nat.le_add_right ..).trans cost).trans_eq (by ring)),fun z => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ (eval F A (d+m) z) _)
    (pow_nonneg (zero_le_one.trans (hg z)) m)).trans ?_
  rw [add_mul]
  have a := price z
  unfold allowance at a
  linarith only [a,finish f unit bound e hg m z,up (d+m)]

end PartialComposition.SmallError
