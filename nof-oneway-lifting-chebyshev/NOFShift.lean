module

public import NOFTransfer
public import NOFPartition
public import NOFBNS

@[expose] public section
noncomputable section
open Finset
namespace NOF.Dual

variable {Y X A : Type} [Fintype Y] [Fintype X] {f : Task Y X} (d : Dual f)
variable {k L : ℕ} {D V : ℝ}

def M (x : X) := ∑ y, d.μ x y
def w (x : X) (y : Y) := d.μ x y / d.M x

theorem M_nn (x : X) : 0 ≤ d.M x := sum_nonneg fun _ _ => d.pos _ _
theorem w_nn (x : X) (y : Y) : 0 ≤ d.w x y := div_nonneg (d.pos _ _) (d.M_nn _)

theorem w_le (x : X) : ∑ y, d.w x y ≤ 1 := by
  simp only [w, ← sum_div]
  rcases (d.M_nn x).eq_or_lt with h|h
  · rw [← h,div_zero]; norm_num
  · exact (div_self h.ne').le

theorem M_w (x : X) (y : Y) : d.M x * d.w x y = d.μ x y := by
  unfold w
  rcases (d.M_nn x).eq_or_lt with h|h
  · have hm : d.μ x y ≤ d.M x := single_le_sum (fun z _ => d.pos x z) (mem_univ y)
    rw [← h,zero_mul]; linarith [d.pos x y]
  · field_simp

variable (C : Y → Board k A → ℝ)

def share (x : X) (b : Bool) (z : Board k A) := ∑ y, (d.w x y * hit b (f.bit y x)) * C y z

def gain (x : X) (b : Bool) (z : Board k A) := ∑ y, d.μ x y * C y z * hit b (f.bit y x)

def raw (x : X) (z : Board k A) := ∑ y, d.μ x y * C y z

def pick (x : X) (z : Board k A) := decide (d.share C x false z ≤ d.share C x true z)

theorem share_mix (x : X) (b : Bool) : Mix C (d.share C x b) := by
  refine ⟨fun y => d.w x y * hit b (f.bit y x),fun _ => mul_nonneg (d.w_nn _ _) (ind_nonneg _),
    le_trans ?_ (d.w_le x), fun _ => rfl⟩
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (d.w_nn _ _) (ind_le _)

theorem share_add (x : X) (z : Board k A) : d.share C x false z + d.share C x true z =
    ∑ y, d.w x y * C y z := by
  rw [share, share, ← sum_add_distrib]
  apply sum_congr rfl; intro y _
  cases f.bit y x <;> simp [hit,ind]

theorem gain_share (x : X) (b : Bool) (z : Board k A) :
    d.gain C x b z = d.M x * d.share C x b z := by
  rw [gain,share,mul_sum]
  apply sum_congr rfl; intro y _
  rw [← mul_assoc, ← mul_assoc, M_w]; ring

theorem raw_share (x : X) (z : Board k A) :
    d.raw C x z = d.M x * (d.share C x false z + d.share C x true z) := by
  simp only [share_add,mul_sum,← mul_assoc,M_w,raw]

theorem gain_pick (x : X) (z : Board k A) :
    d.gain C x (d.pick C x z) z = d.M x * max (d.share C x false z) (d.share C x true z) := by
  rw [gain_share,max_def]; unfold pick
  split <;> rename_i h <;> simp [h]

theorem slice [Fintype A] (x : X) (H : Board k A → Bool) (p : Parameters V D L)
    (hc : ∀ y, Cylinder (C y)) (m : Law (Board k A)) (W : Board k A → ℝ) (hw : ∀ z, 0 ≤ W z)
    (hd : ∀ T, Cylinder T → |m.E (fun z => W z * T z) - m.E T| ≤ D) :
    m.E (fun z => W z * d.gain C x (H z) z - 1/32 * d.raw C x z) ≤
    m.E (fun z => d.gain C x (d.pick C x z) z) + d.M x * (1/(12*V)) := by
  let u := d.share C x false
  let v := d.share C x true
  let e := Measure.tilt m W hw
  have st : Stable (Measure.base m) e D (fun _ => 1) := by
    intro T hT
    simp only [mul_one, e, Measure.tilted]; exact hd T hT
  have hp (b : Bool) (z : Board k A) : 0 ≤ d.share C x b z := by
    apply sum_nonneg; intro y _
    apply mul_nonneg (mul_nonneg (d.w_nn _ _) (ind_nonneg _))
    rcases (hc y).binary z with h|h <;> simp [h]
  have ha (z : Board k A) : u z + v z ≤ 1 := by
    rw [show u z + v z = _ from d.share_add C x z]
    apply le_trans _ (d.w_le x)
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (d.w_nn _ _)
      (by rcases (hc y).binary z with h|h <;> simp [h])
  have h := transfer_max p st (m.const 1) hc (d.share_mix C x false) (d.share_mix C x true)
    ⟨d.w x,d.w_nn x,d.w_le x,d.share_add C x⟩ (hp false) (hp true) ha
  have hm := mul_le_mul_of_nonneg_left h (d.M_nn x)
  have h₁ : e.E (fun z => d.gain C x (H z) z) ≤ d.M x * e.E (fun z => max (u z) (v z)) := by
    rw [← Measure.scale]
    apply e.mono; intro z
    rw [gain_share]
    apply mul_le_mul_of_nonneg_left _ (d.M_nn x)
    cases H z
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [Law.sub,Law.scale,← Measure.tilted _ _ hw]
  rw [funext (d.raw_share C x),funext (d.gain_pick C x),Law.scale,Law.scale]
  change e.E (fun z => d.gain C x (H z) z) - 1/32 * (d.M x * (Measure.base m).E (fun z => u z + v z)) ≤
    d.M x * (Measure.base m).E (fun z => max (u z) (v z)) + _
  dsimp only [u,v,e] at h₁ ⊢
  linarith only [hm,h₁]

def charge (H : Board k A → Bool) (W : X → Board k A → ℝ) (z : Board k A) :=
  (∑ y, d.ψ y * C y z) + ∑ x, (W x z * d.gain C x (H z) z - 1/32 * d.raw C x z)

theorem outer (hc : ∀ y, Cylinder (C y)) (z : Board k A) :
    (∑ y, d.ψ y * C y z) + ∑ x, d.gain C x (d.pick C x z) z ≤ 1 := by
  classical
  let s := fun y => decide (C y z = 1)
  have hs (y) : ind (s y) = C y z := by rcases (hc y).binary z with h|h <;> simp [ind,s,h]
  simpa only [gain,hs] using d.test s (fun x => d.pick C x z)

theorem charge_bound [Fintype A] (H : Board k A → Bool) (p : Parameters V D L)
    (hc : ∀ y, Cylinder (C y)) (m : Law (Board k A)) (W : X → Board k A → ℝ) (hw : ∀ x z, 0 ≤ W x z)
    (hd : ∀ x T, Cylinder T → |m.E (fun z => W x z * T z) - m.E T| ≤ D) :
    m.E (d.charge C H W) ≤ 1 + d.mass * (1/(12*V)) := by
  have h := m.upper (d.outer C hc)
  rw [Law.add, Law.sumE, Law.sumE] at h
  have hs := sum_le_sum (s := univ) fun x _ => d.slice C x H p hc m (W x) (hw x) (hd x)
  rw [sum_add_distrib,← sum_mul] at hs
  unfold charge
  rw [Law.add,Law.sumE,Law.sumE]
  change _ ≤ 1 + (∑ x, d.M x) * _
  linarith only [h,hs]

end NOF.Dual
