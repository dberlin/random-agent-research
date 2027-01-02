module

public import SignedProductMoments
public import SignedRegularShape
public import SignedGaussianFinite
public import FixedBox

@[expose] public section
namespace SphericalCovering.SignedRegularBoxes
open SignedProductMoments SignedRegularShape SignedGaussianFinite AngularLoss Set FixedBox

/-- Store the reciprocal weights. This keeps both occurrences of `w` in
`(w+S)/w²` on the same side of the interval. -/
structure Window where
  p : FixedBox
  l : FixedBox
  a : FixedBox

def window (b : Box) : Window :=
  let p := ((FixedBox.nat b.N).sub (.nat 1)).join (.nat 398)
  let l := ((FixedBox.nat b.first).join (.nat b.stop)).div (.nat 4) |>.sub (.nat 1)
  ⟨p,l,l.inv.sub p.inv⟩

structure Mem (b : Window) (p : ℕ) (K : ℝ) : Prop where
  dim : b.p.Contains (p:ℝ)
  width : b.l.Contains (K-1)
  reciprocal : b.a.Contains (w p K)⁻¹

variable {p : ℕ} {K m v : ℝ} {b : Window} {s : FixedBox}

lemma window_mem {i : Box} (h : Law p K m) (hl : i.N ≤ p+1) (hu : p ≤ 398)
    (hk : K ∈ Icc i.k i.u) : Mem (window i) p K := by
  have hp : 0 < (p:ℝ) := h.hp
  have h₁ := (nat_at i.N).sub (nat_at 1)
  have h₂ := h₁.join (nat_at 398) (z := (p:ℝ)) (by
    apply Icc_subset_uIcc
    norm_num
    exact ⟨by linarith [show (i.N:ℝ) ≤ p+1 by exact_mod_cast hl],by exact_mod_cast hu⟩)
  have h₃ := (nat_at i.first).join (nat_at i.stop) (z := K*4) (by
    apply Icc_subset_uIcc
    simp only [Box.k,Box.u,mem_Icc] at hk
    exact ⟨by linarith [hk.1],by linarith [hk.2]⟩)
  have h₄ := (h₃.div (nat_at 4)).sub (nat_at 1)
  norm_num at h₄
  have he : (w p K)⁻¹ = (K-1)⁻¹ - (p:ℝ)⁻¹ := by
    have := h.kp
    rw [w,inv_div,regularD]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring
  refine ⟨h₂,h₄,?_⟩
  rw [he]
  exact h₄.inv.sub h₂.inv

def initial := (FixedBox.nat 1).join (.nat 2)

def clamp (t : FixedBox) := (t.max (.nat 1)).min (.nat 2)

lemma initial_mem (h : Law p K m) : initial.Contains (SignedProductMoments.S p K m) := by
  exact (nat_at 1).join (nat_at 2) (Icc_subset_uIcc (by norm_num; exact h.S_bounds))

lemma clamp_mem (h : Law p K m) (hs : s.Contains (SignedProductMoments.S p K m)) :
    (clamp s).Contains (SignedProductMoments.S p K m) := by
  have H := (hs.max (nat_at 1)).min (nat_at 2)
  simp only [Nat.cast_one,Nat.cast_ofNat,max_eq_left h.S_bounds.1,min_eq_left h.S_bounds.2] at H
  exact H

def offset (a s : FixedBox) := (FixedBox.nat 1).add (s.mul a)
def tilt (b : Window) (s : FixedBox) := (offset b.a s).inv
def arg (b : Window) (s : FixedBox) := b.a.mul (offset b.a s)

lemma offset_mem {a : FixedBox} {x : ℝ} (ha : a.Contains x) (hs : s.Contains v) :
    (offset a s).Contains (1+v*x) := by
  simpa only [offset,Nat.cast_one] using (nat_at 1).add (hs.mul ha)

lemma tilt_mem (h : Law p K m) (hb : Mem b p K) (hs : s.Contains (SignedProductMoments.S p K m)) :
    (tilt b s).Contains (τ K m) := by
  rw [h.tau_eq,show w p K / (w p K + SignedProductMoments.S p K m) =
    (1 + SignedProductMoments.S p K m * (w p K)⁻¹)⁻¹ by
      rw [← div_eq_mul_inv,← div_self h.w_pos.ne',← add_div,inv_div]]
  exact (offset_mem hb.reciprocal hs).inv

lemma arg_mem (hb : Mem b p K) (hs : s.Contains (SignedProductMoments.S p K m)) :
    (arg b s).Contains (z p K m) := by
  have he : z p K m = (w p K)⁻¹ * (1 + SignedProductMoments.S p K m * (w p K)⁻¹) := by
    by_cases h : w p K = 0
    · simp [z,h]
    · unfold z
      field_simp
  rw [he]
  exact hb.reciprocal.mul (offset_mem hb.reciprocal hs)

/-- Inclusive cell endpoints; the upper endpoint belongs to the last
closed cell even when the product is an exact multiple of the scale. -/
def first (u : FixedBox) (d : ℕ) := (u.lo * d / FixedBox.S).toNat
def last (u : FixedBox) (d : ℕ) := ((u.hi * d - 1) / FixedBox.S).toNat

lemma cells {u : FixedBox} {d : ℕ} (hd : 0 < d) (hu : u.Contains v) (ok : u.ok = true)
    (hv : 0 ≤ v) : v ∈ Icc ((first u d:ℝ)/d) (((last u d:ℝ)+1)/d) := by
  obtain ⟨h₁,h₂⟩ := hu ok
  have hS : 0 < FixedBox.S := by decide
  have hs : (0:ℝ) < FixedBox.S := by exact_mod_cast hS
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [div_le_iff₀ hD]
    by_cases hl : 0 ≤ u.lo * d / FixedBox.S
    · have hq := Int.ediv_mul_le (u.lo * d) hS.ne'
      have hr : (first u d:ℝ)*FixedBox.S ≤ (u.lo:ℝ)*d := by
        exact_mod_cast (by rw [first,Int.toNat_of_nonneg hl]; exact hq :
          (first u d:ℤ)*FixedBox.S ≤ u.lo*d)
      apply ((le_div_iff₀ hs).mpr hr).trans
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right h₁ hD.le
    · rw [first,Int.toNat_of_nonpos (not_le.mp hl).le,Nat.cast_zero]
      exact mul_nonneg hv hD.le
  · rw [le_div_iff₀ hD]
    have hq := Int.lt_ediv_add_one_mul_self (u.hi*d-1) hS
    have hq' : u.hi*d ≤ ((last u d:ℤ)+1)*FixedBox.S := by
      exact le_trans (by linarith only [hq] : u.hi*d ≤ ((u.hi*d-1)/FixedBox.S+1)*FixedBox.S)
        (mul_le_mul_of_nonneg_right (by unfold last; omega) hS.le)
    have hr : (u.hi:ℝ)*d ≤ ((last u d:ℝ)+1)*FixedBox.S := by exact_mod_cast hq'
    apply (mul_le_mul_of_nonneg_right h₂ hD.le).trans
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hs).mpr hr

end SphericalCovering.SignedRegularBoxes
