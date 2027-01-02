module

public import ExteriorChargeTransfer

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent
open Finset JetAssembly

/-- Traverse each signed coefficient once, reusing it for both derivatives. -/
structure Budget where
  mass : ℚ
  slope : ℚ
  curvature : ℚ

def measure (a : ℕ → ℚ) : ℕ → Budget
  | 0 => ⟨0,0,0⟩
  | k+1 =>
    let u := measure a k
    let c := a k
    let j := (k:ℚ)^2
    ⟨u.mass+c,u.slope+c*(2*j),u.curvature+c*(4*j*(j-1)/3)⟩

theorem measure_eq (a : ℕ → ℚ) (n : ℕ) :
    ((measure a n).mass:ℝ) = Series.mass n (fun k => a k) ∧
    ((measure a n).slope:ℝ) = Series.slope n (fun k => a k) ∧
    ((measure a n).curvature:ℝ) = Series.curvature n (fun k => a k) := by
  unfold Series.mass Series.slope Series.curvature
  induction n with
  | zero => simp [measure]
  | succ n ih =>
    rw [measure]
    simp only [sum_range_succ]
    push_cast
    rw [ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,rfl,rfl⟩

def seed (a : Budget) : Bool := decide (a.mass ≤ 0.95/10^22) && decide (a.slope ≤ 0.95/10^22)

def small (a b : Budget) : Bool :=
  decide (a.mass + 0.01*a.slope + 0.00005*a.curvature + 0.01*b.mass + 0.0001*b.slope ≤ 1/10^21)

def half (s : Strip) (f j b : Budget) : Bool :=
  let (p,q,r,u,v,c,d) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := match s with
    | .first => (30,800,70000,200,40000,60,15000)
    | .second => (300,4000,80000,2000,35000,2000,35000)
    | .third => (10,200,30000,30,4000,20,600)
  let test := fun (a : ℚ) (t : ℕ) => decide (a ≤ (t:ℚ)/2000000000000)
  test f.mass p && test f.slope q && test f.curvature r && test j.mass u &&
    test j.slope v && test b.mass c && test b.slope d

variable {s : Strip} {n : ℕ} {a b c : ℕ → ℚ}

theorem seed_sound {d : ℝ} {f : ℝ → ℝ} (hd : 0.975 ≤ d)
    (hf : Series.Represents n (fun k => a k) f) (h : seed (measure a n)) : Series.Small d f := by
  simp only [seed,Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_le (K := ℝ)] at h
  push_cast at h
  apply Series.Small.of_uniform hd hf
  · rw [← (measure_eq a n).1]
    exact h.1
  · rw [← (measure_eq a n).2.1]
    exact h.2

theorem small_sound {p : Pair} (hp : Series.Represents n (fun k => a k) p.p)
    (hq : Series.Represents n (fun k => b k) p.q)
    (h : small (measure a n) (measure b n)) : p.Small := by
  rw [small,decide_eq_true_eq,← Rat.cast_le (K := ℝ)] at h
  push_cast at h
  refine ⟨n,_,_,hp,hq,?_⟩
  rw [Series.charge,← (measure_eq a n).1,← (measure_eq a n).2.1,← (measure_eq a n).2.2,
    ← (measure_eq b n).1,← (measure_eq b n).2.1]
  exact h

theorem half_sound (h : half s (measure a n) (measure b n) (measure c n)) :
    HalfCharges s n (fun k => a k) (fun k => b k) (fun k => c k) := by
  have hh : ((measure a n).mass:ℝ) ≤ (Slope.row s).n₁*Slope.pico/2 ∧
      ((measure a n).slope:ℝ) ≤ (Slope.row s).d₁*Slope.pico/2 ∧
      ((measure a n).curvature:ℝ) ≤ (Slope.row s).dd₁*Slope.pico/2 ∧
      ((measure b n).mass:ℝ) ≤ (Slope.row s).n₂*Slope.pico/2 ∧
      ((measure b n).slope:ℝ) ≤ (Slope.row s).d₂*Slope.pico/2 ∧
      ((measure c n).mass:ℝ) ≤ (Slope.row s).n₃*Slope.pico/2 ∧
      ((measure c n).slope:ℝ) ≤ (Slope.row s).d₃*Slope.pico/2 := by
    cases s <;>
      simp only [half,Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_le (K := ℝ)] at h <;>
      norm_num [Slope.row,Slope.pico,and_assoc] at h ⊢ <;> exact h
  rw [(measure_eq a n).1,(measure_eq a n).2.1,(measure_eq a n).2.2,(measure_eq b n).1,
    (measure_eq b n).2.1,(measure_eq c n).1,(measure_eq c n).2.1] at hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hh
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end SphericalCovering.AngularLoss.Exterior.C16.Laurent
