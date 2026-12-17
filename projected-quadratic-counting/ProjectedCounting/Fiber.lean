import Mathlib

/-! A nonempty common zero set of k binary quadratics has density at least 4⁻ᵏ.
We measure degree by finite differences, so no choice of monomial ordering is needed. -/
namespace ProjectedCounting
open scoped Classical
noncomputable section

abbrev Bit := ZMod 2
abbrev Dual₂ (V : Type*) [AddCommGroup V] [Module Bit V] := V →ₗ[Bit] Bit

variable {V : Type*} [AddCommGroup V]

def delta (f : V → Bit) (h x : V) := f (x+h) - f x

def DegreeLE : ℕ → (V → Bit) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ h, DegreeLE n (delta f h)

namespace DegreeLE
variable {f g : V → Bit} {n m : ℕ}

theorem const (c : Bit) (n : ℕ) : DegreeLE n (fun _ : V => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ => ih (c-c)

theorem add (hf : DegreeLE n f) (hg : DegreeLE n g) :
    DegreeLE n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ n ih =>
    intro h
    convert ih (hf h) (hg h) using 1
    ext x : 1
    simp only [delta]
    ring

theorem shift (hf : DegreeLE n f) (a : V) : DegreeLE n (fun x => f (x+a)) := by
  induction n generalizing f with
  | zero => exact fun x y => hf (x+a) (y+a)
  | succ n ih =>
    intro h
    convert ih (hf h) using 1
    funext x
    simp only [delta, add_right_comm x h a]

theorem mul (hf : DegreeLE n f) (hg : DegreeLE m g) :
    DegreeLE (n+m) (fun x => f x * g x) := by
  induction n generalizing m f g with
  | zero =>
    rw [Nat.zero_add]
    induction m generalizing g with
    | zero => exact fun x y => congrArg₂ (· * ·) (hf x y) (hg x y)
    | succ m ih =>
      intro h
      convert ih (hg h) using 1
      funext x
      simp only [delta, hf (x+h) x, mul_sub]
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      rw [Nat.add_zero]
      intro h
      convert ih (m := 0) (hf h) hg using 1
      funext x
      simp only [delta, hg (x+h) x, sub_mul]
    | succ m jh =>
      rw [Nat.add_succ]
      intro h
      have a := ih (hf h) (hg.shift h)
      rw [show n + (m+1) = n+1+m by omega] at a
      convert a.add (jh (hg h)) using 1
      funext x
      simp only [delta]
      ring

theorem prod {ι : Type*} (s : Finset ι) (p : ι → V → Bit)
    (hp : ∀ i, DegreeLE n (p i)) : DegreeLE (s.card*n) (fun x => ∏ i ∈ s, p i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (V := V) 1 0)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm (s.card*n) n]
    exact (hp i).mul ih

end DegreeLE

variable [Fintype V]

def weight (f : V → Bit) : ℚ := ∑ v, if f v = 0 then 0 else 1

theorem weight_lower {f : V → Bit} {d : ℕ} (hf : DegreeLE d f) (hne : ∃ x, f x ≠ 0) :
    (Fintype.card V : ℚ) ≤ 2^d * weight f := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    have : ∀ y, f y ≠ 0 := fun y => by rwa [hf y x]
    simp [weight, this]
  | succ d ih =>
    by_cases h : ∀ x y, f x = f y
    · obtain ⟨x,hx⟩ := hne
      have nz : ∀ y, f y ≠ 0 := fun y => by rwa [h y x]
      simp [weight, nz]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    push Not at h
    obtain ⟨x,y,hxy⟩ := h
    let a := x-y
    have ht : ∃ z, delta f a z ≠ 0 := ⟨y, by simpa [delta, a, sub_ne_zero] using hxy⟩
    have hw : weight (delta f a) ≤ weight f + weight f := by
      let u : V → ℚ := fun v => if f v = 0 then 0 else 1
      change (∑ v, if delta f a v = 0 then (0:ℚ) else 1) ≤ (∑ v, u v) + ∑ v, u v
      have shift : (∑ v, u (v+a)) = ∑ v, u v := Equiv.sum_comp (Equiv.addRight a) u
      refine le_trans (b := ∑ v, (u (v+a) + u v)) ?_ (by rw [Finset.sum_add_distrib, shift])
      apply Finset.sum_le_sum
      intro v _
      simp only [u, delta]
      split_ifs <;> grind
    calc
      _ ≤ _ := ih (hf a) ht
      _ ≤ 2^d * (weight f + weight f) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring

variable {K : Type*} [AddCommGroup K] [Module Bit K] [FiniteDimensional Bit K]

/-- Common zero density of a family indexed linearly by K. -/
def density (q : V → Dual₂ K) : ℚ :=
  (∑ v, if q v = 0 then (1 : ℚ) else 0) / Fintype.card V

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide

theorem density_lower (q : V → Dual₂ K) (hq : ∀ l : K, DegreeLE 2 (fun v => q v l))
    (h : ∃ v, q v = 0) : 1 / (2:ℚ)^(2 * Module.finrank Bit K) ≤ density q := by
  let k := Module.finrank Bit K
  let B := Module.finBasis Bit K
  let p : Fin k → V → Bit := fun i v => 1 + q v (B i)
  let f := fun v => ∏ i, p i v
  have hp : ∀ i, DegreeLE 2 (p i) := fun i => (DegreeLE.const 1 2).add (hq (B i))
  have hf : DegreeLE (2*k) f := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_comm k 2] using
      DegreeLE.prod Finset.univ p hp
  have hz (v : V) : f v ≠ 0 ↔ q v = 0 := by
    constructor
    · intro hn
      apply B.ext
      intro i
      change q v (B i) = 0
      rcases bit_cases (q v (B i)) with hi | hi
      · exact hi
      exfalso
      apply hn
      exact Finset.prod_eq_zero_iff.mpr ⟨i, Finset.mem_univ _, by simp [p, hi]; decide⟩
    · intro he
      simp [f, p, he]
  obtain ⟨v,hv⟩ := h
  have hw := weight_lower hf ⟨v, (hz v).mpr hv⟩
  have hw' : weight f = ∑ u, if q u = 0 then (1 : ℚ) else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = 0 <;> simp [← hz, hu]
  rw [hw'] at hw
  unfold density
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ ((2:ℚ)^_)]
  exact hw

end
end ProjectedCounting
