module

public import ExteriorConeControl

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Real Set BernsteinCone

namespace CornerRows

def first : Strip → Bool | .first => true | _ => false
def ap : Strip → ℚ | .third => 6 | _ => 8
def beta : Strip → ℚ | .first => 0.65 | .second => 0.61 | .third => 0.55
def av : Strip → ℚ | .first => 12 | .second => 25 | .third => 50
def aj : Strip → ℚ | .first => 0.14 | _ => 0.13

def W (s : Strip) (k : ℕ) (w : Witness) (l : ℚ) :=
  ap s * beta s * (edge s k)^2 + l*(1+ap s*(w.L/3-1.01))

def V (s : Strip) (k : ℕ) (m : ℚ) := 1 + upperA s k*m

def price (s : Strip) (k : ℕ) (b : Box) (w : Witness) (l : ℚ) (i : ℕ) :=
  let h := b.hLo s i
  let fee := if first s then 0.001*edge s (k+1) else w.d/41
  b.vLo s i + min h ((1-1/41)*h) + l*(w.L/3-1.00001-fee)

def coeff (s : Strip) (A m : ℚ) := if first s then 0.67 else 0.78-0.22*A*m

def aux (s : Strip) (k : ℕ) (b : Box) (w : Witness) (l m : ℚ) (i : ℕ) :=
  let R := edge s (k+1)
  let a := coeff s (upperA s k) m
  let z := coeff s (lowerA s k) m
  let jp := max (a*b.cHi s i) (z*b.cHi s i) + l*(0.09*R*w.Cp + R^2/41*w.Cd - w.Bm + 0.005)
  let jm := if first s then l*(w.Bp+0.006) else
    max (-a*b.cLo s i) (-z*b.cLo s i) + l*(w.Bp-0.09*R*w.Cm+0.005)
  max 0 (max jp jm)

/-- Do not evaluate a control beyond the end of either input row. -/
def raised (D : ℕ) (p e : ℕ → ℚ) (i : ℕ) :=
  if i = 0 then p 0 else if i = D+1 then p D + e D else
    let v := (i:ℚ)/(D+1)
    v*(p (i-1)+e (i-1)) + (1-v)*p i

def test (s : Strip) (x y : ℚ) (D : ℕ) (p j : ℕ → ℚ) : Bool :=
  decide (0 < x) && (List.range (D+1)).all fun i =>
    decide (0 < p i ∧ y^2 < av s*p i*x ∧ (j i)^2 < aj s*p i*x)

def atPair (s : Strip) (k : ℕ) (b : Box) (w : Witness) (l m : ℚ) : Bool :=
  let p := price s k b w l
  let j := aux s k b w l m
  let check := test s (W s k w l) (V s k m)
  decide (0.22*upperA s k*m ≤ 0.78) &&
    if first s then check (degree s) (fun i => p i + m*b.tilt s k i) j else
      check (degree s+1) (raised (degree s) p (fun i => l*b.tilt s k i)) (raised (degree s) j 0)

end CornerRows

/-- The four corners of the enlarged rectangle. The price and auxiliary
are tested at the same control, including after degree elevation. -/
def cornerCheck (s : Strip) (k : ℕ) (b : Box) (w : Witness) : Bool :=
  let ends := [0, span s k]
  ends.all fun l => ends.all fun m => CornerRows.atPair s k b w l m

noncomputable section
open scoped Classical
open CornerRows

variable {s : Strip} {n k D : ℕ} {K T u : ℝ} {φ : Fields} {b : Box} {w : Witness} {l m : ℚ}

namespace CornerRows

private lemma first_iff : first s = true ↔ s = .first := by cases s <;> simp [first]

private lemma cast_raised (D : ℕ) (p e : ℕ → ℚ) (i : ℕ) :
    (raised D p e i : ℝ) = raiseRow D (fun j => p j) (fun j => e j) i := by
  by_cases h : i = 0
  · simp [h, raised]
  by_cases h' : i = D+1
  · simp [h', raised]
  simp only [raised, ite_eq_right h, ite_eq_right h', raiseRow]
  push_cast
  rfl

private lemma test_sound {x y : ℚ} {X Y : ℝ} {p j : ℕ → ℚ}
    (hx : (x:ℝ) ≤ X) (hy : Y ∈ Icc (0:ℝ) y) (ht : test s x y D p j = true) :
    ∀ i ≤ D, Oriented s (p i) X Y (j i) 0 := by
  intro i hi
  obtain ⟨hx₀,h⟩ := Bool.and_eq_true_iff.mp ht
  have hx' : 0 ≤ (x:ℝ) := Rat.cast_nonneg.mpr (of_decide_eq_true hx₀).le
  have hv : (av s:ℝ) = s.b.av := by cases s <;> norm_num [av, Strip.b]
  have hj : (aj s:ℝ) = s.b.aj := by cases s <;> norm_num [aj, Strip.b]
  have he := List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  simp only [decide_eq_true_eq] at he
  have hp : 0 ≤ (p i:ℝ) := Rat.cast_nonneg.mpr he.1.le
  have hv' := (Rat.cast_le (K := ℝ)).mpr he.2.1.le
  have hj' := (Rat.cast_le (K := ℝ)).mpr he.2.2.le
  push_cast at hv' hj'
  rw [hv] at hv'
  rw [hj] at hj'
  refine ⟨hp, hx'.trans hx, (pow_le_pow_left₀ hy.1 hy.2 2).trans (hv'.trans ?_), ?_⟩
  · exact mul_le_mul_of_nonneg_left hx (mul_nonneg (by cases s <;> norm_num [Strip.b]) hp)
  · refine le_trans ?_ (hj'.trans (mul_le_mul_of_nonneg_left hx
      (mul_nonneg (by cases s <;> norm_num [Strip.b]) hp)))
    rcases le_total 0 (j i:ℝ) with h|h
    · rw [max_eq_left h, max_eq_right h]
    · rw [max_eq_right h, max_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _

private lemma weight_le (hs : s.Covers n K) (cell : Cell s k K) (hl : 0 ≤ (l:ℝ))
    (hL : (w.L:ℝ)/3 ≤ centerPrice s n K) : (W s k w l:ℝ) ≤ weight s n K l := by
  have ha : (ap s:ℝ) = s.b.ap := by cases s <;> norm_num [ap, Strip.b]
  have hb : (beta s:ℝ) = s.b.beta := by cases s <;> norm_num [beta, Strip.b]
  have ha₀ : 0 ≤ s.b.ap := by cases s <;> norm_num [Strip.b]
  have hb₀ : 0 ≤ s.b.beta := by cases s <;> norm_num [Strip.b]
  unfold W weight
  push_cast
  rw [ha,hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (cell.squared hs).1 (mul_nonneg ha₀ hb₀))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub hL le_rfl) ha₀)) hl)

private lemma row_sound (hs : s.Covers n K) (cell : Cell s k K) (hl : 0 ≤ (l:ℝ))
    (hm : 0 ≤ (m:ℝ)) (hL : (w.L:ℝ)/3 ≤ centerPrice s n K) (hu : u ∈ Icc (0:ℝ) 1)
    (hc : atPair s k b w l m = true) :
    let B := bernstein (degree s) u hu.1 hu.2
    let t := B.mean (fun i => (b.tilt s k i.val:ℝ))
    Oriented s (B.mean (fun i => (price s k b w l i.val:ℝ)) +
      (if s = .first then (m:ℝ)*t else u*((l:ℝ)*t))) (weight s n K l)
      (1+n*regularA n K*m) (B.mean (fun i => (aux s k b w l m i.val:ℝ))) 0 := by
  have ha : 0 ≤ n*regularA n K := mul_nonneg (Nat.cast_nonneg _) hs.bounds.2.2.2.2.2.1
  have hv : 1+n*regularA n K*m ∈ Icc (0:ℝ) (V s k m) := by
    unfold V
    push_cast
    exact ⟨by positivity, add_le_add le_rfl (mul_le_mul_of_nonneg_right (cell.regular hs).2 hm)⟩
  have hw := weight_le hs cell hl hL
  have ht := (Bool.and_eq_true_iff.mp hc).2
  by_cases h : s = .first
  · simp only [first_iff, ite_eq_left h] at ht ⊢
    simpa only [Rat.cast_add, Rat.cast_mul, Weights.mean_add, Weights.mean_mul] using
      oriented_mean hu (test_sound hw hv ht)
  · simp only [first_iff, ite_eq_right h] at ht ⊢
    have he := test_sound hw hv ht
    simp only [cast_raised, Pi.zero_apply, Rat.cast_zero, Rat.cast_mul] at he
    simpa only [Weights.mean_mul] using oriented_raiseRow hu he

private lemma min_mul {x a z t : ℝ} (h : x ∈ Icc a z) : min (a*t) (z*t) ≤ x*t := by
  rcases le_total 0 t with ht|ht
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 ht)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 ht)

private lemma max_mul {x a z t : ℝ} (h : x ∈ Icc a z) : x*t ≤ max (a*t) (z*t) := by
  rcases le_total 0 t with ht|ht
  · exact (mul_le_mul_of_nonneg_right h.2 ht).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right h.1 ht).trans (le_max_left _ _)

private lemma price_le (hs : s.Covers n K) (cell : Cell s k K) (r : Realizes s n K φ b)
    (hg : |φ.g T| ≤ 0.00001) (hL : (w.L:ℝ)/3 ≤ centerPrice s n K) (hd : 0 ≤ w.d)
    (hl : 0 ≤ (l:ℝ)) (hm : 0 ≤ (m:ℝ)) (hu : u ∈ Icc (0:ℝ) 1) :
    let B := bernstein (degree s) u hu.1 hu.2
    let t := B.mean (fun i => (b.tilt s k i.val:ℝ))
    B.mean (fun i => (price s k b w l i.val:ℝ)) +
      (if s = .first then (m:ℝ)*t else u*((l:ℝ)*t)) ≤ leftPrice s n K T w.d φ l m u := by
  intro B t
  have htau : 1/(n:ℝ) ≤ 1/41 := one_div_le_one_div_of_le (by norm_num) hs.1
  have htau₀ : 0 ≤ 1/(n:ℝ) := by positivity
  have ha : 0 ≤ n*regularA n K := mul_nonneg (Nat.cast_nonneg _) hs.bounds.2.2.2.2.2.1
  have hv (i : ℕ) (hi : i ≤ degree s) : (b.vLo s i:ℝ) ≤ r.C i + φ.g T := by
    unfold Box.vLo
    push_cast
    linarith only [(r.c i hi).1, (abs_le.mp hg).1]
  have ht : t ≤ min 0 (n*regularA n K*(φ.C u + φ.g T)-φ.H u) := by
    apply le_min
    · exact (B.mean_mono (fun i => Rat.cast_le.mpr (min_le_left 0 _ : b.tilt s k i.val ≤ 0))).trans_eq
        (by simp [Weights.mean_const])
    · have h (i : Fin (degree s+1)) : (b.tilt s k i.val:ℝ) ≤
          n*regularA n K*(r.C i.val + φ.g T)-r.H i.val := by
        have hi := Nat.le_of_lt_succ i.isLt
        unfold Box.tilt
        push_cast
        exact (min_le_right _ _).trans (sub_le_sub
          ((min_mul (cell.regular hs)).trans (mul_le_mul_of_nonneg_left (hv i.val hi) ha)) (r.h _ hi).2)
      rw [r.cexact u hu, r.hexact u hu]
      simpa only [Weights.mean_sub, Weights.mean_mul, Weights.mean_add, Weights.mean_const] using B.mean_mono h
  let fee : ℝ := if s = .first then 0.001*√K else w.d/n
  have hf : (↑(if first s then 0.001*edge s (k+1) else w.d/41 : ℚ) : ℝ) ≥ fee := by
    unfold fee
    by_cases h : s = .first
    · simp only [first_iff, ite_eq_left h]
      push_cast
      exact mul_le_mul_of_nonneg_left cell.upper (by norm_num)
    · simp only [first_iff, ite_eq_right h]
      push_cast
      exact div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hd) (by norm_num) hs.1
  have hp : B.mean (fun i => (price s k b w l i.val:ℝ)) ≤
      (φ.C u + φ.g T + (1-1/(n:ℝ))*φ.H u) + (l:ℝ)*(centerPrice s n K-1.00001-fee) := by
    have h (i : Fin (degree s+1)) : (price s k b w l i.val:ℝ) ≤
        r.C i.val + φ.g T + (1-1/(n:ℝ))*r.H i.val + (l:ℝ)*(centerPrice s n K-1.00001-fee) := by
      have hi := Nat.le_of_lt_succ i.isLt
      have hτ : 1-1/(n:ℝ) ∈ Icc (1-1/41) 1 := ⟨by linarith, by linarith⟩
      unfold price
      push_cast
      refine add_le_add (add_le_add (hv _ hi) ?_) (mul_le_mul_of_nonneg_left
        (sub_le_sub (sub_le_sub hL le_rfl) hf) hl)
      have hm' := min_mul (t := (b.hLo s i.val:ℝ)) hτ
      rw [one_mul, min_comm] at hm'
      exact hm'.trans (mul_le_mul_of_nonneg_left (r.h _ hi).1 (by linarith))
    rw [r.cexact u hu, r.hexact u hu]
    simpa only [Weights.mean_add, Weights.mean_mul, Weights.mean_const] using B.mean_mono h
  by_cases h : s = .first
  · simp only [leftPrice, ite_eq_left h, fee] at hp ⊢
    linarith only [hp, mul_le_mul_of_nonneg_left (ht.trans (min_le_right _ _)) hm]
  · simp only [leftPrice, ite_eq_right h, fee, tiltPenalty] at hp ⊢
    linarith only [hp, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hl) hu.1]

private lemma aux_le (hs : s.Covers n K) (cell : Cell s k K) (r : Realizes s n K φ b)
    (hCm : w.Cm ≤ 0) (hCp : 0 ≤ w.Cp) (hCd : 0 ≤ w.Cd)
    (hl : 0 ≤ (l:ℝ)) (hm : 0 ≤ (m:ℝ)) (hu : u ∈ Icc (0:ℝ) 1)
    (hc : 0.22*upperA s k*m ≤ 0.78) :
    let J := (bernstein (degree s) u hu.1 hu.2).mean (fun i => (aux s k b w l m i.val:ℝ))
    leftPlus s n K w.Bm w.Cp w.Cd φ l m u ≤ J ∧ leftMinus s n K w.Bp w.Cm φ l m u ≤ J := by
  let B := bernstein (degree s) u hu.1 hu.2
  let a : ℝ := coeff s (upperA s k) m
  let z : ℝ := coeff s (lowerA s k) m
  let x : ℝ := if s = .first then 0.67 else 0.78-0.22*(n*regularA n K)*m
  have hax : 0 ≤ a ∧ x ∈ Icc a z := by
    unfold a z x coeff
    by_cases h : s = .first
    · simp only [first_iff, ite_eq_left h]
      norm_num
    · simp only [first_iff, ite_eq_right h]
      have h' := (Rat.cast_le (K := ℝ)).mpr hc
      push_cast at h' ⊢
      have mono {p q : ℝ} (he : p ≤ q) : 0.22*p*m ≤ 0.22*q*m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hm
      exact ⟨sub_nonneg.mpr h', sub_le_sub le_rfl (mono (cell.regular hs).2),
        sub_le_sub le_rfl (mono (cell.regular hs).1)⟩
  have hx := hax.1.trans hax.2.1
  have hR := mul_le_mul_of_nonneg_left cell.upper (by norm_num : (0:ℝ) ≤ 0.09)
  have hK : K/n ≤ (edge s (k+1):ℝ)^2/41 :=
    (div_le_div_of_nonneg_right (cell.squared hs).2 (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hs.1)
  have jp (i : Fin (degree s+1)) : x*r.C i.val +
      (l:ℝ)*(0.09*√K*w.Cp + K/n*w.Cd - w.Bm + 0.005) ≤ (aux s k b w l m i.val:ℝ) := by
    have hi := Nat.le_of_lt_succ i.isLt
    unfold aux
    push_cast
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    exact add_le_add ((mul_le_mul_of_nonneg_left (r.c _ hi).2 hx).trans (max_mul hax.2))
      (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub (add_le_add
        (mul_le_mul_of_nonneg_right hR (Rat.cast_nonneg.mpr hCp))
        (mul_le_mul_of_nonneg_right hK (Rat.cast_nonneg.mpr hCd))) le_rfl) le_rfl) hl)
  constructor
  · rw [leftPlus, r.cexact u hu]
    simpa only [Weights.mean_add, Weights.mean_mul, Weights.mean_const] using B.mean_mono jp
  · by_cases h : s = .first
    · have jm (i : Fin (degree s+1)) : (l:ℝ)*(w.Bp+0.006) ≤ (aux s k b w l m i.val:ℝ) := by
        simp only [aux, first_iff, ite_eq_left h]
        push_cast
        exact (le_max_right _ _).trans (le_max_right _ _)
      simpa only [leftMinus, ite_eq_left h, Weights.mean_const] using B.mean_mono jm
    · have jm (i : Fin (degree s+1)) : -x*r.C i.val +
          (l:ℝ)*(w.Bp-0.09*√K*w.Cm+0.005) ≤ (aux s k b w l m i.val:ℝ) := by
        have hi := Nat.le_of_lt_succ i.isLt
        simp only [aux, first_iff, ite_eq_right h]
        push_cast
        refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
        have h' := max_mul (t := (b.cLo s i.val:ℝ))
          (show -x ∈ Icc (-z) (-a) from ⟨neg_le_neg hax.2.2, neg_le_neg hax.2.1⟩)
        rw [max_comm] at h'
        exact add_le_add ((mul_le_mul_of_nonpos_left (r.c _ hi).1 (neg_nonpos.mpr hx)).trans h')
          (mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub le_rfl
            (mul_le_mul_of_nonpos_right hR (Rat.cast_nonpos.mpr hCm))) le_rfl) hl)
      simp only [leftMinus, ite_eq_right h, r.cexact u hu]
      simpa only [x, ite_eq_right h, Weights.mean_add, Weights.mean_mul, Weights.mean_const] using B.mean_mono jm

end CornerRows

/-- Propagate the four finite tests to all polynomial arguments, preserving
both orientations of the auxiliary and the signed mixed term. -/
theorem corner_sound (hs : s.Covers n K) (cell : Cell s k K) (r : Realizes s n K φ b)
    (hg : |φ.g T| ≤ 0.00001) (hL : (w.L:ℝ)/3 ≤ centerPrice s n K)
    (hCm : w.Cm ≤ 0) (hCp : 0 ≤ w.Cp) (hCd : 0 ≤ w.Cd) (hd : 0 ≤ w.d)
    (hc : cornerCheck s k b w = true) :
    ∀ u ∈ Icc (0:ℝ) 1, ∀ l ∈ ({0,(span s k:ℝ)} : Set ℝ), ∀ m ∈ ({0,(span s k:ℝ)} : Set ℝ),
      corner s n K T w.d w.Bm w.Bp w.Cm w.Cp w.Cd φ l m u := by
  have endpoint (v : ℝ) (hv : v ∈ ({0,(span s k:ℝ)} : Set ℝ)) :
      ∃ q ∈ [0,span s k], 0 ≤ (q:ℝ) ∧ v = q := by
    rcases hv with h|h
    · exact ⟨0, by simp, by simp, by simpa using h⟩
    · exact ⟨span s k, by simp, cell.span_bound.1.trans cell.span_bound.2, h⟩
  intro u hu l hl m hm
  obtain ⟨q,hq,hl₀,rfl⟩ := endpoint l hl
  obtain ⟨p,hp,hm₀,rfl⟩ := endpoint m hm
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc q hq) p hp
  have ha := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
  obtain ⟨hjp,hjm⟩ := aux_le hs cell r hCm hCp hCd hl₀ hm₀ hu ha
  exact oriented_mono (row_sound hs cell hl₀ hm₀ hL hu ht)
    (price_le hs cell r hg hL hd hl₀ hm₀ hu) hjp hjm

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
