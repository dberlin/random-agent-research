module

public import ExteriorConeBandSeries
public import ExteriorConeContractNorm
import all ExteriorLaurentGrid
import all ExteriorPlaneOps

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Reference
open Finset Polynomial Ops Laurent

/-- Signed τ Laurent coefficients at scale 2^50, indexed by ordinary T,
radius and z modes respectively. The origin in each line is index 11. -/
abbrev Grid := ℕ → ℕ → ℕ → List ℤ

/-- The two layouts are reconstructed independently from short literals.
A nonzero witness stores the twelve nonnegative τ modes with a 64-bit bias. -/
def expand (z : ℕ) : List ℤ :=
  if z = 0 then [] else (List.range 23).map fun l =>
    (((z >>> (64*Nat.dist l 11)) % 2^64 : ℕ) : ℤ) - 2^63

def wordOfRows (rows : List ℤ) : ℤ :=
  (rows.foldr (fun (z acc : ℤ) => z + (acc <<< (224*53))) (0:ℤ)) <<< (224*15)

def line (a : Grid) (j i k : ℕ) : List ℤ :=
  if j ≤ 15 ∧ i < 10 then a j i k else []

def total {s w : ℕ} (f : ℕ → Data s w) : ℕ → Data s w
  | 0 => 0
  | n+1 => total f n + f n

def pack {s w : ℕ} (c : List ℤ) : Data s w :=
  total (fun l => Data.monomial l 0 (c[l]?.getD 0)) 23

def phase (j : ℕ) (c : List ℤ) : Data 25 127 :=
  let b := pack c
  b.shift 0 (15+j) + b.shift 0 (15-j)

def radial (i : ℕ) : ℤ := if i = 0 then 2 else 1

def old (a : Grid) (d i k : ℕ) : Laurent 25 127 :=
  ⟨(total (fun j => phase j (line a j i k)) (d+1)).scale (radial i), 11, 15, 2^52⟩

def checkOld (a : Grid) (d : ℕ) (t : Slab.Table) (k i : ℕ) : Bool :=
  (t.band k i - old a d i k).data.charge == 0

def transposed (a : Grid) (j i : ℕ) : Data 53 223 :=
  total (fun k => (pack (line a j i k)).shift 15 k) 32

def output (z : ℤ) : Data 53 223 := ⟨53, 36, 53*36*2^64, z⟩

def checkNew (a : Grid) (b : ℕ → ℕ → Data 53 223) (j i : ℕ) : Bool :=
  let q := transposed a j i
  let v := b j i
  decide (q.cols ≤ 53 ∧ q.rows ≤ 36 ∧ q.budget ≤ v.budget ∧
    v.cols = 53 ∧ v.rows = 36 ∧ q.word = v.word)

noncomputable section

def polyLine (c : List ℤ) : Polynomial ℤ :=
  ∑ l ∈ range 23, Polynomial.C (c[l]?.getD 0) * X^l

def value (u : ℂ) (c : List ℤ) : ℂ :=
  eval₂RingHom (Int.castRingHom ℂ) u (polyLine c) / u^11

variable {s w : ℕ} {a : Grid} {j i k d : ℕ} {u v : ℂ} {Y : ℝ}

lemma total_models {f : ℕ → Data s w} {p : ℕ → Plane} (h : ∀ m, Models (f m) (p m)) (n : ℕ) :
    Models (total f n) (∑ m ∈ range n, p m) := by
  induction n with
  | zero => simpa [total] using (Models.zero (stride := s) (w := w))
  | succ n ih => rw [total, sum_range_succ]; exact ih.add (h n)

lemma pack_models (c : List ℤ) : Models (pack c : Data s w) (Polynomial.C (polyLine c)) := by
  unfold pack polyLine
  rw [map_sum]
  apply total_models
  intro l
  simpa using (Models.monomial (stride := s) (w := w) l 0 (c[l]?.getD 0))

def asPlane (a : Grid) (j i : ℕ) : Plane :=
  ∑ k ∈ range 32, Polynomial.C (polyLine (line a j i k) * X^15) * X^k

lemma models {b : ℕ → ℕ → Data 53 223} (h : checkNew a b j i = true) :
    Models (b j i) (asPlane a j i) ∧ Plane.Box (asPlane a j i) 53 36 := by
  have hp : Models (transposed a j i) (asPlane a j i) := by
    apply total_models
    intro k
    simpa only [map_mul, map_pow] using
      (pack_models (s := 53) (w := 223) (line a j i k)).shift 15 k
  simp only [checkNew, decide_eq_true_eq] at h
  obtain ⟨hc,hr,hm,hx,hy,hw⟩ := h
  have hb : Plane.Box (asPlane a j i) 53 36 :=
    ⟨hp.box.hy.trans_le hr, fun m _ => (hp.degree m).trans_le hc⟩
  exact ⟨⟨by rw [hx,hy]; exact hb, hp.mass.trans (Int.ofNat_le.mpr hm), hw.symm.trans hp.word⟩, hb⟩

private lemma phase_models (j : ℕ) (c : List ℤ) :
    Models (phase j c) (Polynomial.C (polyLine c) * X^(15+j) + Polynomial.C (polyLine c) * X^(15-j)) := by
  have h := pack_models (s := 25) (w := 127) c
  simpa [phase] using (h.shift 0 (15+j)).add (h.shift 0 (15-j))

private lemma phase_eval (hv : v ≠ 0) (ht : v+v⁻¹ = 2*(Y:ℂ)) (a : Grid) (j i k : ℕ) :
    Plane.atXY u v (Polynomial.C (polyLine (line a j i k)) * X^(15+j) +
      Polynomial.C (polyLine (line a j i k)) * X^(15-j)) =
      2 * (cheb Y j:ℂ) * eval₂RingHom (Int.castRingHom ℂ) u (polyLine (line a j i k)) * v^15 := by
  by_cases hj : j ≤ 15
  · have he : v^(15-j) = v^15 * (v⁻¹)^j := by
      rw [inv_pow, pow_sub₀ v hv hj]
    have hh := Laurent.symmetric hv ht j
    simp only [map_add, map_mul, map_pow, Plane.atXY, coe_eval₂RingHom, eval₂_C, eval₂_X]
    rw [hh,he,pow_add]
    ring
  · simp [line,hj,polyLine]

def modes (a : Grid) (d i k : ℕ) (u : ℂ) (Y : ℝ) : ℂ :=
  ∑ j ∈ range (d+1), (cheb Y j : ℂ) * value u (line a j i k) / 2^50

lemma eval_old (hu : u ≠ 0) (hv : v ≠ 0) (ht : v+v⁻¹ = 2*(Y:ℂ))
    (a : Grid) (d i k : ℕ) :
    Eval u v (old a d i k) ((radial i:ℂ) * modes a d i k u Y / 2) := by
  refine ⟨by change 0 < 2^52; decide, _, (total_models
    (fun j => phase_models j (line a j i k)) (d+1)).scale (radial i), ?_⟩
  rw [map_mul, map_intCast, map_sum]
  simp only [old, phase_eval hv ht, modes, value, Nat.cast_pow, Nat.cast_ofNat,
    mul_sum, sum_div, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  field_simp

lemma eval_eq {t : Slab.Table} {c : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ht : v+v⁻¹ = 2*(Y:ℂ)) (h : checkOld a d t k i = true)
    (hc : Eval u v (t.band k i) c) :
    c.re = ((radial i:ℝ) * (modes a d i k u Y).re / 2) := by
  have e := eval_old (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
    (norm_ne_zero_iff.mp (by rw [hv]; norm_num)) ht a d i k
  have hbound := (hc.sub e).bound hu hv
  simp only [checkOld, beq_iff_eq] at h
  rw [Laurent.charge, h] at hbound
  simp at hbound
  simpa [← Complex.ofReal_intCast] using (sub_eq_zero.mp hbound)

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Reference
