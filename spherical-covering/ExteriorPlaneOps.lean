module

public import ExteriorPlane

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Ops
open Polynomial Finset PackedSigns

/-! Arithmetic uses the signed word alone. The support and mass estimates
may exceed the chosen encoding capacity at intermediate steps: only the
final compression needs a no-overlap and no-carry check. -/
structure Data (stride w : ℕ) where
  cols : ℕ
  rows : ℕ
  budget : ℕ
  word : ℤ

variable {stride w : ℕ}

structure Models (d : Data stride w) (p : Plane) : Prop where
  box : Plane.Box p d.cols d.rows
  mass : Plane.mass p ≤ (d.budget : ℤ)
  word : d.word = Plane.encode w stride p

namespace Data

def monomial (i j : ℕ) (a : ℤ) : Data stride w :=
  ⟨i+1, j+1, a.natAbs, a <<< ((w+1)*(i+stride*j))⟩

def xPow (i : ℕ) : Data stride w := monomial i 0 1
def yPow (j : ℕ) : Data stride w := monomial 0 j 1

instance : Zero (Data stride w) := ⟨monomial 0 0 0⟩
instance : One (Data stride w) := ⟨monomial 0 0 1⟩

def add (d e : Data stride w) : Data stride w :=
  ⟨max d.cols e.cols, max d.rows e.rows, d.budget + e.budget, d.word + e.word⟩

def neg (d : Data stride w) : Data stride w :=
  ⟨d.cols, d.rows, d.budget, -d.word⟩

def sub (d e : Data stride w) : Data stride w :=
  ⟨max d.cols e.cols, max d.rows e.rows, d.budget + e.budget, d.word - e.word⟩

def mul (d e : Data stride w) : Data stride w :=
  ⟨d.cols + e.cols - 1, d.rows + e.rows - 1, d.budget * e.budget, d.word * e.word⟩

instance : Add (Data stride w) := ⟨add⟩
instance : Neg (Data stride w) := ⟨neg⟩
instance : Sub (Data stride w) := ⟨sub⟩
instance : Mul (Data stride w) := ⟨mul⟩

def shift (d : Data stride w) (i j : ℕ) : Data stride w :=
  ⟨d.cols+i, d.rows+j, d.budget, d.word <<< ((w+1)*(i+stride*j))⟩

def scale (d : Data stride w) (a : ℤ) : Data stride w :=
  ⟨d.cols, d.rows, a.natAbs*d.budget, a*d.word⟩

/-- Choose the per-lane cap so that even its sum over the padded plane
fits modulo `radix w - 1`. If compression is unavailable, the structural
mass estimate is still a valid charge. -/
def charge (d : Data stride w) : ℕ :=
  let n := d.rows * stride
  let t := min d.budget ((radix w - 2) / n)
  if d.cols ≤ stride ∧ t + d.budget < 2^w then
    let e := envelope w n d.word
    if check w n t d.word e then e % (radix w - 1) else d.budget
  else d.budget

end Data

namespace Models
variable {d e : Data stride w} {p q : Plane}

private lemma cols_pos (hp : Models d p) : 0 < d.cols :=
  Nat.zero_lt_of_lt (hp.box.hx 0 (Nat.zero_lt_of_lt hp.box.hy))

private lemma degree (hp : Models d p) (j : ℕ) : (p.coeff j).natDegree < d.cols := by
  by_cases hj : j < d.rows
  · exact hp.box.hx j hj
  rw [coeff_eq_zero_of_natDegree_lt (hp.box.hy.trans_le (le_of_not_gt hj)), natDegree_zero]
  exact hp.cols_pos

lemma add (hp : Models d p) (hq : Models e q) : Models (d+e) (p+q) := by
  refine ⟨⟨?_,fun j _ => ?_⟩,?_,?_⟩
  · exact (natDegree_add_le p q).trans_lt (max_lt_max hp.box.hy hq.box.hy)
  · rw [coeff_add]
    exact (natDegree_add_le _ _).trans_lt (max_lt_max (hp.degree j) (hq.degree j))
  · change _ ≤ ((d.budget + e.budget : ℕ) : ℤ)
    rw [Nat.cast_add]
    exact (Plane.mass_add _ _).trans (add_le_add hp.mass hq.mass)
  · rw [map_add, ← hp.word, ← hq.word]; rfl

lemma neg (hp : Models d p) : Models (-d) (-p) := by
  have hb : Plane.Box (-p) d.cols d.rows := by
    refine ⟨by rw [natDegree_neg]; exact hp.box.hy, fun j hj => ?_⟩
    rw [coeff_neg, natDegree_neg]
    exact hp.box.hx j hj
  refine ⟨hb,?_,?_⟩
  · have h : Plane.mass (-p) = Plane.mass p := by
      rw [Plane.mass_eq_sum hb, Plane.mass_eq_sum hp.box]
      simp only [Plane.lane,coeff_neg,abs_neg]
    rw [h]; exact hp.mass
  · rw [map_neg, ← hp.word]; rfl

lemma sub (hp : Models d p) (hq : Models e q) : Models (d-e) (p-q) := by
  rw [sub_eq_add_neg]
  have hd : d-e = d + -e := by
    change Data.sub d e = Data.add d (Data.neg e)
    simp only [Data.sub,Data.add,Data.neg,sub_eq_add_neg]
  rw [hd]
  exact hp.add hq.neg

lemma mul (hp : Models d p) (hq : Models e q) : Models (d*e) (p*q) := by
  refine ⟨⟨?_,fun j _ => ?_⟩,?_,?_⟩
  · change _ < d.rows + e.rows - 1
    have := hp.box.hy
    have := hq.box.hy
    exact natDegree_mul_le.trans_lt (by omega)
  · change _ < d.cols + e.cols - 1
    have := hp.cols_pos
    have := hq.cols_pos
    rw [Nat.lt_iff_le_pred (by omega : 0 < d.cols + e.cols - 1),
      natDegree_le_iff_coeff_eq_zero,coeff_mul]
    intro i hi
    rw [finsetSum_coeff]
    refine sum_eq_zero fun k _ => coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := hp.degree k.1
    have := hq.degree k.2
    omega
  · change _ ≤ ((d.budget * e.budget : ℕ) : ℤ)
    rw [Nat.cast_mul]
    exact (Plane.mass_mul _ _).trans
      (mul_le_mul hp.mass hq.mass (Plane.mass_nonneg _) (Int.natCast_nonneg _))
  · rw [map_mul, ← hp.word, ← hq.word]; rfl

lemma monomial (i j : ℕ) (a : ℤ) : Models (Data.monomial i j a : Data stride w)
    ((a : Plane) * C X ^ i * X ^ j) := by
  have h : (a : Plane) * C X ^ i * X ^ j = Polynomial.monomial j (Polynomial.monomial i a) := by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      ← C_eq_intCast (R := Polynomial ℤ) a, ← C_eq_intCast (R := ℤ) a, Int.cast_id]
  refine ⟨?_,?_,?_⟩
  · rw [h]
    refine ⟨Nat.lt_succ_of_le (natDegree_monomial_le _),fun k _ => ?_⟩
    rw [coeff_monomial,Finsupp.single_apply]
    split
    · exact Nat.lt_succ_of_le (natDegree_monomial_le _)
    · exact Nat.lt_succ_of_le (by rw [natDegree_zero]; exact Nat.zero_le _)
  · rw [h,Plane.mass,sum_monomial_index _ _ (sum_zero_index _),sum_monomial_index _ _ abs_zero]
    exact (Int.natCast_natAbs a).symm.le
  · have hx : Plane.encode w stride (C X) = (radix w : ℤ) := by
      change eval (radix w : ℤ) (eval (C (radix w : ℤ)^stride) (C X)) = _
      rw [eval_C,eval_X]
    have hy : Plane.encode w stride X = (radix w : ℤ)^stride := by
      change eval (radix w : ℤ) (eval (C (radix w : ℤ)^stride) X) = _
      rw [eval_X,eval_pow,eval_C]
    change a <<< ((w+1)*(i+stride*j)) = _
    rw [Int.shiftLeft_eq,map_mul,map_mul,map_intCast,map_pow,map_pow,hx,hy,
      Int.cast_id,pow_mul,pow_add,pow_mul,← mul_assoc,radix,Nat.cast_pow,Nat.cast_ofNat]

lemma zero : Models (0 : Data stride w) 0 := by
  simpa using! (monomial (stride := stride) (w := w) 0 0 0)

lemma one : Models (1 : Data stride w) 1 := by
  simpa using! (monomial (stride := stride) (w := w) 0 0 1)

lemma xPow (i : ℕ) : Models (Data.xPow i : Data stride w) (C X ^ i) := by
  simpa using! (monomial (stride := stride) (w := w) i 0 1)

lemma yPow (j : ℕ) : Models (Data.yPow j : Data stride w) (X ^ j) := by
  simpa using! (monomial (stride := stride) (w := w) 0 j 1)

lemma shift (hp : Models d p) (i j : ℕ) : Models (d.shift i j) (p * C X ^ i * X ^ j) := by
  have hd : d.shift i j = d * Data.monomial i j 1 := by
    change d.shift i j = Data.mul d (Data.monomial i j 1)
    simp [Data.shift,Data.mul,Data.monomial,Int.shiftLeft_eq,← Nat.add_assoc]
  rw [hd]
  simpa only [Int.cast_one,one_mul,mul_assoc] using hp.mul (monomial i j 1)

lemma scale (hp : Models d p) (a : ℤ) : Models (d.scale a) ((a : Plane) * p) := by
  have hd : d.scale a = Data.monomial 0 0 a * d := by
    change d.scale a = Data.mul (Data.monomial 0 0 a) d
    simp [Data.scale,Data.mul,Data.monomial,Int.shiftLeft_eq,Nat.add_comm 1]
  rw [hd]
  simpa only [pow_zero,mul_one] using (monomial 0 0 a).mul hp

theorem bound (hp : Models d p) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖Plane.atXY x y p‖ ≤ (d.charge : ℝ) := by
  have hb : ‖Plane.atXY x y p‖ ≤ (d.budget : ℝ) := by
    apply (Plane.norm_le_mass p hx hy).trans
    exact_mod_cast hp.mass
  unfold Data.charge
  dsimp only
  split
  · rename_i hc
    split
    · rename_i h
      rw [hp.word] at h ⊢
      refine Plane.bound ⟨hp.box.hy,fun j _ => (hp.degree j).trans_le hc.1⟩ ?_ h hx hy
      intro j _ i _
      apply lt_of_le_of_lt (add_le_add le_rfl ((Plane.coeff_le_mass p j i).trans hp.mass))
      exact_mod_cast hc.2
    · exact hb
  · exact hb

end Models
end SphericalCovering.AngularLoss.Exterior.C16.Ops
