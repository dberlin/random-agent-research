module

public import SharpAtom

@[expose] public section
namespace GeodesicConsensus.Split
open Finset Real
open scoped Real Nat Classical
noncomputable section

private lemma choose_ratio {i a c : ℕ} (hi : i = a+c) :
    (i.choose a : ℝ) = (i ! : ℝ) / ((a ! : ℝ) * c !) := by
  rw [eq_div_iff (by positivity), ← mul_assoc]
  have e := Nat.choose_mul_factorial_mul_factorial (show a ≤ i by omega)
  rw [show i-a = c by omega] at e
  exact_mod_cast e

/-- The smaller diagonal product costs at most the Gaussian main term.
If either diagonal cell is empty the left hand side is already zero. -/
private lemma diagonal {a b c d i j k l q : ℕ} (hi : i = a+c) (hj : j = b+d)
    (hk : k = a+b) (hl : l = c+d) (hq : q = i+j) (qp : 0 < q) (le : a*d ≤ b*c) :
    (a:ℝ)*d * ((i.choose a : ℝ) * j.choose b / q.choose k) ≤
      √((i:ℝ)*j*k*l / (2*π*q)) := by
  by_cases z : a*d = 0
  · rw [← Nat.cast_mul,z,Nat.cast_zero,zero_mul]; positivity
  have bc := lt_of_lt_of_le (Nat.pos_of_ne_zero z) le
  have atom := factorial_atom (Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero z))
    (Nat.pos_of_mul_pos_right bc) (Nat.pos_of_mul_pos_left bc)
    (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero z)) hi hj hk hl hq
  rw [choose_ratio hi,choose_ratio hj,choose_ratio (show q = k+l by omega)]
  let p := ((i ! : ℝ) * j ! * k ! * l !) / ((a ! : ℝ) * b ! * c ! * d ! * q !)
  have prob : (i ! : ℝ) / (a ! * (c ! : ℝ)) * (j ! / (b ! * (d ! : ℝ))) /
      (q ! / (k ! * (l ! : ℝ))) = p := by unfold p; field_simp
  rw [prob]
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity),le_div_iff₀ (by positivity)]
  have cmp : (a:ℝ)*d ≤ (b:ℝ)*c := by exact_mod_cast le
  calc
    _ = (a:ℝ)*d * (p^2*(2*π*q*a*d)) := by ring
    _ ≤ (b:ℝ)*c * (p^2*(2*π*q*a*d)) := by gcongr
    _ = p^2 * (2*π*q*a*b*c*d) := by ring
    _ ≤ _ := atom

private lemma floor_cells {i j k l q a : ℕ} (hq : q = i+j) (hkl : q = k+l)
    (qp : 0 < q) (ha : a = k*i/q) :
    a ≤ i ∧ a ≤ k ∧ k-a ≤ j ∧ a*(j-(k-a)) ≤ (k-a)*(i-a) ∧
      (k-a)*(i-a) < a*(j-(k-a))+q := by
  have lo : a*q ≤ k*i := (Nat.le_div_iff_mul_le qp).mp ha.le
  have up : k*i < (a+1)*q := (Nat.div_lt_iff_lt_mul qp).mp (by omega)
  have ai : a ≤ i := Nat.le_of_mul_le_mul_right (lo.trans (by
    rw [mul_comm i q]; exact Nat.mul_le_mul_right i (by omega))) qp
  have ak := Nat.le_of_mul_le_mul_right (lo.trans (Nat.mul_le_mul_left k (show i ≤ q by omega))) qp
  have bj : k-a ≤ j := by
    have e : (k-j)*q ≤ k*i := by
      rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
      calc
        k*q = k*i + k*j := by rw [hq,mul_add]
        _ ≤ k*i + j*q := by rw [mul_comm j]; gcongr; omega
    have : k-j ≤ a := (Nat.le_div_iff_mul_le qp).mpr e |>.trans ha.ge
    omega
  refine ⟨ai,ak,bj,?_⟩
  have det : (k-a)*(i-a) + a*q = a*(j-(k-a)) + k*i := by
    have e : (k-a)*(i-a) + (k-a)*a = (k-a)*i := by rw [← mul_add,Nat.sub_add_cancel ai]
    have f : a*(j-(k-a)) + a*(k-a) = a*j := by rw [← mul_add,Nat.sub_add_cancel bj]
    have g : (k-a)*i + a*i = k*i := by rw [← add_mul,Nat.sub_add_cancel ak]
    rw [mul_comm (k-a) a] at e
    rw [hq,mul_add a i j]
    omega
  rw [add_mul,one_mul] at up
  omega

/-- Uniform in the number of red sites, including monochromatic populations.
The additive cost is at most twice the sum of the two reciprocal side sizes. -/
theorem sharp_mean {I : Type} [Fintype I] [DecidableEq I] (R : Finset I) (k : ℕ)
    (left : 0 < k) (right : k < Fintype.card I) :
    let q := Fintype.card I
    layerMean k (variation R k) ≤
      2 * √((R.card:ℝ)*(q-R.card:ℕ)*k*(q-k:ℕ) / (2*π*q)) / ((k:ℝ)*(q-k:ℕ)) +
      2 * (1/(k:ℝ) + 1/((q-k:ℕ):ℝ)) := by
  intro q
  let i := R.card
  let j := q-i
  let l := q-k
  let a := k*i/q
  let b := k-a
  let c := i-a
  let d := j-b
  have qp : 0 < q := left.trans right
  have hq : q = i+j := (Nat.add_sub_of_le (card_le_univ R)).symm
  have kl : q = k+l := (Nat.add_sub_of_le right.le).symm
  obtain ⟨ai,ak,bj,low,high⟩ := floor_cells hq kl qp (rfl : a = k*i/q)
  have hi : i = a+c := (Nat.add_sub_of_le ai).symm
  have hk : k = a+b := (Nat.add_sub_of_le ak).symm
  have hj : j = b+d := (Nat.add_sub_of_le bj).symm
  have hl : l = c+d := by omega
  let p := (i.choose a : ℝ) * j.choose b / q.choose k
  have one : p ≤ 1 := by
    have h := card_filter_le (layer I k) (fun x => red R x = a)
    rw [atom_count R ak,layer_count] at h
    unfold p
    rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos right.le : 0 < (q.choose k:ℝ)),one_mul]
    exact_mod_cast h
  have rem : (b:ℝ)*c ≤ (a:ℝ)*d + q := by exact_mod_cast high.le
  have bound := diagonal hi hj hk hl hq qp low
  have paid : (b:ℝ)*c*p ≤ √((i:ℝ)*j*k*l / (2*π*q)) + q := by
    calc
      _ ≤ ((a:ℝ)*d + q)*p := mul_le_mul_of_nonneg_right rem (by unfold p; positivity)
      _ ≤ _ := by rw [add_mul]; exact add_le_add bound (mul_le_of_le_one_right (by positivity) one)
  have lp : 0 < l := Nat.sub_pos_of_lt right
  have qr : (q:ℝ) = k + (l:ℝ) := by exact_mod_cast kl
  rw [mean_variation R k qp]
  change 2*((i:ℝ)-a)*((k:ℝ)-a)*((i.choose a:ℝ)*j.choose b) / ((k:ℝ)*(q-k:ℝ)) / q.choose k ≤ _
  rw [← Nat.cast_sub ai,← Nat.cast_sub ak,← Nat.cast_sub right.le]
  calc
    _ = 2*((b:ℝ)*c*p) / ((k:ℝ)*l) := by unfold p b c l; ring
    _ ≤ 2*(√((i:ℝ)*j*k*l / (2*π*q)) + q) / ((k:ℝ)*l) := by gcongr
    _ = _ := by
      rw [mul_add,add_div]; congr 1
      change 2*(q:ℝ) / ((k:ℝ)*l) = 2*(1/(k:ℝ)+1/(l:ℝ))
      rw [qr]; field_simp; exact add_comm _ _

end
end GeodesicConsensus.Split
