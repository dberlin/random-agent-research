module

public import AngularFamily
public import AngularMiddleProof.Family46

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.Diagonal IntegerMatrix Set
open Finset (range sum_congr sum_mul sum_range_one)
open Expansion (speed)

/-- Rows are in ascending powers of V, columns in ascending powers of
z = 2K−13. The scalar uses just row zero. -/
def decode (p : List (List ℤ)) (K : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range 23, coeff₂ den p i j * (2*K-13)^j

def family : Family := ⟨30, fun K => decode [price] K 0, decode h, decode c, decode b⟩

variable {K T : ℝ}

lemma covers (hk : K ∈ Icc (6:ℝ) 7) : Band.initial.Covers (↑(46:ℕ)) K :=
  ⟨by norm_num [Band.row],by norm_num [Band.row],hk⟩

lemma parameter (hk : K ∈ Icc (6:ℝ) 7) : 2*K-13 ∈ Icc (-1:ℝ) 1 := by
  constructor <;> linarith only [hk.1,hk.2]

lemma value_decode (p : List (List ℤ)) (K V : ℝ) :
    value 30 (decode p K) V = Transform.eval 30 22 (coeff₂ den p) V (2*K-13) := by
  unfold value decode Transform.eval
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => mul_right_comm _ _ _

/-- The exact data in S evaluated directly on the integer lattices, without
rounding any transformed coefficient or selecting a nearby K node. -/
theorem values (hk : K ∈ Icc (6:ℝ) 7) (S : ℝ) :
    let p := family.data 46 K
    let V := speed 46 K * S
    value p.degree p.H S = speed 46 K * Transform.eval 30 22 (coeff₂ den h) V (2*K-13) ∧
    Real.sqrt K * value p.degree p.C S = Transform.eval 30 22 (coeff₂ den c) V (2*K-13) ∧
    value p.degree p.B S = Transform.eval 30 22 (coeff₂ den b) V (2*K-13) := by
  simpa only [family,value_decode] using family.values (covers hk) S

/-- The signed moment sums used by the family checker. The factor x
multiplying the moment is outside the moment recurrence. -/
theorem decomposition (hk : K ∈ Icc (6:ℝ) 7) (T x : ℝ) :
    let p := family.data 46 K
    let r := axis 46 K T
    (p.U 46 K T x = family.L K * angularG₀ 46 x - angularM 46 x +
      ∑ k ∈ range 31, ∑ j ∈ range (k+1),
        let u := Family.w 46 K k j * decode h K k
        let v := Family.w 46 K k j * decode c K k
        let m := moment 46 x (k+1) j
        r^(k-j+1)*((v-u)*m) + r^(k-j)*(u*(K-1)*moment 46 x (k+1) (j+1)-v*(x*m))) ∧
    p.V 46 K T x = ∑ k ∈ range 31, ∑ j ∈ range (k+1),
        let v := Family.w 46 K k j * decode c K k
        let m := moment 46 x (k+1) j
        r^(k-j+1)*(-v*theta*m) + r^(k-j)*(v*moment 46 x (k+1) (j+1) -
          Family.w 46 K k j * decode b K k * moment 46 x k j + v*theta*(x*m)) :=
  ⟨(family.U_eq_raw (covers hk) T x).trans (family.rawU_eq_sum ..),
   (family.V_eq_raw (covers hk) T x).trans (family.rawV_eq_sum ..)⟩

theorem diagonal (hk : K ∈ Icc (6:ℝ) 7) (ht : T ∈ Icc (0:ℝ) 1) :
    let p := family.data 46 K
    let r := axis 46 K T
    r ∈ Icc (0:ℝ) 2.33 ∧ p.u 46 K T = family.rawU 46 K r r ∧
    p.ux 46 K T = deriv (family.rawU 46 K r) r ∧ p.v 46 K T = family.rawV 46 K r r :=
  ⟨Family.axis_initial (covers hk) ht, family.diagonal (covers hk) ht⟩

private def radial := Basis.matrix 0 0 1 1
private def column := Basis.matrix 22 (-1) 1 1

/-- The complete degree-22 Bernstein polygon, including both endpoints. -/
private theorem polygon :
    (apply₁ radial column price).all (fun y =>
      let d := IntegerMatrix.scale radial column den
      decide (3281375*d < 100000000*y ∧ 100000000*y < 6087847*d)) = true := by
  decide +kernel

private theorem control_bounds (i : Fin 1 × Fin 23) :
    Transform.controls 0 22 1 (-1) 1 (coeff₁ den price) i ∈ Ioo (0.03281375:ℝ) 0.06087847 := by
  have hr : radial.Valid 0 0 1 := by
    simpa [radial] using Basis.matrix_valid 0 0 1 (by decide : 0 < 1)
  have hc : column.Valid 22 (-1) 1 := by
    simpa [column] using Basis.matrix_valid 22 (-1) 1 (by decide : 0 < 1)
  have hp : 0 < (IntegerMatrix.scale radial column den:ℝ) := by
    exact_mod_cast scale_pos hr hc (by decide +kernel : 0 < den)
  let ys := apply₁ radial column price
  have hi : i.2.val < ys.length := by
    unfold ys
    rw [length_apply₁,hc.length]
    exact i.2.isLt
  have h := List.all_eq_true.mp polygon _ (List.getElem_mem hi)
  have h' := of_decide_eq_true h
  have lo : 3281375 * (IntegerMatrix.scale radial column den:ℝ) < 100000000 * (ys[i.2.val]:ℝ) := by
    exact_mod_cast h'.1
  have hi' : 100000000 * (ys[i.2.val]:ℝ) < 6087847 * (IntegerMatrix.scale radial column den:ℝ) := by
    exact_mod_cast h'.2
  rw [← apply₁_eq hr hc den price i,List.getElem?_eq_getElem hi,Option.getD_some]
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith only [lo]),
    (div_lt_iff₀ hp).mpr (by linarith only [hi'])⟩

/-- A strict bound for every K in the closed interval, not just the nodes. -/
theorem L_bounds (hk : K ∈ Icc (6:ℝ) 7) : family.L K ∈ Ioo (0.03281375:ℝ) 0.06087847 := by
  have hz := parameter hk
  have ht : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hl : (-1:ℝ) < 1 := by norm_num
  let w := Transform.weights 0 22 zero_lt_one hl ht hz
  have he : w.mean (Transform.controls 0 22 1 (-1) 1 (coeff₁ den price)) = family.L K := by
    unfold w
    rw [Transform.on_box]
    simp only [Transform.eval,Nat.reduceAdd,sum_range_one,pow_zero,mul_one,coeff₁,family,decode]
  rw [← he]
  exact ⟨(w.mean_const _).symm.trans_lt (w.mean_lt fun i => (control_bounds i).1),
    (w.mean_lt fun i => (control_bounds i).2).trans_eq (w.mean_const _)⟩

theorem L_pos (hk : K ∈ Icc (6:ℝ) 7) : 0 < family.L K :=
  lt_trans (by norm_num) (L_bounds hk).1

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
