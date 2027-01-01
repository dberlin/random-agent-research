module

public import PromiseEndpointBand

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral Real
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r i : ℕ}
    {α β : V Ω} {t : ℝ} (T : Transport B α β r)

lemma half_angle {u : ℝ} (h : cos u ≠ 0) :
    cos (2*u) + sin (2*u)*tan u = 1 ∧ cos (2*u)*tan u - sin (2*u) = -tan u := by
  rw [cos_two_mul,sin_two_mul]
  have eq := tan_mul_cos h
  constructor
  · linarith only [sin_sq_add_cos_sq u,congrArg (fun z => sin u*z) eq]
  linarith only [congrArg (fun z => cos u*z) eq]

lemma reflect_scalar {u : ℝ} (h : cos u ≠ 0) (p q : ℝ) :
    cos (2*u)*(p+tan u*q) + sin (2*u)*(tan u*p-q) = p-tan u*q ∧
    -(cos (2*u)*(tan u*p-q)) + sin (2*u)*(p+tan u*q) = tan u*p+q := by
  obtain ⟨a,b⟩ := half_angle h
  constructor
  · linarith only [congrArg (fun z => z*p) a,congrArg (fun z => z*q) b]
  linarith only [congrArg (fun z => z*q) a,congrArg (fun z => z*p) b]

/-- A graph point (z,Rz) and a normal (-R* v,v) are sent to themselves
and their negatives respectively, including on the fixed complement. -/
lemma reflect_layer (law : Oriented B g r α β) (hr : 0 < r) (ht : t ∈ Set.Icc 0 (stop r))
    (z v : V Ω) (hi : i ≤ r+1) (x : Ω) :
    let a := slope r t
    let y := graphMap T a z
    let w := taper B α r a (T.backward v)
    leftLeg T (z+w) (y-v) (2*t) i x = piece B α r i (z-w) x ∧
    rightLeg T (z+w) (y-v) (2*t) i x = piece B β r i (y+v) x := by
  intro a y w
  by_cases ir : i ≤ r
  · have left : T.backward y = taper B α r a z := backward_forward law T (taper_range ..)
    have right : piece B β r i (T.forward w) = a i • piece B β r i v := by
      have e := graph_piece law T (T.backward v) ir a
      have h := T.right v
      have idn := (on_match law T h).1
      rw [idn,piece_cut _ _ _ ir] at e
      exact e
    have eh : piece B β r i y = a i • piece B β r i (T.forward z) := graph_piece law T z ir a
    have ew : piece B α r i w = a i • piece B α r i (T.backward v) :=
      piece_taper B α (T.backward v) ir a
    have angle : ((r-i:ℕ):ℝ)*(2*t) = 2*(((r-i:ℕ):ℝ)*t) := by ring
    have pos := (cos_pos_of_mem_Ioo (angle_mem hr ht i)).ne'
    simp only [leftLeg,rightLeg,map_add,map_sub,left,right,eh,ew,piece_taper _ _ _ ir,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,angle]
    exact ⟨(reflect_scalar pos _ _).1,(reflect_scalar pos _ _).2⟩
  have last : i = r+1 := by omega
  subst i
  have zeroW : piece B α r (r+1) w = 0 := layer_kill _ _ _ _ (taper_range ..)
  have zeroY : piece B β r (r+1) y = 0 := layer_kill _ _ _ _ ((graph_pair T z a).low le_rfl).2
  simp [leftLeg,rightLeg,zeroW,zeroY,map_add,map_sub]

lemma reflection (law : Oriented B g r α β) (hr : 0 < r) (ht : t ∈ Set.Icc 0 (stop r))
    (z v : V Ω) :
    let a := slope r t
    let y := graphMap T a z
    let w := taper B α r a (T.backward v)
    upper T (z+w) (y-v) (2*t) = z-w ∧ lower T (z+w) (y-v) (2*t) = y+v := by
  intro a y w
  constructor
  · funext x
    exact (sum_congr rfl fun i hi => (reflect_layer T law hr ht z v (i:=i)
      (Nat.le_of_lt_succ (mem_range.mp hi)) x).1).trans (resolve B.coord (amp α) (r+1) (z-w) x)
  funext x
  exact (sum_congr rfl fun i hi => (reflect_layer T law hr ht z v (i:=i)
    (Nat.le_of_lt_succ (mem_range.mp hi)) x).2).trans (resolve B.coord (amp β) (r+1) (y+v) x)

lemma initial (p q : V Ω) : upper T p q 0 = p ∧ lower T p q 0 = -q := by
  constructor
  · funext x
    simpa only [upper,leftLeg,mul_zero,cos_zero,sin_zero,zero_mul,one_mul,add_zero,piece] using
      resolve B.coord (amp α) (r+1) p x
  funext x
  simp only [lower,rightLeg,mul_zero,cos_zero,sin_zero,zero_mul,one_mul,add_zero,sum_neg_distrib,
    piece,resolve,Pi.neg_apply]

end PartialComposition.Endpoint
