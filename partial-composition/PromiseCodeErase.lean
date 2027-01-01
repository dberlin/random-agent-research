module

public import PromiseCodeLoss

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Majority
open scoped Classical
namespace Inner

variable {m k H N D : ℕ} {η : ℝ}

variable {d : ℕ}

def face (z : Cube (Fin m)) (b : Bool) (s : Finset (Fin m)) : Cube (Fin m) :=
  fun i => if i ∈ s then z i else !b

lemma face_degree (z : Cube (Fin m)) (b : Bool) (i : Fin m) :
    Deg GapFace.coord 1 (fun s => bit i (face z b s)) := by
  by_cases h : z i = b
  · have e : (fun s => bit i (face z b s)) = fun s => sgn b * GapFace.coord i s := by
      funext s
      by_cases a : i ∈ s <;> cases b <;> norm_num [face,bit,sgn,a,h,GapFace.coord]
    rw [e]
    exact (Deg.var _).smul _
  have a : z i = !b := by cases b <;> cases e : z i <;> simp_all
  simp only [face,bit,a,ite_self]
  exact Deg.constant _

lemma opposite (z : Cube (Fin m)) (b : Bool) {s : Finset (Fin m)} (small : 2*s.card+2 ≤ m) :
    1 ≤ sgn (!b) * weight (face z b s) := by
  have cmp (i : Fin m) : 1 - 2 * (if i ∈ s then (1:ℝ) else 0) ≤ sgn (!b)*bit i (face z b s) := by
    by_cases a : i ∈ s <;> cases b <;> cases e : z i <;> norm_num [face,bit,sgn,e,a]
  have c := sum_le_sum (s:=univ) (fun i _ => cmp i)
  have ind : ∑ i, (if i ∈ s then (1:ℝ) else 0) = s.card := by simp
  rw [sum_sub_distrib,← mul_sum,ind,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,← mul_sum] at c
  have h : 2*(s.card:ℝ)+2 ≤ m := by exact_mod_cast small
  unfold weight
  linarith only [c,h]

lemma loss_bound (P : Conditioned m H N D d η) (b : Bool) (z : Cube (Fin m))
    (small : 2*d+2 ≤ m) (hp : 0 < H) (np : 0 < N) (room : (D:ℝ) ≤ η*H) :
    |loss P b z z blank| ≤ 3^m * (3^H * (4*(D:ℝ)^2)) := by
  have e (v : Bank m H N) : Deg GapFace.coord d (fun s => P.eval (face z b s) v) := by
    simpa only [Nat.mul_one] using (P.low v).subst (a:=1) (face z b) (face_degree z b)
  have low : Deg GapFace.coord d (fun s => loss P b z (face z b s) blank) :=
    Deg.sum univ (fun j s => P.eval (face z b s) (slotPair b (mark z j ∅) blank)-
      P.eval (face z b s) (slotPair b blank blank)) (fun _ _ => (e _).sub (e _))
  have t := GapFace.extrapolate univ low (ε:=3^H * (4*(D:ℝ)^2))
    (fun s _ hs => loss_opposite P b z _ (opposite z b (by omega)) (by omega) hp np room)
  have all : face z b univ = z := by funext i; simp [face]
  simpa only [card_univ,Fintype.card_fin,all] using t

/-- Both blank banks form one and the same slice for the two output signs.
Increasing N after H drives the resulting signed bias below one sixth. -/
lemma blank_fit (P : Conditioned m H N D d η) (small : 2*d+2 ≤ m)
    (hp : 0 < H) (np : 0 < N) (room : (D:ℝ) ≤ η*H)
    (paid : 3^m * (3^H * (4*(D:ℝ)^2)) ≤ (N:ℝ)/6) (z : Cube (Fin m))
    (b : Bool) (hz : 1 ≤ sgn b * weight z) :
    |P.eval z (fun _ => blank) - sgn b| ≤ 1/2 := by
  let w := P.eval z (fun _ => blank)
  let v := fun j : Fin N => P.eval z (slotPair b (mark z j ∅) blank)
  have ok (j : Fin N) : |v j - sgn b| ≤ 1/3 := by
    apply P.approx
    refine ⟨hz,?_⟩
    simp only [slotPair,ite_true]
    exact calibrated z j ∅ (by omega) hp (by simp) room
  have hit : |∑ j, (v j-sgn b)| ≤ N*(1/3:ℝ) := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa using sum_le_sum (s:=univ) (fun j _ => ok j)
  have err := (loss_bound P b z small hp np room).trans paid
  have same : slotPair b (blank : Strip m H N) blank = fun _ => blank := by
    funext a
    simp [slotPair]
  have e : (N:ℝ)*(w-sgn b) = (∑ j, (v j-sgn b))-loss P b z z blank := by
    unfold loss
    rw [same,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,nsmul_eq_mul]
    unfold w v
    ring
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < N)).mp
  change (N:ℝ)*|w-sgn b| ≤ _
  have eabs := congrArg abs e
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at eabs
  rw [eabs]
  apply (abs_sub ..).trans
  exact (add_le_add hit err).trans_eq (by ring)

end Inner

end PartialComposition.Unbounded.PromiseCode
