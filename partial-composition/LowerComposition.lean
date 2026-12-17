module
public import Recovery
@[expose] public section
namespace PartialComposition
open Spectral Finset Round
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i,Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {f : Promise (Cube ι)} {r D n m : ℕ}
  {p : Blocks J → ℝ}

theorem restriction (P : System g r) (h : Approx (blocks J) (composition f g) D p (1/3)) : bdeg f≤D := by
  have e (i : ι) (s : Bool) : ∃ y,g i y=some s := by
    by_contra! a
    have b := (P i).selected_total s
    rw [sum_eq_zero (fun y _ => (P i).selected_support s _ (a y))] at b; exact zero_ne_one b
  choose u t using e
  let v := fun (z : Cube ι) i => u i (z i)
  have k : ∀ i,Deg (ordinary ι).coord 1 (fun z => (blocks J).coord i (v z)) := by
    intro i
    let y := fun s => bit i.2 (u i.1 s)
    convert (Deg.constant (d:=1) ((y true+y false)/2)).add
      ((Deg.var (x:=(ordinary ι).coord) i.1).smul ((y true-y false)/2)) using 1
    funext z; change y (z i.1) = _+_*sgn (z i.1)
    cases z i.1 <;> simp [sgn] <;> ring
  have d := h.1.subst v k; rw [mul_one] at d
  apply minimum; refine ⟨d,fun z => h.2.1 _,fun z w l => h.2.2 _ _ ?_⟩
  exact (complete_value f (x:=v z) (z:=z) (fun i => t i _)).trans l

theorem extracted_bound (P : System g r) (h : Approx (blocks J) (composition f g) D p (1/3))
    (l : 0<n) (e : 16384*n≤r) : bdeg f≤3*(D/n) := by
  obtain ⟨Q,d,v⟩ := Spectral.extract P p h.1 h.2.1 l e
  obtain ⟨b,k⟩ := averaged P p h
  let y := fun z => Q z/(33/32)
  have a (z) : |y z|≤1 := by
    have w := abs_le.mp (v z); have t := abs_le.mp (b z)
    unfold y; rw [abs_le]; constructor <;> linarith
  apply minimum (p:=fun z => cubic (y z))
  refine ⟨(iter_deg (d.div (33/32)) 1).mono (by rw [pow_one]),fun z => preserves (a z) 1,?_⟩
  intro z w t; have s := k z w t; have u := abs_le.mp (v z); have c := abs_le.mp (a z)
  cases w <;> simp only [sgn,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul] at s ⊢
  · rw [← show cubic (-y z) = -cubic (y z) from odd 1 _]; apply amplify_quarter _ (by linarith); unfold y; linarith
  · apply amplify_quarter _ c.2; unfold y; linarith

theorem bound_at_scale (P : System g r) (h : Approx (blocks J) (composition f g) D p (1/3)) :
    bdeg f*r≤(3*32768)*D := by
  by_cases l : 16384≤r
  · let n := r/16384
    have a : 0<n := by unfold n; omega
    have v : 16384*n≤r := by unfold n; omega
    have d := extracted_bound P h a v
    calc
      _ ≤ 3*(D/n)*(32768*n) := Nat.mul_le_mul d (by unfold n; omega)
      _ = (3*32768)*(D/n*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self D n)
  · rw [Nat.mul_comm _ D]; exact Nat.mul_le_mul (restriction P h) (by omega)

theorem deg_lower (f : Promise (Cube ι)) (g : (i : ι) → Promise (Cube (J i)))
    (h : ∀ i,m≤bdeg (g i)) : bdeg f*m≤(3*32768*3^12)*degree (blocks J) (composition f g) := by
  by_cases z : m=0
  · simp [z]
  let r := (m-1)/3^12+1
  have t : 0<r := by unfold r; omega
  have b : 3^12*(r-1)<m := by unfold r; norm_num; omega
  have a : m≤r*3^12 := by unfold r; norm_num; omega
  let P : System g r := fun i => Classical.choice (Spectral.pair (ordinary _) (g i) t (b.trans_le (h i)))
  obtain ⟨p,u⟩ := optimal (blocks J) (composition f g)
  calc
    _ ≤ bdeg f*(r*3^12) := Nat.mul_le_mul_left _ a
    _ = bdeg f*r*3^12 := by ring
    _ ≤ _ := by rw [Nat.mul_right_comm (3*32768) (3^12)]; exact Nat.mul_le_mul_right _ (bound_at_scale P u)

theorem lower : ∃ C : ℕ,0<C ∧ ∀ (I : Type) [Fintype I] [Nonempty I] (J : I → Type) [∀ i,Fintype (J i)]
    (f : Promise (Cube I)) (g : ∀ i,Promise (Cube (J i))),
    bdeg f*(univ.inf' univ_nonempty fun i => bdeg (g i)) ≤ C*degree (blocks J) (composition f g) ∧
    bdeg f*(univ.inf' univ_nonempty fun i => bdeg (g i)) ≤ C*degree (blocks J) (wildcard f g) := by
  refine ⟨3*32768*3^12,by positivity,fun I _ _ J _ f g => ?_⟩
  have h := deg_lower (m:=univ.inf' univ_nonempty fun i => bdeg (g i)) f g
    (fun i => inf'_le (fun j => bdeg (g j)) (mem_univ i))
  exact ⟨h,h.trans (Nat.mul_le_mul_left _ (degree_mono _ (composition_le_wildcard f g)))⟩

#print axioms lower
#print axioms deg_lower
#print axioms upper
end
end PartialComposition
