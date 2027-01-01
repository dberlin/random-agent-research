module

public import WeightedLower
public import ExactComposition

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open Spectral

/-- The one-bit block used only to test the unweighted sensitivity form. -/
def copy : Promise (Cube Unit) := fun x => some (x ())

def delta (b : Bool) : V (Cube Unit) := fun x => if x () = b then 1 else 0

lemma sum_one (p : Cube Unit → ℝ) : ∑ x, p x = p (fun _ => true) + p (fun _ => false) := by
  let e : Bool ≃ Cube Unit :=
    ⟨fun b _ => b,fun x => x (),fun _ => rfl,fun x => by funext i; cases i; rfl⟩
  rw [← Equiv.sum_comp e p,Fintype.sum_bool]
  rfl

lemma delta_unit (b : Bool) : dot (delta b) (delta b) = 1 := by
  unfold dot
  rw [sum_one]
  cases b <;> norm_num [delta]

lemma delta_image (b : Bool) (y : Cube Unit) :
    A (ordinary Unit).coord (fun _ => 1) 1 (delta b) y = 1/2 := by
  let x := (ordinary Unit).coord
  let v : V (Cube Unit) := fun _ => 1
  have mem : A x v 1 (delta b) ∈ filtration x v 1 (0+1) := by
    simpa [A,sum_range_succ] using layer_mem x v 1 0 (delta b)
  obtain ⟨f,d,e⟩ := (level x v 1 0 (by decide) _).mp mem
  obtain ⟨c,h⟩ := d.zero_const
  have eq (z) : A x v 1 (delta b) z = c := by rw [← e,h]; exact one_mul _
  have u : dot (A x v 1 (delta b)) v = (1:ℕ)*dot v (delta b) :=
    (symmetric x v 1 _ _).trans (Spectral.top x v 1 (by decide) _)
  unfold dot at u
  rw [sum_one,sum_one,eq,eq] at u
  change A x v 1 (delta b) y = 1/2
  rw [eq]
  cases b <;> norm_num [v,delta] at u <;> linarith

def identityWave : Pair (ordinary Unit).coord copy 1 where
  v := fun _ => 1
  plus := delta true
  minus := delta false
  rate := 1/2
  bound := by norm_num
  left := fun z h => ite_eq_right (fun e => h (congrArg some e))
  right := fun z h => ite_eq_right (fun e => h (congrArg some e))
  unitL := delta_unit _
  unitR := delta_unit _
  eigenL := by intro i; rw [delta_image]; cases e : i () <;> norm_num [delta,e]
  eigenR := by intro i; rw [delta_image]; cases e : i () <;> norm_num [delta,e]

lemma copy_degree {I : Type} [Fintype I] (f : Promise (Cube I)) :
    degree (blocks fun _ : I => Unit) (composition f (fun _ => copy)) ≤ bdeg f := by
  obtain ⟨p,d,u,l⟩ := optimal (ordinary _) f
  let project (x : I → Cube Unit) (i : I) := x i ()
  have h := d.subst project (y:=(blocks fun _ : I => Unit).coord) (a:=1)
    (fun i => Deg.var (x:=(blocks fun _ : I => Unit).coord) ⟨i,()⟩)
  rw [mul_one] at h
  refine minimum (p:=fun x => p (project x)) ⟨h,fun _ => u _,?_⟩
  intro x b e
  have complete : PartialComposition.complete (fun _ => copy) x (project x) := fun _ => rfl
  exact l _ b ((complete_value f complete).symm.trans e)

end PartialComposition.MajoritySeed
