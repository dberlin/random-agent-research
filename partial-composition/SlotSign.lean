module
public import SlotGrowth
public import SlotDrop
public import SlotSensitivity
public import SlotUpper

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {S G A I : Type} [Fintype S] [Fintype G] [Fintype A] [Fintype I]

/-- Strict sign degree has a minimizing polynomial even for an empty promise. -/
theorem sign_spec (f : Promise (Cube I)) :
    ∃ p, Deg (ordinary I).coord (sdeg (ordinary I) f) p ∧
      ∀ x b, f x = some b → 0 < sgn b * p x := by
  refine Nat.sInf_mem (s := {d | ∃ p, Deg (ordinary I).coord d p ∧
    ∀ x b, f x = some b → 0 < sgn b * p x}) ⟨_,label f,exactDegree _ _,?_⟩
  intro x b h; rw [(label_ne h).1,← sq,sgn_sq]; norm_num

/-- With sufficiently many independent slots the whole group count is
    necessary, even for strict signs with no off-promise bound. -/
theorem sign_gate [Nonempty G] [Nonempty A] {a r : ℝ} (ha : 0 < a) (hm : a ≤ 1/2)
    (room : 2 ≤ (Fintype.card A:ℝ)*a) (hr : 1 < r)
    (reach : 2*a ≤ (1-a)*((r-1)^2/(2*r)))
    (many : 1024*(Fintype.card G:ℝ)^2 * r^Fintype.card G < Fintype.card S) :
    Fintype.card G ≤ sdeg (ordinary _) (gate S G A) := by
  have rp : 0 < r := by linarith
  have ns : 0 < (Fintype.card S:ℝ) := lt_of_le_of_lt (by positivity) many
  let _ : Nonempty S := Fintype.card_pos_iff.mp (by exact_mod_cast ns)
  by_contra! low
  obtain ⟨p,d,s⟩ := sign_spec (gate S G A)
  obtain ⟨q,dq,u,t,h⟩ := all_drops (growth ha hm room hr reach) (by positivity)
    (d.mono (Nat.le_sub_one_of_lt low)) s
  have b := sensitivity Fintype.card_pos dq u t (by positivity) h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at b
  exact many.not_ge b

/-- The sign lower bound and exact interpolant squeeze every error below one. -/
theorem exact_multiplier {ε : ℝ} (lo : 0 ≤ ε) (hi : ε < 1)
    (price : Fintype.card G ≤ sdeg (ordinary _) (gate S G A)) :
    sdeg (ordinary _) (gate S G A) = Fintype.card G ∧
      udeg (ordinary _) (gate S G A) ε = Fintype.card G := by
  obtain ⟨p,d,h⟩ := exact_gate (S:=S) (G:=G) (A:=A)
  have up : udeg (ordinary _) (gate S G A) ε ≤ Fintype.card G :=
    udeg_le ⟨d,fun x b hx => by rw [h x b hx,sub_self,abs_zero]; exact lo⟩
  obtain ⟨q,dq,e⟩ := udeg_spec (ordinary _) (gate S G A) lo
  have mid : sdeg (ordinary _) (gate S G A) ≤ udeg (ordinary _) (gate S G A) ε := by
    apply sdeg_le dq
    intro x b hb
    have u := abs_le.mp (e x b hb)
    cases b <;> norm_num [sgn] at u ⊢ <;> linarith
  exact ⟨le_antisymm (mid.trans up) price,le_antisymm up (price.trans mid)⟩

/-- Every outer promise inherits the full multiplier without a loss of accuracy. -/
theorem multiply {ε : ℝ} (lo : 0 ≤ ε) (f : Promise (Cube I))
    (price : Fintype.card G ≤ sdeg (ordinary _) (gate S G A)) :
    udeg (ordinary _) f ε * Fintype.card G ≤ udeg (ordinary _)
      (fun x : Cube (I × S × G × A) =>
        composition f (fun _ : I => gate S G A) (fun i j => x (i,j))) ε := by
  apply (Nat.mul_le_mul_left _ price).trans
  apply (sign_lower f (gate S G A) lo).trans
  obtain ⟨p,d,h⟩ := udeg_spec (ordinary (I × S × G × A))
    (fun x => composition f (fun _ : I => gate S G A) (fun i j => x (i,j))) lo
  let J := fun _ : I => S × G × A
  have deg := d.subst (y:=(blocks J).coord) (a:=1) (fun x ij => x ij.1 ij.2)
    (fun ij => Deg.var (x:=(blocks J).coord) ⟨ij.1,ij.2⟩)
  rw [mul_one] at deg
  exact udeg_le ⟨deg,fun x b hx => h _ b hx⟩

#check sign_gate
#print axioms sign_gate
#check exact_multiplier
#print axioms exact_multiplier
#check multiply
#print axioms multiply
end
end PartialComposition.Secret.Linear.Slot
