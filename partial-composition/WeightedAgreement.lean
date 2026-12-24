module
public import LowerComposition
@[expose] public section
namespace PartialComposition.Weighted
open scoped Classical
noncomputable section
variable {ι : Type} {J : ι → Type}

/-- View the disjoint blocks as a single cube, without changing any coordinate. -/
def flatten (f : Promise (Blocks J)) : Promise (Cube (Sigma J)) :=
  fun x => f (fun i j => x ⟨i,j⟩)

@[simp] theorem flatten_value (f : Promise (Blocks J)) (x : Blocks J) :
    flatten f ((blocks J).encode x) = f x := rfl

theorem flatten_degree [Fintype ι] [∀ i, Fintype (J i)] (f : Promise (Blocks J)) :
    bdeg (flatten f) = degree (blocks J) f := by
  apply le_antisymm
  · obtain ⟨p,d,u,v⟩ := optimal (blocks J) f
    let curry := fun (x : Cube (Sigma J)) i j => x ⟨i,j⟩
    have e := d.subst (y := (ordinary (Sigma J)).coord) (a := 1) curry (fun i => Deg.var i)
    rw [mul_one] at e
    exact minimum (p := fun x => p (curry x)) ⟨e,fun x => u _,fun x => v _⟩
  · obtain ⟨p,d,u,v⟩ := optimal (ordinary (Sigma J)) (flatten f)
    have e := d.subst (y := (blocks J).coord) (a := 1) (blocks J).encode (fun i => Deg.var i)
    rw [mul_one] at e
    exact minimum (p := fun x => p ((blocks J).encode x))
      ⟨e,fun x => u _,fun x => v ((blocks J).encode x)⟩

/-- The outer promise consists exactly of the two constant strings. -/
def unanimity (ι : Type) [Nonempty ι] : Promise (Cube ι) := fun z =>
  let b := z (Classical.arbitrary ι)
  if ∀ i, z i = b then some b else none

variable [Nonempty ι]

@[simp] theorem unanimity_eq_some_iff {z : Cube ι} {b : Bool} :
    unanimity ι z = some b ↔ ∀ i, z i = b := by
  unfold unanimity
  dsimp only
  split
  · rename_i e
    exact ⟨fun h i => (e i).trans (Option.some.inj h),fun h => congrArg some (h _)⟩
  · rename_i e
    exact ⟨fun h => by contradiction,fun h => (e fun i => (h i).trans (h _).symm).elim⟩

@[simp] theorem unanimity_const (b : Bool) : unanimity ι (fun _ => b) = some b :=
  unanimity_eq_some_iff.mpr fun _ => rfl

variable [Fintype ι]

theorem unanimity_cost (ι : Type) [Fintype ι] [Nonempty ι] : 1 ≤ bdeg (unanimity ι) := by
  by_contra! h
  obtain ⟨p,d,_,v⟩ := optimal (ordinary ι) (unanimity ι)
  have e := d.by_var (fun k q => k < 1 → q (fun _ => false) = q (fun _ => true))
    (fun _ _ => rfl) (fun a b l => congrArg₂ (· + ·) (a l) (b l))
    (fun _ _ l => by omega) (fun a t l => a (t.trans_lt l)) h
  have a := v _ false (unanimity_const false)
  have b := v _ true (unanimity_const true)
  simp only [sgn, Bool.false_eq_true, ite_true, ite_false, e] at a b
  linarith

/-- The group is legal precisely when every block supplies the same label. -/
def agreement (g : ∀ i, Promise (Cube (J i))) : Promise (Cube (Sigma J)) :=
  flatten (composition (unanimity ι) g)

variable {g : ∀ i, Promise (Cube (J i))} {x : Cube (Sigma J)} {b : Bool}

@[simp] theorem agreement_eq_some_iff :
    agreement g x = some b ↔ ∀ i, g i (fun j => x ⟨i,j⟩) = some b := by
  change composition (unanimity ι) g (fun i j => x ⟨i,j⟩) = some b ↔ _
  constructor
  · unfold composition
    split
    · rename_i h
      intro e i
      exact (h.choose_spec i).trans (congrArg some (unanimity_eq_some_iff.mp e i))
    · intro e; contradiction
  · intro h
    exact (Spectral.complete_value (unanimity ι) (g := g) (x := fun i j => x ⟨i,j⟩)
      (z := fun _ => b) h).trans (unanimity_const b)

theorem agreement_value (h : ∀ i, g i (fun j => x ⟨i,j⟩) = some b) :
    agreement g x = some b := agreement_eq_some_iff.mpr h

theorem agreement_eq_none_iff :
    agreement g x = none ↔ ¬ ∃ b, ∀ i, g i (fun j => x ⟨i,j⟩) = some b := by
  simp only [← agreement_eq_some_iff]
  cases agreement g x <;> simp

variable [∀ i, Fintype (J i)]

/-- Grouping a nonempty family costs at least its common lower bound up to
exactly the constant from the ordinary composition lower bound. -/
theorem agreement_cost (g : ∀ i, Promise (Cube (J i))) {m : ℕ} (h : ∀ i, m ≤ bdeg (g i)) :
    m ≤ (3*32768*3^12) * bdeg (agreement g) := by
  rw [agreement, flatten_degree]
  exact (Nat.le_mul_of_pos_left m (unanimity_cost ι)).trans (deg_lower (unanimity ι) g h)

theorem agreement_cost_div (g : ∀ i, Promise (Cube (J i))) {m : ℕ} (h : ∀ i, m ≤ bdeg (g i)) :
    m / (3*32768*3^12) ≤ bdeg (agreement g) :=
  Nat.div_le_of_le_mul (agreement_cost g h)

#check flatten_degree
#print axioms flatten_degree
#check unanimity_cost
#print axioms unanimity_cost
#check agreement_value
#print axioms agreement_value
#check agreement_eq_none_iff
#print axioms agreement_eq_none_iff
#check agreement_cost
#print axioms agreement_cost
#check agreement_cost_div
#print axioms agreement_cost_div
end
end PartialComposition.Weighted
