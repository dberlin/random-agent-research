module

public import PromiseEndpointReflection

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r : ℕ}
    {α β : V Ω} {t : ℝ} (T : Transport B α β r)

lemma piece_off {μ : V Ω} (p : V Ω) (x : Ω) (zero : μ x = 0) {i : ℕ} (le : i ≤ r) :
    piece B μ r i p x = 0 := by
  obtain ⟨s,_,e⟩ := (mem_low (B:=B) (α:=μ) le).mp (layer_mem B.coord (amp μ) (r+1) i p)
  rw [← show encode μ s = piece B μ r i p from e]
  simp [encode,amp,zero]

lemma path_off (law : Oriented B g r α β) (p q : V Ω) (x : Ω) (missing : g x = none) (u : ℝ) :
    path T p q u x = path T p q 0 x := by
  obtain ⟨a,b⟩ := law.off x missing
  have left : upper T p q u x = upper T p q 0 x := by
    apply sum_congr rfl
    intro i _
    by_cases le : i ≤ r
    · simp [leftLeg,piece_off _ x a le]
    simp [leftLeg,Nat.sub_eq_zero_of_le (not_le.mp le).le]
  have right : lower T p q u x = lower T p q 0 x := by
    apply sum_congr rfl
    intro i _
    by_cases le : i ≤ r
    · simp [rightLeg,piece_off _ x b le]
    simp [rightLeg,Nat.sub_eq_zero_of_le (not_le.mp le).le]
  rw [path,path,left,right]

lemma path_nonneg (p q : V Ω) (u : ℝ) (x : Ω) : 0 ≤ path T p q u x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma constant_mass (law : Oriented B g r α β) (p q : V Ω) (u : ℝ) :
    (∑ x, path T p q u x) = ∑ x, path T p q 0 x := by
  simpa only [mean,mul_one] using (path_band T p q law (Deg.const 1)).zero_order rfl u

/-- Both endpoint identities for the very same pair of amplitudes. -/
lemma path_ends (law : Oriented B g r α β) (hr : 0 < r) (ht : t ∈ Set.Icc 0 (stop r))
    (z y : V Ω) (ey : y = graphMap T (slope r t) z)
    (h : ∀ w, dot (product (sign g) z) w + dot (product (sign g) y) (graphMap T (slope r t) w) = 0) :
    let p := z - product (sign g) z
    let q := y - product (sign g) y
    (∀ x, path T p q 0 x = ((1-sign g x)*z x)^2 + ((1-sign g x)*y x)^2) ∧
      ∀ x, path T p q (2*t) x = ((1+sign g x)*z x)^2 + ((1+sign g x)*y x)^2 := by
  intro p q
  have normal := reverse_radical law T (slope r t) h
  have reflect := reflection T law hr ht z (product (sign g) y)
  dsimp only at reflect
  rw [← ey,← neg_eq_iff_eq_neg.mpr normal,sub_neg_eq_add,← sub_eq_add_neg] at reflect
  constructor
  · intro x
    rw [path,(initial T p q).1,(initial T p q).2]
    change (z x - sign g x*z x)^2 + (-(y x - sign g x*y x))^2 = _
    ring
  intro x
  unfold p q
  rw [path,reflect.1,reflect.2]
  change (z x + sign g x*z x)^2 + (y x + sign g x*y x)^2 = _
  ring

lemma mass_pos (law : Oriented B g r α β) {p q z y : V Ω} {u : ℝ} (nz : z ≠ 0)
    (start : ∀ x, path T p q 0 x = ((1-sign g x)*z x)^2 + ((1-sign g x)*y x)^2)
    (finish : ∀ x, path T p q u x = ((1+sign g x)*z x)^2 + ((1+sign g x)*y x)^2) :
    0 < ∑ x, path T p q 0 x := by
  by_contra! low
  have van (v : ℝ) (x : Ω) : path T p q v x = 0 := by
    have h := (constant_mass T law p q v).le.trans low
    have nn := fun x (_ : x ∈ @univ Ω _) => path_nonneg T p q v x
    exact (sum_eq_zero_iff_of_nonneg nn).mp (le_antisymm h (sum_nonneg nn)) _ (mem_univ x)
  apply nz
  funext x
  have a := start x
  have b := finish x
  rw [van] at a b
  change z x = 0
  apply sq_eq_zero_iff.mp
  rcases sign_cases g x with e|e
  · rw [e] at a; nlinarith only [a,sq_nonneg (y x),sq_nonneg (z x)]
  rw [e] at b; nlinarith only [b,sq_nonneg (y x),sq_nonneg (z x)]

end PartialComposition.Endpoint
