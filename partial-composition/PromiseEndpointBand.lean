module

public import PromiseEndpointTrig

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint
open Finset Spectral Real
open scoped Classical
variable {I Ω : Type} [Fintype Ω] {B : Bits I Ω} {g : Promise Ω} {r i j d : ℕ}
    {α β : V Ω} (T : Transport B α β r) (p q : V Ω)

def leftLeg (t : ℝ) (i : ℕ) (x : Ω) :=
  cos (((r-i:ℕ):ℝ)*t) * piece B α r i p x +
  sin (((r-i:ℕ):ℝ)*t) * piece B α r i (T.backward q) x

def rightLeg (t : ℝ) (i : ℕ) (x : Ω) :=
  -(cos (((r-i:ℕ):ℝ)*t) * piece B β r i q x) +
  sin (((r-i:ℕ):ℝ)*t) * piece B β r i (T.forward p) x

def link (f u v : V Ω) := ∑ x, u x * v x * f x

def testPair (f : V Ω) (i j : ℕ) (t : ℝ) :=
  ∑ x, (leftLeg T p q t i x * leftLeg T p q t j x + rightLeg T p q t i x * rightLeg T p q t j x) * f x

/-- At physical degree d, a sum-frequency larger than d forces either
a forbidden jump between degree layers or exact matching through 2r.
This avoids an induction on products of conjugated matrices. -/
theorem pair_band (law : Oriented B g r α β) {f : V Ω} (deg : Deg B.coord d f)
    (hi : i ≤ r+1) (hj : j ≤ r+1) : Trig d (testPair T p q f i j) := by
  let A := fun n => piece B α r n p
  let C := fun n => piece B α r n (T.backward q)
  let D := fun n => piece B β r n q
  let E := fun n => piece B β r n (T.forward p)
  let M := link f (A i) (A j) + link f (D i) (D j)
  let N := link f (A i) (C j) - link f (D i) (E j)
  let P := link f (C i) (A j) - link f (E i) (D j)
  let Q := link f (C i) (C j) + link f (E i) (E j)
  have far (e : i+d < j ∨ j+d < i) : M = 0 ∧ N = 0 ∧ P = 0 ∧ Q = 0 := by
    have vanish (μ x y : V Ω) : link f (piece B μ r i x) (piece B μ r j y) = 0 :=
      band B.coord (amp μ) (r+1) hi hj deg e x y
    simp only [M,N,P,Q,A,C,D,E,vanish,add_zero,sub_zero,and_self]
  have matched (high : d < r-i + (r-j)) : M = Q ∧ P = -N := by
    by_cases apart : i+d < j ∨ j+d < i
    · obtain ⟨m,n,a,b⟩ := far apart
      rw [m,n,a,b,neg_zero]; exact ⟨rfl,rfl⟩
    have ir : i ≤ r := by omega
    have jr : j ≤ r := by omega
    have fit : i+j+d ≤ 2*r := by omega
    have a : link f (A i) (A j) = link f (E i) (E j) :=
      cross_link law (forward_piece law T p ir) (forward_piece law T p jr) deg fit
    have b : link f (C i) (C j) = link f (D i) (D j) :=
      cross_link law (backward_piece law T q ir) (backward_piece law T q jr) deg fit
    have c : link f (A i) (C j) = link f (E i) (D j) :=
      cross_link law (forward_piece law T p ir) (backward_piece law T q jr) deg fit
    have e : link f (C i) (A j) = link f (D i) (E j) :=
      cross_link law (backward_piece law T q ir) (forward_piece law T p jr) deg fit
    unfold M N P Q
    rw [a,b,c,e,neg_sub,add_comm]
    exact ⟨rfl,rfl⟩
  convert Trig.block (r-i) (r-j) d M N P Q (fun bad => far (by omega)) matched using 1
  funext t
  simp only [testPair,leftLeg,rightLeg,M,N,P,Q,A,C,D,E,link,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

def upper (t : ℝ) (x : Ω) := ∑ i ∈ range (r+2), leftLeg T p q t i x
def lower (t : ℝ) (x : Ω) := ∑ i ∈ range (r+2), rightLeg T p q t i x
def path (t : ℝ) (x : Ω) := upper T p q t x ^ 2 + lower T p q t x ^ 2

lemma expand_path (f : V Ω) (t : ℝ) : mean (path T p q t) f =
    ∑ i ∈ range (r+2), ∑ j ∈ range (r+2), testPair T p q f i j t := by
  simp only [mean,path,upper,lower,sq,testPair,add_mul,sum_add_distrib]
  congr 1 <;> simp only [sum_mul,mul_sum] <;>
    rw [sum_comm (s:=univ) (t:=range (r+2))] <;>
    apply sum_congr rfl <;> intro i _
  all_goals
    rw [sum_comm (s:=univ) (t:=range (r+2))]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro x _
    ring

theorem path_band (law : Oriented B g r α β) {f : V Ω} (deg : Deg B.coord d f) :
    Trig d (fun t => mean (path T p q t) f) := by
  simp only [expand_path]
  apply Trig.sum
  intro i hi
  apply Trig.sum
  intro j hj
  exact pair_band T p q law deg (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))

end PartialComposition.Endpoint
