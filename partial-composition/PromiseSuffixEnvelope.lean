module

public import PromiseSuffixPull

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical

/-- `L` contains only the positive thresholds of a single residue class,
in strictly decreasing price order. -/
inductive Ladder : ℝ → List ℝ → Prop where
  | endAt (U : ℝ) : Ladder U []
  | step {u U : ℝ} {L : List ℝ} (positive : 0 < u) (small : u ≤ U)
      (rest : Ladder (u/8) L) : Ladder U (u::L)

def stack (v δ : ℝ) : List ℝ → ℂ → ℂ
  | [],_ => 1
  | u::L,z => gain u δ (u ≤ v) z * stack v δ L (shoot u z)

def seed (δ : ℝ) (L : List ℝ) := if L = [] then 1 else δ

def bill (δ : ℝ) : List ℝ → ℝ
  | [] => 0
  | _::L => (1+δ)*seed δ L + (1+4*δ)*bill δ L

structure Envelope {ι : Type} (v : ι → ℝ) (δ U : ℝ) (L : List ℝ) where
  index : Type
  [fin : Fintype index]
  point : index → ℝ
  weight : index → ℝ
  residue : ι → index → ℝ
  nz : ∀ j, point j ≠ 0
  cap : ∀ j, |point j| ≤ 2*U
  nn : ∀ j, 0 ≤ weight j
  budget : ∑ j, weight j = bill δ L
  control : ∀ i j, |residue i j| ≤ 2*v i*weight j ∧ |residue i j| ≤ weight j*|point j|
  center : ∀ i, U ≤ v i → |1 - ∑ j, residue i j / point j| ≤ seed δ L
  repr : ∀ i z, 0 < z.im → series point (residue i) z = stack (v i) δ L z

attribute [instance] Envelope.fin

variable {ι : Type} {v : ι → ℝ} {δ U u : ℝ} {L : List ℝ}

lemma seed_nn (dp : 0 ≤ δ) (L : List ℝ) : 0 ≤ seed δ L := by unfold seed; split <;> positivity

lemma root_price (dp : 0 ≤ δ) (up : 0 < u) {c v : ℝ} (vp : 0 < v) (b : Bool)
    (cost : u ≤ v → |c| ≤ seed δ L) :
    let W := (1+δ)*seed δ L/2
    let A := rootA u δ c (u ≤ v) b
    |A| ≤ 2*v*W ∧ |A| ≤ W*|root u b| := by
  intro W A
  have sn := seed_nn dp L
  have wn : 0 ≤ W := by unfold W; positivity
  by_cases yes : u ≤ v
  · have hit : |A| ≤ W*|root u b| := by
      unfold A rootA W
      rw [abs_mul,abs_div,abs_mul,coeff,ite_eq_left yes,abs_of_nonneg (by linarith : 0 ≤ 1+δ),
        abs_of_pos (by norm_num : (0:ℝ)<2),mul_comm (|root u b|)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cost yes) (by positivity)) (by norm_num)) (abs_nonneg _)
    have le : |root u b| ≤ 2*v := by
      cases b <;> simp only [root,Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_of_pos up] <;> linarith
    exact ⟨hit.trans (by rw [mul_comm (2*v)]; exact mul_le_mul_of_nonneg_left le wn),hit⟩
  have az : A = 0 := by simp [A,rootA,coeff,yes]
  rw [az,abs_zero]
  constructor <;> positivity

/-- Exact rational partial fractions without a separate partial-fraction
theorem. Indices may be shared by all the transformed coordinates. -/
theorem envelope (ladder : Ladder U L) (dp : 0 ≤ δ) (vp : ∀ i, 0 < v i) :
    Nonempty (Envelope v δ U L) := by
  induction ladder with
  | endAt U =>
    exact ⟨{
      index := Empty
      point := Empty.elim
      weight := Empty.elim
      residue := fun _ => Empty.elim
      nz := fun j => nomatch j
      cap := fun j => nomatch j
      nn := fun j => nomatch j
      budget := by simp [bill]
      control := fun _ j => nomatch j
      center := by simp [seed]
      repr := by simp [series,stack] }⟩
  | @step u U L up le rest ih =>
    obtain ⟨E⟩ := ih
    have small (j) : |E.point j| ≤ u/2 := (E.cap j).trans (by linarith)
    choose x roots using fun j => split_real up (small j)
    let W : Option E.index × Bool → ℝ
      | (none,_) => (1+δ)*seed δ L / 2
      | (some j,b) => (1+4*δ)*E.weight j*weight (x j) b
    let A := fun i => pullA u δ E.point (E.residue i) x (u ≤ v i)
    refine ⟨{
      index := Option E.index × Bool
      point := children u x
      weight := W
      residue := A
      nz := ?_
      cap := ?_
      nn := ?_
      budget := ?_
      control := ?_
      center := ?_
      repr := ?_ }⟩
    · rintro ⟨(_|j),b⟩
      · cases b <;> simp [children,root,up.ne']
      exact (roots j).nonzero b
    · rintro ⟨(_|j),b⟩
      · cases b <;> simp only [children,root,ite_true,Bool.false_eq_true,ite_false,abs_neg,
          abs_of_pos up] <;> linarith
      exact ((roots j).band b).2.trans (by linarith)
    · rintro ⟨(_|j),b⟩
      · have := seed_nn dp L; simp only [W]; positivity
      exact mul_nonneg (mul_nonneg (by positivity) (E.nn j)) ((roots j).positive b)
    · have sum (j) : (∑ b, W (some j,b)) = (1+4*δ)*E.weight j := by
        simp only [W,← mul_sum,(roots j).conserve,mul_one]
      rw [Fintype.sum_prod_type,Fintype.sum_option]
      simp only [sum,← mul_sum,E.budget,bill]
      rw [Fintype.sum_bool]; simp only [W]; ring
    · rintro i ⟨(_|j),b⟩
      · exact root_price (L:=L) dp up (vp i) b (fun yes => E.center i (by linarith))
      have price := (roots j).price b dp (small j) (E.nz j) (vp i) (E.nn j)
        (E.control i j).1 (E.control i j).2
      simpa only [A,pullA,children,inherited,W,mul_assoc] using price
    · intro i hi
      unfold A
      rw [pull_center up _ _ _ roots,ite_eq_left (le.trans hi),abs_neg,abs_of_nonneg dp]
      simp [seed]
    · intro i z hz
      rw [stack,← E.repr i _ ((shoots_up u (shoot_ne hz)).mpr hz)]
      exact pull_formula _ _ _ E.nz roots hz

end PartialComposition.Suffix
