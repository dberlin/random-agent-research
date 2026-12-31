module

public import DenseHCProgress

@[expose] public section

namespace DenseHC.Factor.Approx
open Finset
open scoped Classical

variable {m : ℕ} {n θ : ℝ}

noncomputable def edge (m : ℕ) (n : ℝ) (i : ℕ) := (i : ℝ) * (n / m)

def InBin (m : ℕ) (n x : ℝ) (i : Fin (m + 1)) :=
  edge m n i.val ≤ x ∧ x < edge m n (i.val + 1)

theorem edge_succ (m : ℕ) (n : ℝ) (i : ℕ) :
    edge m n (i + 1) = edge m n i + n / m := by unfold edge; push_cast; ring

theorem bin_exists (hm : 0 < m) (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (bound : x ≤ n) :
    ∃ i, InBin m n x i := by
  have width : 0 < n / m := by positivity
  let i := ⌊x / (n / m)⌋₊
  have lo := (le_div_iff₀ width).mp (Nat.floor_le (div_nonneg hx width.le))
  have hi := (div_lt_iff₀ width).mp (Nat.lt_floor_add_one (x / (n / m)))
  have cap : (i : ℝ) ≤ m := by
    apply le_of_mul_le_mul_right _ width
    rw [mul_comm (m : ℝ),div_mul_cancel₀ _ (show (m : ℝ) ≠ 0 by positivity)]
    exact lo.trans bound
  refine ⟨⟨i,Nat.lt_succ_of_le (Nat.cast_le.mp cap)⟩,lo,?_⟩
  change x < ((i + 1 : ℕ) : ℝ) * (n / m)
  rw [Nat.cast_add,Nat.cast_one]; exact hi

variable {V : Type} [Fintype V]

noncomputable def rounded (m : ℕ) (θ : ℝ) (d : ℕ) (G A : DGraph V) : DGraph V :=
  fun i j => G i j ∧ ∃ a b : Fin (m + 1), InBin m (Nat.card V) (size (A i)) a ∧
    InBin m (Nat.card V) (size (fun x => A x j)) b ∧
    7 * θ * Nat.card V / 16 ≤ -(sign (A i j)) *
      (edge m (Nat.card V) a.val + edge m (Nat.card V) b.val - 2 * d)

theorem rounded_gain {x y : ℝ} {a b : Fin (m + 1)} (ha : InBin m n x a)
    (hb : InBin m n y b) (unit : 32 * (n / m) ≤ θ * n) (P : Prop) (d : ℕ) :
    let g := -(sign P) * ((x - d) + (y - d))
    let l := -(sign P) * (edge m n a.val + edge m n b.val - 2 * d)
    (θ * n / 2 ≤ g → 7 * θ * n / 16 ≤ l) ∧ (7 * θ * n / 16 ≤ l → 3 * θ * n / 8 ≤ g) := by
  have xa := ha.2
  have yb := hb.2
  rw [edge_succ] at xa yb
  have x0 := ha.1
  have y0 := hb.1
  dsimp only [sign]
  by_cases h : P <;> simp only [h,ite_true,ite_false] <;> constructor <;> intro <;> linarith

theorem rounded_eligible (hm : 0 < m) (hn : 0 < Nat.card V) (width : 32 ≤ θ * m)
    (d : ℕ) (G A : DGraph V) : Eligible G A (rounded m θ d G A) d θ := by
  have np : (0 : ℝ) < Nat.card V := by positivity
  have unit : 32 * ((Nat.card V : ℝ) / m) ≤ θ * Nat.card V := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0 : ℝ) < m)]
    linarith only [mul_le_mul_of_nonneg_right width np.le]
  refine ⟨fun _ _ e => e.1,?_,?_⟩
  · intro i j actual big
    obtain ⟨a,ha⟩ := bin_exists hm np (size_nonneg (A i)) (size_le _)
    obtain ⟨b,hb⟩ := bin_exists hm np (size_nonneg (fun x => A x j)) (size_le _)
    exact ⟨actual,a,b,ha,hb,(rounded_gain ha hb unit (A i j) d).1 big⟩
  · rintro i j ⟨_,a,b,ha,hb,test⟩
    exact (rounded_gain ha hb unit (A i j) d).2 test

end DenseHC.Factor.Approx
