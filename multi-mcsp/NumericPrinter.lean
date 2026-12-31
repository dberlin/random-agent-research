module

public import NumericPolynomial

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Multi.TM Multi.Hard.LogRows

/-- On input of length n use the largest dyadic graph fitting n vertices,
    clamped at the fixed cutoff even on the empty string. -/
def index (J n : ℕ) := if Nat.log 2 n < J+3 then J else Nat.log 2 n - 3

lemma index_ge (J n : ℕ) : J ≤ index J n := by unfold index; split <;> omega

lemma index_exact {J j : ℕ} (hj : J ≤ j) : index J (dyadic j).n = j := by
  rw [index,dyadic_size,Nat.log_pow (by decide),ite_eq_right (by omega)]
  omega

lemma index_bound (J n : ℕ) : (dyadic (index J n)).n ≤ 2^(J+3)+n := by
  rw [dyadic_size,index]
  split
  · exact Nat.le_add_right _ _
  · rename_i h
    have pos : n ≠ 0 := by intro e; simp [e] at h
    rw [Nat.sub_add_cancel (by omega : 3 ≤ Nat.log 2 n)]
    exact (Nat.pow_log_le_self 2 pos).trans (Nat.le_add_left _ _)

lemma index_word (J : ℕ) : U List.length (fun x : List Bool => [x]) (fun x => index J x.length) := by
  let Γ := fun x : List Bool => [x]
  have input : C List.length Γ id := C.pick 0 (fun _ => rfl) (Bound.input _)
  have exponent : U List.length Γ (fun x => Nat.log 2 x.length) := (U.const 2).op input.length .log
  refine ((Path.Bit.lt exponent (U.const (J+3))).number (U.const J) (exponent.op (U.const 3) .sub)).congr ?_
  intro x
  simp [index,Exec.Op.apply]

def selectedTable (g f : List Bool → List Bool) (K J : ℕ) (x : List Bool) :=
  let j := index J x.length
  f (adjacency j (chooseOdd g K j))

/-- A single one-tape transducer on size words, polynomial in the *input
    length*, with no precomputed exponent, vertex count or seed list. The
    content of the size word is immaterial. -/
theorem table_printer {g f : List Bool → List Bool} {K J : ℕ} (hg : Prints g) (hf : Prints f)
    (enough : ∀ j ≥ J, Short g K j) : Prints (selectedTable g f K J) := by
  have size : Bound List.length (fun x : List Bool => (dyadic (index J x.length)).n) :=
    ((Bound.const (2^(J+3))).add (Bound.input List.length)).mono fun x => index_bound J x.length
  exact Multi.TM.prints (polynomial_table (index_word J) size hg hf (fun _ => enough _ (index_ge ..)))

lemma table_exact {g f : List Bool → List Bool} {K J j : ℕ} (hj : J ≤ j) (x : List Bool)
    (len : x.length = (dyadic j).n) :
    selectedTable g f K J x = f (adjacency j (chooseOdd g K j)) := by
  exact congrArg (fun i => f (adjacency i (chooseOdd g K i)))
    ((congrArg (index J) len).trans (index_exact hj))

end Multi.Hard.Numeric
