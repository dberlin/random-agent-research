module

public import ExteriorConeSeedModes
public import ExteriorConeChebDerivative

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Laurent Laurent.Z Finset

abbrev Rows := List (List ℤ)
variable {s w : ℕ} {u : ℂ} {τ : ℝ}

noncomputable def value (r : Rows) (τ : ℝ) :=
  f (r.length-1) (fun j => coeff τ (r[j]?.getD []))

def positive (c : ℕ → Laurent s w) : ℕ → Laurent s w
  | 0 => 0
  | n+1 => positive c n + c (n+1) * zMode (n+1)

def assemble (n : ℕ) (c : ℕ → Laurent s w) := c 0 + rat 2 1 * positive c n

def packedRow (r : Rows) (j : ℕ) : Laurent s w := packedCoeff (r[j]?.getD [])

def series (r : Rows) : Laurent s w := assemble (r.length-1) (packedRow r)

/-- Skip every other index. Adjacent modes of the same parity reuse a suffix. -/
def suffix (r : Rows) (k : ℕ) : ℕ → Laurent s w
  | 0 => 0
  | 1 => rat k 1 * packedRow r k
  | n+2 => rat k 1 * packedRow r k + suffix r (k+2) n

def derivative (r : Rows) : Laurent s w :=
  rat 8 11 * assemble (r.length-1) (fun j => suffix r (j+1) (r.length-1-j))

private lemma scalarAssemble (hu : ‖u‖ = 1) {n : ℕ} {c : ℕ → Laurent s w} {v : ℕ → ℝ}
    (h : ∀ j ≤ n, Scalar u (c j) (fun _ => v j)) :
    Scalar u (assemble n c) (f n v) := by
  have hp : Scalar u (positive c n)
      (fun z => ∑ i ∈ range n, v (i+1) * Hermite.mode (i+1) z) := by
    induction n with
    | zero => simpa [positive] using Scalar.zero (s := s) (w := w) u
    | succ n ih =>
      simp only [positive, sum_range_succ]
      exact (ih (fun j hj => h j (by omega))).add
        ((h _ le_rfl).mul (scalarMode u hu _)) hu
  unfold f
  simpa [assemble] using (h 0 (Nat.zero_le n)).add
    ((Scalar.rat u 2 (d := 1) (by decide)).mul hp) hu

lemma scalarSeries (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ)) (r : Rows) :
    Scalar u (series r : Laurent s w) (value r τ) :=
  scalarAssemble hu fun j _ => scalarCoeff hu he (r[j]?.getD [])

private lemma scalarSuffix (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ))
    (r : Rows) (k n : ℕ) :
    Scalar u (suffix r k n : Laurent s w) (fun _ => ∑ i ∈ range n,
      if i%2 = 0 then ((k+i:ℕ):ℝ) * coeff τ (r[k+i]?.getD []) else 0) := by
  have term (j : ℕ) : Scalar u (rat j 1 * packedRow r j : Laurent s w)
      (fun _ => (j:ℝ) * coeff τ (r[j]?.getD [])) := by
    simpa [packedRow] using (Scalar.rat (s := s) (w := w) u j (d := 1) (by decide)).mul
      (scalarCoeff hu he (r[j]?.getD []))
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simpa [suffix] using Scalar.zero (s := s) (w := w) u
  | one => simpa [suffix] using term k
  | more n ih _ =>
    rw [suffix]
    convert (term k).add (ih (k+2)) hu using 1
    funext z
    rw [sum_range_succ', sum_range_succ']
    simp only [Nat.zero_mod, ite_true, show 1%2 ≠ 0 by decide, ite_false, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show i+1+1 = i+2 by omega, Nat.add_mod_right, show k+(i+2) = k+2+i by omega]

lemma scalarDerivative (hu : ‖u‖ = 1) (he : u + u⁻¹ = 2 * ((82*τ-1 : ℝ) : ℂ)) (r : Rows) :
    Scalar u (derivative r : Laurent s w) (deriv (value r τ)) := by
  let N := r.length-1
  let c := fun j : ℕ => coeff τ (r[j]?.getD [])
  let d := fun j : ℕ => ∑ k ∈ range (N+1),
    if j < k ∧ (k-j)%2 = 1 then (k:ℝ) * c k else 0
  have h (j : ℕ) (hj : j ≤ N) : Scalar u (suffix r (j+1) (N-j) : Laurent s w)
      (fun _ => d j) := by
    convert scalarSuffix (s := s) (w := w) hu he r (j+1) (N-j) using 1
    funext z
    unfold d
    rw [show N+1 = j+1+(N-j) by omega, sum_range_add]
    have hz : ∑ k ∈ range (j+1), (if j < k ∧ (k-j)%2 = 1 then (k:ℝ) * c k else 0) = 0 := by
      refine sum_eq_zero fun k hk => ite_eq_right ?_
      simp only [mem_range] at hk
      omega
    rw [hz, zero_add]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | rfl | omega
  have hd : deriv (value r τ) = fun z => (8:ℝ)/11 * f N d z := by
    funext z
    change deriv (f N c) z = _
    rw [(hasDerivAt_f (N := N) (c := c) (d := fun j => 8*d j) (fun _ _ => rfl) z).deriv]
    simp only [f, mul_assoc, ← mul_sum]
    ring
  rw [hd, derivative]
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (Scalar.rat u 8 (d := 11) (by decide)).mul (scalarAssemble hu h)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
