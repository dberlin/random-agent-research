import LLLKernel

/-! Connect the padded instruction schedule to the concrete arithmetic
expressions and all materialized table updates. Formula trees expand shared
arithmetic (so the charge is conservative). They are not search witnesses:
the executable updates in `Data` determine every output. -/

namespace NoisyRecovery.LLL
open NRLLL NRLLL.LLL Matrix Finset

variable {d w W : ℕ} {A : Mat d} {s : State d}

/-- Realization of each output register, with a total binary circuit budget.
The unused part of the 64-slot tile covers tests, indexing and transfers. -/
def Tile (W : ℕ) (s : State d) := ∃ (b m : Fin d → Fin d → Formula) (v : Fin d → Formula),
  (∀ i j, (b i j).val = s.b i j) ∧ (∀ i j, (m i j).val = s.μ i j) ∧ (∀ i, (v i).val = s.B i) ∧
  (∑ i, ((∑ j, ((b i j).gates W + (m i j).gates W)) + (v i).gates W)) ≤
    39*(d+1)^2 * Runtime.unitCost W

theorem Writes.tile (h : Writes w s) (hw : 2^16*(w+1) ≤ W) : Tile W s := by
  choose b eb cb using fun i j => (h.1 i j).realized hw
  choose m em cm using fun i j => (h.2.1 i j).realized hw
  choose v ev cv using fun i => (h.2.2 i).realized hw
  refine ⟨b,m,v,eb,em,ev,?_⟩
  calc
    _ ≤ ∑ _ : Fin d, ((∑ _ : Fin d, (9*Runtime.unitCost W + 19*Runtime.unitCost W)) +
          11*Runtime.unitCost W) := by
      exact sum_le_sum fun i _ => Nat.add_le_add (sum_le_sum fun j _ => Nat.add_le_add (cb i j) (cm i j)) (cv i)
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      nlinarith [Nat.zero_le (Runtime.unitCost W),Nat.zero_le (d * Runtime.unitCost W),
        Nat.zero_le (d^2 * Runtime.unitCost W)]

/-- One pass can be executed by exactly the number of state rewrites charged
by `step`. The sweep case includes all intermediate prefix states. -/
def StepTiles (W : ℕ) (s : State d) (p k : Fin d) :=
  let t := store (s.reduce k p)
  Tile W t ∧ if t.Short p k then Tile W (store (t.exchange p k)) else
    ∀ (v : List (Fin d)) (l : Fin d) (z : List (Fin d)), below d p.val = v ++ l::z →
      Tile W (store ((sweep t k v).reduce k l))

theorem step_tiles (ha : A.det ≠ 0) (hw : 2^16*(width d (bits A)+1) ≤ W) {p k : Fin d}
    (hx : Path A (s,k.val)) (next : k.val = p.val+1) : StepTiles W s p k := by
  have hs := path_small ha hx
  have ht : Table A (store (s.reduce k p)) := prefix_table hx next (v := []) (t := below d p.val) rfl
  unfold StepTiles; dsimp only
  constructor
  · rw [store_eq]; exact (reduce_cells hs k p).tile hw
  · split
    · rw [store_eq (Data.exchange ..)]
      exact (exchange_cells (ht.small ha) p k).tile hw
    · intro v l z he
      rw [store_eq (Data.reduce ..)]
      exact (reduce_cells ((prefix_table hx next he).small ha) k l).tile hw

/-- This property describes the actual calls made by the fuel recursion.
The counter is accumulated alongside those same branches. -/
def Trace (W : ℕ) : ℕ → State d × ℕ → Prop
  | 0, _ => True
  | n+1, x =>
      if h : x.2 < d then
        (∀ p k : Fin d, x.2 = k.val → k.val = p.val+1 → StepTiles W x.1 p k) ∧
        Trace W n (step x.1 x.2 h).1
      else True

theorem trace_of_path (ha : A.det ≠ 0) (hw : 2^16*(width d (bits A)+1) ≤ W)
    {x : State d × ℕ} (hx : Path A x) (n : ℕ) : Trace W n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [Trace]; split
    next h =>
      refine ⟨fun p k e next => ?_,ih (path_step hx h)⟩
      apply step_tiles ha hw _ next
      rw [← e]; exact hx
    next => trivial

/-- Every Gram pivot and the diagonal/quotient initialization. -/
def InitTiles (A : Mat d) (W : ℕ) := ∀ m ≤ d, ∀ i j k : Fin d,
    let H := pivots (gram A) m
    (∃ f : Formula, f.val = pivotOn H k i j ∧ f.gates W ≤ 7*Runtime.unitCost W) ∧
    (∃ f : Formula, f.val = H i j / H j j ∧ f.gates W ≤ 3*Runtime.unitCost W)

theorem full_trace (ha : A.det ≠ 0) (hw : 2^16*(width d (bits A)+1) ≤ W) :
    InitTiles A W ∧ Trace W (fuel d (bits A)) (init (gram A),1) ∧
    (reduce A).2 ≤ fuel d (bits A)*(d+1) := by
  refine ⟨?_, trace_of_path ha hw Relation.ReflTransGen.refl _,(reduce_spec A ha).2.2.2⟩
  intro m hm i j k
  obtain ⟨a,b⟩ := pivot_cells (pivot_small ha hm) i j k
  exact ⟨a.realized hw,b.realized hw⟩

end NoisyRecovery.LLL

#print axioms NoisyRecovery.LLL.full_trace
