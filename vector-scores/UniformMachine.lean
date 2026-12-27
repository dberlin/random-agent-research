module

public import UniformFamily

@[expose] public section

/-!
Operational semantics for the write-only output stage. A configuration saves a
program counter and the two loop indices. A transition either halts, writes a
single record and continues, or performs a silent update. No transition reads
the trace or materializes a traversal. The scale parameters remain in registers;
`Fits` bounds those and the scratch computations used inside a transition.
-/
namespace VectorScores.Printer

inductive PC where
  | declare (gate : ℕ)
  | port (gate slot : ℕ)

def PC.small (W : ℕ) : PC → Prop
  | .declare i => Nat.size i ≤ W
  | .port i j => Nat.size i ≤ W ∧ Nat.size j ≤ W

abbrev Controller := PC → Option (PC × Option Record)

/-- An inductive run is finite, and both indices must fit at *every* visited
configuration, not just at termination. -/
inductive Executes (step : Controller) (W : ℕ) : PC → List Record → Prop where
  | halt {s} : PC.small W s → step s = none → Executes step W s []
  | more {s next r tape} : PC.small W s → step s = some (next, r) →
      Executes step W next tape → Executes step W s (r.toList ++ tape)

private def Segment (step : Controller) (W : ℕ) (a b : PC) (t : List Record) :=
  ∀ tail, Executes step W b tail → Executes step W a (t ++ tail)

private theorem loop_run {step : Controller} {W : ℕ} {A : Type}
    (c : Counter A) (pc : ℕ → PC) (body : A → List Record)
    (h : ∀ i : Fin c.limit, Segment step W (pc i) (pc (i.val + 1)) (body (c.atIndex i))) :
    Segment step W (pc 0) (pc c.limit) (loop c body) := by
  let xs := List.finRange c.limit
  let emit := fun i => body (c.atIndex i)
  have go : ∀ i ≤ c.limit, Segment step W (pc 0) (pc i) ((xs.take i).flatMap emit) := by
    intro i hi
    induction i with
    | zero => intro tail ht; simpa using ht
    | succ i ih =>
      have hi' : i < xs.length := by simpa [xs] using hi
      rw [List.take_succ_eq_append_getElem hi', List.flatMap_append, List.flatMap_singleton]
      have hx : xs[i] = (⟨i,hi⟩ : Fin c.limit) := by simp [xs]
      rw [hx]
      intro tail ht
      rw [List.append_assoc]
      exact ih (by omega) _ (h ⟨i,hi⟩ _ ht)
  have h := go c.limit le_rfl
  rw [List.take_of_length_le (show xs.length ≤ c.limit by simp [xs])] at h
  exact h

section Transitions

variable {k m L N b w : ℕ} [NeZero b] [NeZero w]

/-- Gate headers and port probes alternate in the nested-counter order. `h` is a
proof that the consecutive input numbers fit; it carries no data. -/
def control (threshold : ℕ) (h : varCount k m L ≤ N) : Controller
  | .declare i =>
    if hi : i < (gates k m b w).limit then
      let g := (gates k m b w).atIndex ⟨i, hi⟩
      some (.port i 0, some (.gate (index g) (orF k m b 8 w g)
        (decide (index g = index (gOut : Gate k m b 8 w)))))
    else none
  | .port i j =>
    if hi : i < (gates k m b w).limit then
      let g := (gates k m b w).atIndex ⟨i, hi⟩
      if hj : j < (ports g).2.limit then
        let p := (ports g).2.atIndex ⟨j, hj⟩
        some (.port i (j + 1), (send (L := L) threshold g p).map fun x => line index g
          (Prod.map (Sum.map (fun v => Fin.castLE h (varEquiv _ _ _ v)) id) id x))
      else some (.declare (i + 1), none)
    else none

theorem control_run (threshold : ℕ) (h : varCount k m L ≤ N) (W : ℕ)
    (hg : Nat.size (gates k m b w).limit ≤ W)
    (hp : ∀ g : Gate k m b 8 w, Nat.size (ports g).2.limit ≤ W) :
    Executes (control (b := b) (w := w) threshold h) W (.declare 0)
      (trace (b := b) (w := w) threshold h) := by
  let step := control (b := b) (w := w) threshold h
  let c := gates k m b w
  have whole : Segment step W (.declare 0) (.declare c.limit)
      (trace (b := b) (w := w) threshold h) := by
    unfold trace
    apply loop_run _ PC.declare
    intro i tail ht
    have hi := (Nat.size_le_size i.isLt.le).trans hg
    let g := c.atIndex i
    have hj : ∀ j ≤ (ports g).2.limit, Nat.size j ≤ W :=
      fun _ hle => (Nat.size_le_size hle).trans (hp g)
    refine Executes.more (next := .port i 0) (r := some (.gate (index g) (orF k m b 8 w g)
      (decide (index g = index (gOut : Gate k m b 8 w))))) hi ?_ ?_
    · simp only [step, control]
      split
      · rfl
      · next hn => exact (hn i.isLt).elim
    · have exit : Executes step W (.port i (ports g).2.limit) tail := by
        refine Executes.more (next := .declare (i.val + 1)) (r := none)
          ⟨hi, hj _ le_rfl⟩ ?_ ht
        simp only [step, control]
        split
        · split
          · next hn => exact (lt_irrefl (ports g).2.limit hn).elim
          · rfl
        · next hn => exact (hn i.isLt).elim
      refine loop_run (ports g).2 (PC.port i) _ ?_ _ exit
      intro j suffix hs
      let p := (ports g).2.atIndex j
      let f := fun x : Wire k m L b w => line index g
        (Prod.map (Sum.map (fun v => Fin.castLE h (varEquiv _ _ _ v)) id) id x)
      have e : (send threshold g p).toList.map f = ((send threshold g p).map f).toList := by
        cases send (L := L) threshold g p <;> rfl
      change Executes step W _ ((send threshold g p).toList.map f ++ _)
      rw [e]
      refine Executes.more ⟨hi, hj _ j.isLt.le⟩ ?_ hs
      simp only [step, control]
      split
      · split
        · rfl
        · next hn => exact (hn j.isLt).elim
      · next hn => exact (hn i.isLt).elim
  have endRun : Executes step W (.declare c.limit) [] := by
    refine Executes.halt hg ?_
    simp [step, control, c]
  simpa using whole [] endRun

end Transitions

/-- The operational execution test for the nontrivial stage. Below the first
scale the whole tape is the single constant-output record. -/
def Printed (second : Bool) (N W : ℕ) (tape : List Record) : Prop :=
  Fits second N W ∧
  let S := family second
  let k := search second N
  if h : 4 ≤ k ∧ S.len k ≤ N then
    Executes (control (k := k) (m := positions second k) (L := S.aux k)
      (b := bP k) (w := wdP k) (S.words k) h.2) W (.declare 0) tape
  else tape = [.gate 0 true true]

theorem printed_run (second : Bool) (N : ℕ) :
    Printed second N (bits N) (run second (List.replicate N ())) := by
  refine ⟨run_fits second N, ?_⟩
  simp only [run, count_eq, List.length_replicate, zero_add]
  split
  · rename_i h
    obtain ⟨hg,hp,_⟩ := run_bits second h.1 (search_le second N)
    exact control_run _ h.2 _ hg hp
  · rfl

/-- Logspace-uniformity, linear wire count and depth for the exact two families,
including padding and all short input lengths. The single program `run second`
and all constants are fixed before the input length. -/
theorem uniform_transducer (second : Bool) :
    ∃ K C depth : ℕ, ∀ N : ℕ,
      Printed second N (K * Nat.size (N + 1)) (run second (List.replicate N ())) ∧
      ∃ (γ : Type) (_ : Fintype γ) (c : ACircuit (Fin N) γ) (out : γ),
        Describes (run second (List.replicate N ())) c out ∧
        (∀ g, c.level g < depth) ∧ c.wires ≤ C * N ∧
        ∀ x, c.eval x out = (family second).famN N x :=
  ⟨512 * (E8 + 1), C0, 25, fun N => ⟨printed_run second N, (uniform second N).2⟩⟩

end VectorScores.Printer
