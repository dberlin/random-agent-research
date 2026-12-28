module
public import CircuitBudget
public import CircuitFormat
public import CircuitWalk

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint
open SequentialSweep
open SequentialSweep.Routing.Uniform (HeaderPC PlanPC headerStep planStep header_run plan_run
  setup_bound setupPrice headerTime)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open scoped Classical
variable {N : ℕ}

/-- The only read-only input is src. Each transition to the next pass
    consumes the preceding result: the restored size from the first pass
    goes to the sweep, and its final copy is used for the padding width.
    The final row and width tape of the sweep can stay in scratch. The
    last pass is priced by its register scans and bit transfers rather
    than a second simulation of the sequential controller. -/
def Run (src : List Bool) (ticks : ℕ) (out : List Bool) : Prop :=
  ∃ u v z n a k r B e a' tape n' d row hist work,
    Path headerStep HeaderPC.live (.init (.copy (.go src []))) u (.done n a k r B e) ∧
    Path planStep PlanPC.live (.fuel a B e 4) v (.spend a' (.done tape)) ∧
    Path binaryStep BinarySweep.live (.setup (paramStart n)) z (.run n' d (.iterate (.halt row hist))) ∧
    finish n' a' k r hist tape = (out,work) ∧ ticks = u+1+v+1+z+1+work

/-- There is no ambiguity in the output or the clock even though the
    run judgement hides the intermediate tapes. -/
theorem unique {src x y : List Bool} {i j : ℕ} (a : Run src i x) (b : Run src j y) :
    i = j ∧ x = y := by
  obtain ⟨u,v,z,n,f,k,r,B,e,f',t,n',d,s,h,w,a₁,a₂,a₃,a₄,rfl⟩ := a
  obtain ⟨u₁,v₁,z₁,n₁,g,k₁,r₁,B₁,e₁,g',t₁,n₂,d₁,s₁,h₁,w₁,b₁,b₂,b₃,b₄,rfl⟩ := b
  obtain ⟨rfl,eq⟩ := a₁.unique b₁ (fun h => h) (fun h => h)
  cases eq
  obtain ⟨rfl,eq⟩ := a₂.unique b₂ (fun h => h) (fun h => h)
  cases eq
  obtain ⟨rfl,eq⟩ := a₃.unique b₃ (fun h => h) (fun h => h)
  cases eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (a₄.symm.trans b₄)
  exact ⟨rfl,rfl⟩

private theorem cost (large : 16 ≤ depth N) {v : ℕ} (hv : v ≤ setupPrice N) :
    headerTime N+1+v+1+binaryTime N+1+bitPrice (width N)*postOps N ≤ N^4114 := by
  have h := (header_run large).2
  have p := hv.trans (setup_bound large)
  have sz := base_size large
  have pos : 0 < N := by omega
  have d : Nat.log 2 N+1 ≤ N := Nat.log_lt_self 2 pos.ne'
  have sweep : binaryTime N ≤ 2^33*N^11 := by
    refine ((binary_sweep large).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d 3))).trans_eq ?_
    ring
  have post := bit_bound large
  have lower : 11 ≤ (4113 : ℕ) := by decide
  rw [show (4114 : ℕ) = 4113+1 from rfl]
  generalize 4113 = e at post lower ⊢
  have n2 : N^2 ≤ N^e := Nat.pow_le_pow_right pos (by omega)
  have n11 : N^11 ≤ N^e := Nat.pow_le_pow_right pos lower
  have power : 0 < N^e := Nat.pow_pos pos
  rw [pow_succ' N e]
  refine le_trans ?_ (Nat.mul_le_mul_right _ sz)
  omega

/-- The complete self-delimiting numerical circuit, from the canonical
    low-first size alone. In addition to generation, expose all register
    and shift bounds needed by the bit-cost interpretation. -/
theorem binary_circuit (large : 16 ≤ depth N) :
    let src := SequentialSweep.mask (Nat.log 2 N+1) N
    (∃ steps ≤ N^4114, Run src steps (payload (numericalCircuit N))) ∧
    N ≤ limit N ∧ limit N < 2^width N ∧ width N < 2^width N ∧
    (∀ (t : ℕ) (l : List ℕ), Fits N (t::l) → (t::l).IsChain (fun t u => 2*u+1 ≤ 3*t) →
      SafeStage (data N) (assemble (data N) l) t (limit N)) ∧
    (∀ j x, j ≤ groups N → applyColumns (fun z => (data N).columns[z]?.getD 0) j x < 2^labels N) ∧
    (∀ j x, let p := data N
            (walkEdge p.m p.k p.columns j x).1 = syndromeEdge p.m p.k p.columns j x ∧
              (walkEdge p.m p.k p.columns j x).2 ≤ edgeOps p.k) := by
  intro src
  obtain ⟨n,lim,w⟩ := registers large
  refine ⟨?_,n,lim,w,fun _ _ fit chain => safe_stage large fit chain,partial_fit N,walk_history N⟩
  obtain ⟨v,hv,p⟩ := plan_run large
  let d := Nat.log 2 N+1
  let k := groups N
  let m := labels N
  let last := loopRow (2*k+1) (run m k).1
  refine ⟨_,cost large hv,headerTime N,v,binaryTime N,src,bits N,k,k-m,d-68,Nat.clog 2 d-1,
    bits N,SequentialSweep.Routing.Uniform.pack (plan N) [],src,SequentialSweep.mask d d,last,
    history N,bitPrice (width N)*postOps N,
    (header_run large).1,p,(binary_sweep large).1,finish_eq large,rfl⟩

/-- The binary relation specifies precisely one dense circuit at this
    arity, including its numbering, sharing and nonedges. -/
theorem prints_iff (large : 16 ≤ depth N) (c : Dense N) :
    (∃ steps ≤ N^4114, Run (SequentialSweep.mask (Nat.log 2 N+1) N) steps (payload c)) ↔
      c = numericalCircuit N := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,_,run⟩ := (binary_circuit large).1
    exact payload_injective N (unique h run).2
  · rintro rfl
    exact (binary_circuit large).1

/-- The total monotone ORs from the degree proof, with the very same
    two circuit ports and adjacency matrices. This is construction in
    polynomial time in N, not in the length of its binary encoding. -/
theorem uniform_circuit (large : 16 ≤ depth N) :
    ∃ P : Printed N,
      P.width ≤ 2^((depth N+11)*(1+4*(depth N+1))) ∧ P.size ≤ 2^(80*P.width) ∧
      N < 2^68 * bdeg P.family.promise ∧
      (∃ steps ≤ N^4114, Run (SequentialSweep.mask (Nat.log 2 N+1) N) steps (payload (numericalCircuit N))) ∧
      (numericalCircuit N).depth ≤ 3*(1+4*(depth N+1))+1 ∧
      (numericalCircuit N).width ≤ N^2054 ∧
      (numericalCircuit N).entries ≤ (3*(1+4*(depth N+1))+1)*(N^2054)^2 ∧
      (∀ x b, (numericalCircuit N).eval x b = true ↔ P.family.colorOr b x) ∧
      ∀ b, Monotone (P.family.colorOr b) ∧
        (∀ x s, P.family.promise x = some s → (P.family.colorOr b x ↔ s = b)) ∧
        ∀ (d : ℕ) (p : Cube (Fin N) → ℝ), Deg (ordinary _).coord d p →
          (∀ x, |p x - (if P.family.colorOr b x then 1 else 0)| ≤ 1/3) → N < 2^68 * (3*d) := by
  obtain ⟨P,w,s,_,_,_,hard,_,_,_,d,width,entries,h,_,colors⟩ := explicit_linear large
  exact ⟨P,w,s,hard,(binary_circuit large).1,d,width,entries,h,
    fun b => ⟨(colors b).1,(colors b).2.2⟩⟩

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
