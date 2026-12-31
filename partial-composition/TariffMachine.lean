module

public import TariffSafety
public import UniformHeader

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead PrefixRank.Borrow Sweep.SequentialSweep.Routing.Uniform
variable {N : ℕ}

/- Random-access bit accounting, as in PrefixDirectoryCost. A visit is
   one padded-cell action, not an arbitrary map evaluation. The largest
   action (convolution) uses a key XOR, two reads, a flagged ripple sum,
   comparison, select, and counter increment/test. A scatter uses two
   reads, a write, mask tests and compare-select instead. A column visit
   reads one column, evaluates at most k AND-XOR pairs and increments one
   k-bit counter. Allow 16 transfers at 4k each (bank tag, address and
   tagged value), 12 ripple/compare/select operations at 12k each and
   48k individual gates for tests, routing and loop control. A whole
   table is never transferred in one visit. -/
def visit (k : ℕ) := 16*(4*k) + 12*(12*k) + 48*k

/-- The two initialization rows share a key scan; charge them separately.
    Each of k convolutions scans S² pairs, writes S outputs and appends
    its zero entry. Scattering and remapping each scan 2^m addresses. -/
def layerVisits (M k S : ℕ) := 2*M + 2*S + 1 + k*(S*S + S + 1)

def pass (N : ℕ) (W : Vector ℕ (2^labels N)) : List ℕ → Vector Cost (2^labels N) → Cost × ℕ
  | [],P => (output N (load P), (scan (labels N)).length + 1)
  | t::l,P =>
    let a := pass N W l (layer N t l W P)
    let M := (scan (labels N)).length
    let S := (scan (weightBits (bits N) l)).length
    (a.1,layerVisits M (groups N) S + a.2)

def visits (N : ℕ) : List ℕ → ℕ
  | [] => 2^labels N + 1
  | _::l => layerVisits (2^labels N) (groups N) (2^weightBits (bits N) l) + visits N l

lemma pass_spec (N : ℕ) (l : List ℕ) (p : Table N) :
    pass N (store (bank N)) l (store p) = (run N (bank N) l p,visits N l) := by
  induction l generalizing p with
  | nil => simp only [pass,run,visits,scan_length,load_store]
  | cons t l ih => simp only [pass,run,visits,scan_length,layer_spec,ih]

/-- The actual control paths emit the unary stage tape from the binary
    size. Keep k and k−m, so no separate label width is requested. -/
def Prepared (N : ℕ) : Prop :=
  let d := Nat.log 2 N + 1
  let src := Sweep.SequentialSweep.mask d N
  Within headerStep HeaderPC.live (.init (.copy (.go src []))) (headerTime N)
    (.done src (bits N) (groups N) (groups N-labels N) (d-68) (Nat.clog 2 d-1)) ∧
  Within planStep PlanPC.live (.fuel (bits N) (d-68) (Nat.clog 2 d-1) 4) (setupPrice N)
    (.spend (bits N) (.done (Sweep.SequentialSweep.Routing.Uniform.pack (plan N) [])))

lemma prepared (large : 16 ≤ depth N) : Prepared N :=
  ⟨⟨_,le_rfl,(header_run large).1⟩,plan_run large⟩

/-- After the unary setup, copying/parsing the schedule and computing
    suffix widths can use a complete fresh scan per stage. For each mask
    charge all k columns, a weight-bank write and a leaf-bank write. -/
def machine (N : ℕ) : Cost × ℕ :=
  let H := generateColumns N
  let W := store (weights N H.1)
  let a := pass N W (plan N) (store (start N))
  let startup := headerTime N + setupPrice N + 256*N^3
  (a.1,startup + H.2 + visit (groups N) * ((scan (labels N)).length * (groups N+2) + a.2))

theorem machine_spec (N : ℕ) : machine N = (answer N,
    headerTime N + setupPrice N + 256*N^3 + columnCost (labels N) (groups N) +
      visit (groups N) * (2^labels N * (groups N+2) + visits N (plan N))) := by
  have e : (generateColumns N).2 = columnCost (labels N) (groups N) :=
    congrArg Prod.snd (generateColumns_spec N)
  unfold machine
  dsimp only
  rw [show weights N (generateColumns N).1 = bank N from rfl,pass_spec,e,scan_length]
  rfl

end PartialComposition.Secret.Linear.ParityPrice.Tariff
