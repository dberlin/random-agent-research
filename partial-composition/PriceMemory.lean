module

public import PriceCriterion
public import PriceMultiply
public import PricePass

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
open Quote LocalRead Signal PrefixRank.Borrow Sweep.SequentialSweep.Routing.Uniform
variable {N : ℕ}

/-- The two traversals share the one weight bank and the parsed schedule.
    The extra products operate only on their accumulating word registers.
    The reported time includes transfers at the padded cell rate. -/
def program (N : ℕ) (tape : List Bool) : Result :=
  let schedule := parse (bits N) tape
  let H := generateColumns N
  let W := store (weights N H.1)
  let a := passes N W schedule.stages (store (start N))
  let z := report N W schedule.stages
  let k := groups N
  let M := (scan (labels N)).length
  ⟨z.1,a.1,decide (a.1 = (z.1.lower : Cost)),visit k * (tape.length*schedule.stages.length) + H.2 +
    visit k * (M*(k+2)+a.2) + visit k * z.2⟩

theorem program_eq (large : 16 ≤ depth N) :
    program N (Sweep.SequentialSweep.Routing.Uniform.pack (plan N) []) = Quote.joint N (Sweep.SequentialSweep.Routing.Uniform.pack (plan N) []) := by
  have r := (report_spec _ _ (fits large)).2
  simp only [program,Quote.joint,parse_tape,passes_eq,
    show weights N (generateColumns N).1 = bank N from rfl,r,overhead]

/-- Exact prices, threshold and affine-criterion bit, now for explicit
    vector overwrites, pair reductions and shift-add register loops. -/
theorem charged (large : 16 ≤ depth N) :
    let v := valid large
    let tape := Sweep.SequentialSweep.Routing.Uniform.pack (plan N) []
    let z := program N tape
    Prepared N ∧ (parse (bits N) tape).stages = plan N ∧
    Safe N (plan N) (start N) ∧ WordSafe N (store (bank N)) (plan N) ∧
    headerTime N + setupPrice N + z.time ≤ 2^37*N^8*(Nat.log 2 N+1)^2 ∧
    z.report.prices = listPrice v (plan N) ∧
    z.report.lower = cost v 0 (plan N) ∧ z.report.upper = cost v 4 (plan N) ∧
    (z.exactProduct = true ↔ affineChecks v (plan N).tail) ∧
    ∃ T : ℕ, z.threshold = (T : Cost) ∧ (∀ d, Recovers large d ↔ T ≤ d) ∧
      z.report.lower ≤ T ∧ T ≤ z.report.upper ∧
      (groups N - 16*(plan N).length) * z.report.upper ≤ groups N * z.report.lower ∧
      ∀ q : ℕ, q+1 ≤ depth N → q*z.report.upper ≤ (q+1)*z.report.lower := by
  dsimp only
  rw [program_eq large]
  obtain ⟨a,b,c,f,z⟩ := binary_product large
  exact ⟨a,b,c,(report_spec _ _ f).1,z⟩

end PartialComposition.Secret.Linear.ParityPrice.Tariff.RAM
