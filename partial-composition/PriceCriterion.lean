module

public import PriceClock
public import ParityCriterion
public import SignalBound

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote
open LocalRead Signal PrefixRank.Borrow Sweep.SequentialSweep.Routing.Uniform
variable {N : ℕ}

private lemma joint_values (large : 16 ≤ depth N) :
    let v := valid large
    let z := joint N (Sweep.SequentialSweep.Routing.Uniform.pack (plan N) [])
    z.report = ⟨listPrice v (plan N),cost v 0 (plan N),cost v 4 (plan N)⟩ ∧
    z.threshold = answer N ∧ z.exactProduct = decide (answer N = (cost v 0 (plan N) : Cost)) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  have q := quote_eq large (show Fits N (plan N) from total.le) chain
  simp only [joint,parse_tape,show weights N (generateColumns N).1 = bank N from rfl,
    pass_spec,q,answer,true_and]
  exact decide_eq_decide.mpr Iff.rfl

private lemma test (large : 16 ≤ depth N) :
    answer N = (cost (valid large) 0 (plan N) : Cost) ↔ affineChecks (valid large) (plan N).tail := by
  obtain ⟨T,h,_,_,iff⟩ := product_criterion large
  obtain ⟨U,e,g⟩ := answer_exact large
  have eq : U = T := Nat.le_antisymm ((g _).mp ((h _).mpr le_rfl)) ((h _).mp ((g _).mpr le_rfl))
  rw [e,eq]
  exact Iff.trans (show (T : Cost) = (cost (valid large) 0 (plan N) : Cost) ↔
    T = cost (valid large) 0 (plan N) from
      ⟨fun p => Nat.le_antisymm (WithTop.coe_le_coe.mp p.le) (WithTop.coe_le_coe.mp p.ge),
       fun p => congrArg (fun x : ℕ => (x : Cost)) p⟩) iff

/-- Original greedy list, not the modified row basis. The input of the
    two controller paths in `Prepared` is just the binary size. The
    final equality bit decides the family of affine-span tests without
    constructing the spans or enumerating any terms. -/
theorem binary_product (large : 16 ≤ depth N) :
    let v := valid large
    let tape := Sweep.SequentialSweep.Routing.Uniform.pack (plan N) []
    let z := joint N tape
    Prepared N ∧ (parse (bits N) tape).stages = plan N ∧
    Safe N (plan N) (start N) ∧ FitsWords N (store (bank N)) (plan N) ∧
    headerTime N + setupPrice N + z.time ≤ 2^37*N^8*(Nat.log 2 N+1)^2 ∧
    z.report.prices = listPrice v (plan N) ∧
    z.report.lower = cost v 0 (plan N) ∧ z.report.upper = cost v 4 (plan N) ∧
    (z.exactProduct = true ↔ affineChecks v (plan N).tail) ∧
    ∃ T : ℕ, z.threshold = (T : Cost) ∧ (∀ d, Recovers large d ↔ T ≤ d) ∧
      z.report.lower ≤ T ∧ T ≤ z.report.upper ∧
      (groups N - 16*(plan N).length) * z.report.upper ≤ groups N * z.report.lower ∧
      ∀ q : ℕ, q+1 ≤ depth N → q*z.report.upper ≤ (q+1)*z.report.lower := by
  intro v tape z
  obtain ⟨r,a,f⟩ := joint_values large
  obtain ⟨T,t,h⟩ := answer_exact large
  obtain ⟨lower,upper,ratio,close⟩ := sandwich large
  refine ⟨prepared large,?_,(safe large).2.2.2,fits large,joint_clock large,
    congrArg Report.prices r,congrArg Report.lower r,congrArg Report.upper r,?_,
    T,a.trans t,h,?_,?_,?_,?_⟩
  · exact congrArg Counters.stages (parse_tape (bits N) (plan N))
  · rw [show z.exactProduct = _ from f,decide_eq_true_eq]
    exact test large
  · exact (congrArg Report.lower r).le.trans (lower _ ((h _).mpr le_rfl))
  · exact ((h _).mp upper).trans (congrArg Report.upper r).ge
  · rw [show z.report = _ from r]; exact ratio
  · rw [show z.report = _ from r]; exact close

end PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote
