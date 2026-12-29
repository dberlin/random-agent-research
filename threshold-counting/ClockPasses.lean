module

public import ClockTotals

@[expose] public section
namespace ThresholdCounting.ClockTotals

/-- The instrumented runs perform setup, scope loading, parameter selection,
roster construction, supported compression, a final store scan and answer
materialization. A second store scan occurs inside support repair. -/
theorem passes {setup scopes params roster support load answers : ℕ}
    {a b c r store v w budget : ℕ} (start : setup ≤ a) (read : scopes ≤ c)
    (scalar : params ≤ a) (rows : roster ≤ b) (compress : support ≤ r + (store + v))
    (inner : store ≤ c) (outer : load ≤ c) (write : answers ≤ w)
    (bound : a + (a + (b + (3*c + r + v + w))) ≤ budget) :
    (setup + scopes) + (params + (roster + (support + (load + answers)))) ≤ budget := by
  omega

end ThresholdCounting.ClockTotals
