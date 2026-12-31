module

public import SketchClock

@[expose] public section

/-!
# Theorem 4: statements and axiom report

* `Sketch.sketch` — the algorithm (prefix search through `Sketch.solverCall`, then elimination).
* `Sketch.parity_sketch` — correctness under the promise `Sketch.Promise`.
* `Sketch.promise_full` — the promise is satisfiable for every comparison.
* `Sketch.missed_direction` — the rank argument.
* `Sketch.massEst_accurate`, `Sketch.retained_per_level` — the search.
* `Sketch.csketch_val`, `Sketch.csketch_cost`, `Sketch.callCount_le`, `Sketch.width_poly`,
  `Sketch.width_count`, `Sketch.sliceEst_fits` — cost relative to one clocked solver slice.
-/

open ThresholdCounting.Sketch

#print axioms parity_sketch
#print axioms promise_full
#print axioms missed_direction
#print axioms massEst_accurate
#print axioms retained_spec
#print axioms retained_per_level
#print axioms solverCall_spec
#print axioms csketch_val
#print axioms csketch_cost
#print axioms callCount_le
#print axioms width_poly
#print axioms width_count
#print axioms sliceEst_fits
#print axioms sketch_span
#print axioms sliceClock_nonempty
