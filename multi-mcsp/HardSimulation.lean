module

public import TMCompile

@[expose] public section
namespace Multi.Hard
open Multi.TM

variable {Q A : Type} (M : OneTape Q A)

/-- The clock can safely be exhausted because the transducer absorbs halts. -/
def trace (x : List Bool) : ℕ → OneTape.Cfg Q A
  | 0 => M.initial x
  | t+1 => M.step (trace x t) false

/-- Projecting a step does not require any decision procedure on the tape
    alphabet. Expose the transition fields before using its three cases. -/
theorem step_view (c : OneTape.Cfg Q A) :
    M.step c false =
      let a := M.move c.q (c.tape c.pos) false
      ⟨a.1,if a.2.2 = 0 then c.pos - 1 else if a.2.2 = 1 then c.pos else c.pos + 1,
        fun i => if i = c.pos then a.2.1 else c.tape i⟩ := by
  unfold OneTape.step
  rcases M.move c.q (c.tape c.pos) false with ⟨q,v,d⟩
  rfl

theorem trace_head (x : List Bool) (t : ℕ) : (trace M x t).pos ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [trace]
    simp only [step_view]
    split_ifs <;> omega

theorem trace_blank (x : List Bool) (t i : ℕ) (hi : x.length + t ≤ i) :
    (trace M x t).tape i = M.blank := by
  induction t with
  | zero => simp [trace,OneTape.initial,List.getElem?_eq_none (by omega : x.length ≤ i)]
  | succ t ih =>
    have ne : i ≠ (trace M x t).pos := by have := trace_head M x t; omega
    simpa only [trace,step_view,ite_eq_right ne] using ih (by omega)

private theorem run_eq (det : M.Deterministic) {x : List Bool} {u t : ℕ}
    {d : OneTape.Cfg Q A} (run : M.Run (trace M x u) t d) : trace M x (u+t) = d := by
  induction t generalizing u with
  | zero => cases run; rfl
  | succ t ih =>
    cases run with
    | @cons _ b _ _ rest =>
      have eq : M.step (trace M x u) b = trace M x (u+1) := by
        rw [trace]
        simp only [OneTape.step,det _ _ b]
      rw [eq] at rest
      rw [show u+t.succ = u+1+t by omega]
      exact ih rest

theorem trace_final (det : M.Deterministic)
    (halt : ∀ (c : OneTape.Cfg Q A) b, M.accept c.q = true → M.step c b = c)
    {x : List Bool} {k T : ℕ} {d : OneTape.Cfg Q A} (run : M.Run (M.initial x) k d)
    (yes : M.accept d.q = true) (stop : k ≤ T) : trace M x T = d := by
  induction T, stop using Nat.le_induction with
  | base => simpa using run_eq M det (u := 0) (x := x) run
  | succ t _ ih => rw [trace,ih,halt d false yes]

/-- The machine is required to print blanks beyond the response. The finite
    prefix being simulated therefore contains every response bit, even if
    the transducer did not come with a separate output length bound. -/
theorem response_length (x y : List Bool) (T : ℕ)
    (out : ∀ i, M.output ((trace M x T).tape i) = y[i]?) : y.length ≤ x.length + T := by
  have blank : M.output M.blank = none := by
    have h := out (x.length+T+y.length)
    rw [trace_blank M _ _ _ (by omega),List.getElem?_eq_none (by omega)] at h
    exact h
  by_contra! h
  have he := out (x.length+T)
  rw [trace_blank M _ _ _ le_rfl,blank,List.getElem?_eq_getElem h] at he
  cases he

end Multi.Hard
