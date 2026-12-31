module

public import ClockComputedPanel

@[expose] public section

/-! The instrumented twin `ctables` of `ProductPanel.tables` (Theorem 1). Every part of the run
is an instrumented computation: the setup (row enumeration, common denominators, score bounds,
widths and power tables, `Clock2Setup`), the scalar parameters (number of boxes, precisions,
`Clock2Setup.cparams`), the panel roster (`Clock2Roster.croster`), the supported compression
(`csupported`), and the final comparisons of every output word. -/
namespace ThresholdCounting
open Counted Finset

namespace ProductPanel

variable {K I : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}
variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] [Fintype I] [∀ i, Fintype (A i)]

section run
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)

/-- Number of output words of `tables`. -/
abbrev outCount (io : Order I) (ko : Order K) (he : 0 < ε) (f : ∀ i, J i → RationalTable A d)
    (a : K → ℚ) : ℕ :=
  count io.items.length (panelRoster ko (widths f a) he).items.length (precision (widths f a) ε)

/-- The compiled, instrumented panel tests. -/
abbrev ctests (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)
    (js : ∀ i, Order (J i)) (ε : ℚ) (f : ∀ i, J i → RationalTable A d) (a : K → ℚ)
    (u : Tests (widths f a) ε) : CTest A :=
  ccompile ko (termOrder ko js) ε (clearFractions (frac f a)) (cval ko.items.length letters io f a) u

omit [Fintype K] [DecidableEq K] [Fintype I] in
/-- The widths passed to the parameter computation are the widths of the comparisons. -/
lemma csetup_widths :
    (csetup io.items.length letters io ko js f a).val.map Prod.snd = ko.items.map (widths f a) := by
  rw [csetup_val, List.map_map]; rfl

/-- The instrumented twin of `tables`: setup, scalar parameters, panel roster, compilation of
the phase tables, supported compression, and finally all original comparisons on every output
word. -/
def ctables : SizedRun (outCount io ko he f a) ((Fin (outCount io ko he f a) → Word A) ×
    (Fin (outCount io ko he f a) → K → Bool)) :=
  let st := csetup io.items.length letters io ko js f a
  let params := cparams ko js ε (st.val.map Prod.snd)
  let data := scales ko st.val
  let rows := croster ko (fun i => (data i).2) he
  let panel := measuredPanel w letters io ko (termOrder ko js) (widths f a) he
    (clearFractions (frac f a)) (cvalFrom (fun i => (data i).1) ko.items.length letters io f a)
    ((termOrder ko js).items.map fun r => (r,(clearFractions (frac f a) r.1 r.2).scope)) rfl
    (fun i => (data i).2) (by unfold data st; rw [csetup_val, scales_map])
    params.val rows.val (croster_val ko _ he)
    (by unfold params st; rw [csetup_widths, cparams_val])
  let run : Counted ((Fin (outCount io ko he f a) → Word A) ×
      (Fin (outCount io ko he f a) → K → Bool)) := do
    tick (st.cost + (termOrder ko js).items.length * 2)
    tick params.cost
    tick rows.cost
    let D ← panel.toCounted
    let bits ← panel.answers ko D (ccompare letters io js f a)
    pure (D, bits)
  ⟨run, panel.size, panel.size_eq⟩

theorem ctables_val :
    (ctables w letters io ko js he f a).val.1 = (tables w letters io ko js he f a).1 ∧
    ∀ j i, (ctables w letters io ko js he f a).val.2 j i =
      comparisons RationalTable.value f a ((tables w letters io ko js he f a).1 j) i := by
  have h : (ctables w letters io ko js he f a).val.1 = (tables w letters io ko js he f a).1 := by
    simp only [ctables, bind_val, pure_val, measuredPanel_eq, csupported_val, csetup_val, scales_map]
    have e : (fun u => erase (ctests letters io ko js ε f a u)) =
        compile ko (termOrder ko js) ε (clearFractions (frac f a)) :=
      funext fun u => ccompile_erase ko (termOrder ko js) ε _ _ (cval_val ko.items.length letters io f a) u
    rw [e]
    rfl
  refine ⟨h, fun j i => ?_⟩
  rw [← h]
  simp only [ctables, bind_val, pure_val, SizedRun.answers_val, ccompare_val]

/-- The cost of `ctables`, split into its parts. -/
lemma ctables_cost :
    (ctables w letters io ko js he f a).cost =
      ((csetup io.items.length letters io ko js f a).cost + (termOrder ko js).items.length * 2) +
      ((cparams ko js ε (ko.items.map (widths f a))).cost +
      ((croster ko (widths f a) he).cost +
      ((csupported w letters io d (precision (widths f a) ε) (precision_pos (widths f a) he)
        (panelRoster ko (widths f a) he) (ctests letters io ko js ε f a)).cost +
      (SizedRun.storeReads (outCount io ko he f a) + ((List.finRange (outCount io ko he f a)).map fun j =>
        2 + (ko.items.map fun i => (ccompare letters io js f a
          ((csupported w letters io d (precision (widths f a) ε) (precision_pos (widths f a) he)
            (panelRoster ko (widths f a) he) (ctests letters io ko js ε f a)).val j) i).cost
            + 2).sum).sum)))) := by
  simp only [ctables, bind_cost, tick_cost, pure_cost, Nat.add_zero, SizedRun.answers_cost,
    measuredPanel_eq]
  have roster : (croster ko (fun i => (scales ko (csetup io.items.length letters io ko js f a).val i).2) he).cost =
      (croster ko (widths f a) he).cost := by
    apply congrArg (fun z : K → ℕ => (croster ko z he).cost)
    rw [csetup_val, scales_map]
  rw [csetup_widths, roster, csetup_val, scales_map]

end run
end ProductPanel
end ThresholdCounting
