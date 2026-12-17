module

public import FiniteGame

@[expose] public section

namespace Separate
open Finset
noncomputable section
variable {V S : Type} [Fintype V] [Fintype S]

private def triple (p : Law V) (f : V → V → V → ℝ) :=
  p.avg fun x => p.avg fun y => p.avg (f x y)

private theorem rotate (p : Law V) (f : V → V → V → ℝ) :
    triple p (fun x y z => f y z x) = triple p f := by
  unfold triple
  rw [p.swap p (fun x y => p.avg fun z => f y z x)]
  exact congrArg p.avg (funext fun y => p.swap p fun x z => f y z x)

private theorem cycle (p : Law V) (f : V → V → V → ℝ)
    (h : ∀ x y z, 1 ≤ f x y z + f y z x + f z x y) : 1 ≤ 3 * triple p f := by
  have H := p.mono (f := fun _ => 1) (g := fun x => p.avg fun y => p.avg fun z =>
      f x y z + f y z x + f z x y) (fun x => (p.const 1).symm.le.trans
        (p.mono fun y => (p.const 1).symm.le.trans (p.mono (h x y))))
  simp only [Law.add, Law.const] at H
  change 1 ≤ triple p f + triple p (fun x y z => f y z x) + triple p (fun x y z => f z x y) at H
  rw [rotate p (fun x y z => f y z x), rotate p f] at H
  linarith

/-- Each pack is a lottery on records. `cost x y` pays for the queries of x
meeting a change by y; the packs make this rare even for an arbitrary fixed x. -/
theorem obstruction [Nonempty S] (pack : S → Law V) (win cost : V → V → ℝ)
    (lo : ∀ x y, 0 ≤ win x y) (pair : ∀ x y, win x y + win y x ≤ 1)
    (thin : ∀ s x, (pack s).avg (cost x) ≤ 1/100)
    (three : ∀ x y z, 1 ≤
      (win x y * win x z + cost x y + cost y x) +
      (win y z * win y x + cost y z + cost z y) +
      (win z x * win z y + cost z x + cost x z))
    (reply : ∀ x, ∃ s, ∀ z, win x z ≤ (pack s).avg (fun y =>
      win y z + cost y z + cost z y)) : False := by
  let u (s t : S) := (pack s).avg fun x => (pack t).avg (win x)
  have up (s t : S) : u s t + u t s ≤ 1 := by
    unfold u
    rw [(pack t).swap (pack s) win, ← Law.add]
    apply le_trans _ ((pack s).const 1).le
    apply Law.mono; intro x
    rw [← Law.add]
    exact ((pack t).mono (pair x)).trans_eq ((pack t).const 1)
  obtain ⟨a, ha⟩ := minimax u up
  let p := Law.mix pack a
  have cheap (x : V) : p.avg (cost x) ≤ 1/100 :=
    (Law.mixed pack a _).le.trans ((a.mono (fun s => thin s x)).trans_eq (a.const _))
  let score (x : V) := p.avg (win x)
  have capped (s : S) : (pack s).avg score ≤ 1/2 := by
    have e : score = fun x => a.avg fun t => (pack t).avg (win x) :=
      funext fun x => Law.mixed pack a (win x)
    rw [e, (pack s).swap a (fun x t => (pack t).avg (win x))]
    exact ha s
  have mean : p.avg score ≤ 1/2 := (Law.mixed pack a _).le.trans
    ((a.mono capped).trans_eq (a.const _))
  have upper (x : V) : score x ≤ 52/100 := by
    obtain ⟨s, hs⟩ := reply x
    have h := p.mono hs
    rw [p.swap (pack s) (fun z y => win y z + cost y z + cost z y)] at h
    simp only [Law.add] at h
    rw [(pack s).swap p (fun y z => cost z y)] at h
    have h₁ := ((pack s).mono cheap).trans_eq ((pack s).const _)
    have h₂ := (p.mono (thin s)).trans_eq (p.const _)
    unfold score at *
    linarith [capped s]
  have sq : p.avg (fun x => score x * score x) ≤ 26/100 := by
    have h := p.mono fun x => mul_le_mul_of_nonneg_right (upper x)
      (show 0 ≤ score x from (p.const 0).symm.le.trans (p.mono (lo x)))
    rw [Law.scale] at h
    linarith
  have h := cycle p (fun x y z => win x y * win x z + cost x y + cost y x) three
  unfold triple at h
  simp only [Law.add, Law.const, Law.scale] at h
  have e (x : V) : p.avg (fun y => win x y * p.avg (win x)) = score x * score x := by
    simp only [score, mul_comm (win x _), Law.scale]
  simp only [e] at h
  rw [p.swap p (fun x y => cost y x)] at h
  have c := (p.mono cheap).trans_eq (p.const _)
  linarith

#print axioms obstruction
end
end Separate
