module

public import DenseHCJoin
public import DenseHCTriple

@[expose] public section

namespace DenseHC.Join
open Sum
variable {H U : Type} {G R : DGraph H} {f : V H U → V H U}

theorem exit_exists [Nonempty H] (hf : Tour (complete R G) f) :
    ∃ i t, f (old i) = high t := by
  by_contra! h
  have step : ∀ v, (∃ i, v = old i) → ∃ i, f v = old i := by
    rintro v ⟨i,rfl⟩
    have e := hf.1 (old i)
    rcases he : f (old i) with j|(s|t)
    · exact ⟨j,rfl⟩
    · rw [he] at e
      exact False.elim e
    · exact False.elim (h i t he)
  obtain ⟨i⟩ := ‹Nonempty H›
  obtain ⟨j,hj⟩ := hf.2 (fun v => ∃ k, v = old k) step (old i) ⟨i,rfl⟩ (high Pad.tip)
  cases hj

variable [Fintype H] [Fintype U]

/-- Every small-shore vertex points to the large shore. Just one place there
    is left over, and the old block must use it to exit. -/
theorem exit_unique (hf : Tour (complete R G) f) {i j : H} {t u : Big H U}
    (hi : f (old i) = high t) (hj : f (old j) = high u) : i = j := by
  have ex (s : Small H U) : ∃ v, f (low s) = high v := by
    have e := hf.1 (low s)
    rcases he : f (low s) with k|(b|v)
    · rw [he] at e; exact False.elim e
    · rw [he] at e; exact False.elim e
    · exact ⟨v,rfl⟩
  let p : Big H U → Big H U := Sum.elim (fun s => Classical.choose (ex s)) (fun _ => t)
  let src : Big H U → V H U := Sum.elim low (fun _ => old i)
  have hp (k : Big H U) : f (src k) = high (p k) := by
    rcases k with s|⟨⟩
    · exact Classical.choose_spec (ex s)
    · exact hi
  have inj : Function.Injective src := by
    rintro (s|⟨⟩) (v|⟨⟩) h
    · exact congrArg inl (inl.inj (inr.inj h))
    · cases h
    · cases h
    · rfl
  have bij : Function.Surjective p := Finite.injective_iff_surjective.mp fun a b h =>
    inj (hf.2.inj ((hp a).trans ((congrArg high h).trans (hp b).symm)))
  obtain ⟨k,hk⟩ := bij u
  have eq := hf.2.inj ((hp k).trans ((congrArg high hk).trans hj.symm))
  rcases k with s|⟨⟩
  · cases eq
  · exact inl.inj eq

def collapse : V H U → Pad.Added H := Sum.elim inl (fun _ => Pad.tip)

theorem extract [Nonempty H] (hr : Sym R) (hg : Sym G)
    (hc : Hamiltonian (complete (U := U) R G)) : HasPath G := by
  obtain ⟨g,hg'⟩ := hc
  obtain ⟨r,hrev,inv⟩ := reverse_tour (symm hr hg) hg'
  obtain ⟨a,t,ha⟩ := exit_exists hrev
  let p : Pad.Added H → Pad.Added H := Sum.elim (fun i => collapse (g (old i))) (fun _ => inl a)
  refine ⟨p,?_,?_⟩
  · rintro (i|⟨⟩)
    · have e := hg'.1 (old i)
      change hub G (inl i) (collapse (g (old i)))
      rcases he : g (old i) with j|v
      · rw [he] at e; exact e
      · exact trivial
    · exact trivial
  · intro P step i hi j
    have propagate : ∀ v, P (collapse v) → P (collapse (g v)) := by
      rintro (v|v) hv
      · exact step (inl v) hv
      · rcases he : g (inr v) with k|u
        · have h : r (old k) = inr v := by rw [← show g (inr v) = old k from he]; exact inv _
          rcases v with s|u
          · have hh := hrev.1 (old k)
            rw [h] at hh
            exact False.elim hh
          · have eq := exit_unique hrev ha h
            subst k
            exact step Pad.tip hv
        · exact hv
    have lift (v : Pad.Added H) : ∃ w : V H U, collapse w = v := by
      rcases v with u|⟨⟩
      · exact ⟨old u,rfl⟩
      · exact ⟨high Pad.tip,rfl⟩
    obtain ⟨w,rfl⟩ := lift i
    obtain ⟨z,rfl⟩ := lift j
    exact hg'.2 (fun v => P (collapse v)) propagate w hi z

end DenseHC.Join
