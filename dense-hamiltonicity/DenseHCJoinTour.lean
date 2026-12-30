module

public import DenseHCJoinCut
public import DenseHCSpine

@[expose] public section

namespace DenseHC.Join
open Sum
variable {H U : Type} [Fintype H] [Fintype U] [Nonempty H] [Nonempty U]

/-- The two spare large-shore vertices attach to arbitrary path endpoints. -/
theorem extend {G : DGraph H} (R : DGraph H) (h : HasPath G) :
    Hamiltonian (complete (U := U) R G) := by
  classical
  obtain ⟨p,hp⟩ := h
  obtain ⟨a,ha⟩ : ∃ a, p Pad.tip = inl a := by
    have e := hp.1 Pad.tip
    rcases he : p Pad.tip with i|u
    · exact ⟨i,rfl⟩
    · rw [he] at e; exact False.elim e
  obtain ⟨u⟩ := ‹Nonempty U›
  let s : Small H U := inr u
  obtain ⟨next,cycle,_⟩ := spine (S := Small H U) (by
    rw [Fintype.card_sum]
    have h₁ := Fintype.card_pos (α := H)
    have h₂ := Fintype.card_pos (α := U)
    omega)
  let lift : Pad.Added H → V H U := Sum.elim old (fun _ => high Pad.tip)
  let g : V H U → V H U := Sum.elim (fun i => lift (p (inl i)))
    (Sum.elim (fun i => high (inl (next i))) (Sum.elim
      (fun i => if i = s then old a else low i) (fun _ => low s)))
  have endeq : g (high (inl s)) = old a := ite_eq_left rfl
  have cont (i : Small H U) (hi : i ≠ s) : g (high (inl i)) = low i := ite_eq_right hi
  refine ⟨g,?_,?_⟩
  · rintro (i|(i|(i|⟨⟩)))
    · have e := hp.1 (inl i)
      change complete R G (old i) (lift (p (inl i)))
      rcases he : p (inl i) with j|k
      · rw [he] at e; exact e
      · exact id
    · exact trivial
    · by_cases hi : i = s
      · subst i
        rw [endeq]
        exact id
      · rw [cont i hi]
        exact trivial
    · exact trivial
  · intro P step i hi j
    have fromHigh (k : Small H U) (hk : P (high (inl k))) : P (old a) := by
      by_contra hn
      have close (l : Small H U) (hl : P (high (inl l))) : P (high (inl (next l))) := by
        by_cases he : l = s
        · subst l
          exact False.elim (hn (endeq ▸ step _ hl))
        · have temp := step _ hl
          rw [cont l he] at temp
          exact step _ temp
      have last := cycle (fun l => P (high (inl l))) close k hk s
      exact hn (endeq ▸ step _ last)
    have oldstep : ∀ v, P (lift v) → P (lift (p v)) := by
      rintro (v|⟨⟩) hv
      · exact step _ hv
      · rw [show p (inr ()) = inl a from ha]
        exact fromHigh (next s) (step _ (step _ hv))
    have start : ∃ v, P (lift v) := by
      rcases i with v|(k|(k|⟨⟩))
      · exact ⟨inl v,hi⟩
      · exact ⟨inl a,fromHigh (next k) (step _ hi)⟩
      · exact ⟨inl a,fromHigh k hi⟩
      · exact ⟨Pad.tip,hi⟩
    obtain ⟨v,hv⟩ := start
    have all := hp.2 (fun w => P (lift w)) oldstep v hv
    have first : P (low s) := step _ (all Pad.tip)
    have lowstep (l : Small H U) (hl : P (low l)) : P (low (next l)) := by
      by_cases eq : next l = s
      · rwa [eq]
      · rw [← cont _ eq]
        exact step _ (step _ hl)
    have lows := cycle (fun l => P (low l)) lowstep s first
    rcases j with w|(k|(k|⟨⟩))
    · exact all (inl w)
    · exact lows k
    · obtain ⟨l,rfl⟩ := cycle.surj k
      exact step _ (lows l)
    · exact all Pad.tip

theorem tour_iff {G R : DGraph H} (hr : Sym R) (hg : Sym G) :
    Hamiltonian (complete (U := U) R G) ↔ HasPath G :=
  ⟨extract hr hg,extend R⟩

end DenseHC.Join
