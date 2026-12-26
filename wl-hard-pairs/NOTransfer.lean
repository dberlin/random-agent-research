module
public import Defs
public import TransferGraph

/-!
# NO Direction of the WL Bounded-Degree Graph Transfer

This file proves the NO direction of the transfer theorem: if Duplicator wins the
colored bijective `m`-pebble game on `(G₀, G₁)` (for any finite horizon `n` or for
all finite horizons), then Duplicator wins the uncolored bijective `m`-pebble game
on `(transferGraph G₀ L P hL hP, transferGraph G₁ L P hL hP)`.

Main exported items:
1. `Simulates`: simulation invariant relating an uncolored transfer pebble position
   to a colored original pebble position.
2. `isPartialIsoUncolored_of_simulates`: `Simulates` preserves partial isomorphisms.
3. `no_transfer_N`: finite-horizon NO transfer from any simulating pair of positions.
4. `no_transfer_empty_N` and `no_transfer`: finite- and infinite-horizon NO transfer
   from the empty pebble configuration.
-/

@[expose] public section

namespace WlTransfer

section NOTransfer

variable {S : ColoredMatrixSchema} {L P : ℕ}

/-- Simulation invariant relating an uncolored pebble configuration `tpos` on
`TransferVertex S L P` to a colored pebble configuration `opos` on `OrigVertex S`. -/
def Simulates {m : ℕ}
    (tpos : Fin m → Option (TransferVertex S L P × TransferVertex S L P))
    (opos : Fin m → Option (OrigVertex S × OrigVertex S)) : Prop :=
  ∀ (s : Fin m) (x x' : TransferVertex S L P),
    tpos s = some (x, x') →
      role x = role x' ∧
      (∀ vx, owner x = some vx → ∃ vx', owner x' = some vx' ∧ opos s = some (vx, vx')) ∧
      (owner x = none → owner x' = none)

lemma Simulates.empty (m : ℕ) :
    Simulates (S := S) (L := L) (P := P) (emptyPos m) (emptyPos m) := by
  intro s x x' h
  simp [emptyPos] at h

/-- If `tpos` simulates `opos` and `opos` is a colored partial isomorphism between
`G₀` and `G₁`, then `tpos` is an uncolored partial isomorphism between their
transfer graphs. -/
lemma isPartialIsoUncolored_of_simulates
    (G₀ G₁ : ColoredMatrixGraph S) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    {m : ℕ}
    {tpos : Fin m → Option (TransferVertex S L P × TransferVertex S L P)}
    {opos : Fin m → Option (OrigVertex S × OrigVertex S)}
    (hsim : Simulates tpos opos)
    (hiso : IsPartialIso G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color opos) :
    IsPartialIsoUncolored (transferGraph G₀ L P hL hP) (transferGraph G₁ L P hL hP) tpos := by
  intro a b x y x' y' ha hb
  obtain ⟨hrx, hox_some, hox_none⟩ := hsim a x x' ha
  obtain ⟨hry, hoy_some, hoy_none⟩ := hsim b y y' hb
  have ho : owner x = owner y ↔ owner x' = owner y' := by
    cases hx : owner x with
    | none =>
        cases hy : owner y with
        | none =>
            simp [hox_none hx, hoy_none hy]
        | some vy =>
            obtain ⟨vy', hoy', _⟩ := hoy_some vy hy
            simp [hox_none hx, hoy']
    | some vx =>
        cases hy : owner y with
        | none =>
            obtain ⟨vx', hox', _⟩ := hox_some vx hx
            simp [hox', hoy_none hy]
        | some vy =>
            obtain ⟨vx', hox', hopa⟩ := hox_some vx hx
            obtain ⟨vy', hoy', hopb⟩ := hoy_some vy hy
            have hveq := (hiso a b vx vy vx' vy' hopa hopb).1
            simp [hox', hoy', hveq]
  refine ⟨?_, ?_, rfl⟩
  · constructor
    · intro hxy
      exact eq_of_role_eq_of_owner_eq
        (hrx.symm.trans ((congrArg role hxy).trans hry))
        (ho.mp (congrArg owner hxy))
    · intro hx'y'
      exact eq_of_role_eq_of_owner_eq
        (hrx.trans ((congrArg role hx'y').trans hry.symm))
        (ho.mpr (congrArg owner hx'y'))
  · apply adj_iff_of_role_eq G₀ G₁ hL hP hrx hry ho
    intro vx vy vx' vy' hx hy hx' hy'
    obtain ⟨vx'', hox'', hopa⟩ := hox_some vx hx
    obtain ⟨vy'', hoy'', hopb⟩ := hoy_some vy hy
    rw [hx'] at hox''
    rw [hy'] at hoy''
    cases hox''
    cases hoy''
    exact (hiso a b vx vy vx' vy' hopa hopb).2.1

/-- Finite-horizon NO transfer: a Duplicator winning strategy in the `n`-round colored
bijective `m`-pebble game on `(G₀, G₁)` lifts to a Duplicator winning strategy in the
`n`-round uncolored bijective `m`-pebble game on `(transferGraph G₀, transferGraph G₁)`. -/
theorem no_transfer_N
    (G₀ G₁ : ColoredMatrixGraph S) (L P : ℕ)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) {m : ℕ} :
    ∀ {n : ℕ}
      {tpos : Fin m → Option (TransferVertex S L P × TransferVertex S L P)}
      {opos : Fin m → Option (OrigVertex S × OrigVertex S)},
      Simulates tpos opos →
      DuplicatorWinsN G₀.toSimpleGraph G₁.toSimpleGraph
        OrigVertex.color OrigVertex.color m n opos →
      DuplicatorWinsNUncolored (transferGraph G₀ L P hL hP)
        (transferGraph G₁ L P hL hP) m n tpos
  | 0, _, _, hsim, hwin =>
      isPartialIsoUncolored_of_simulates G₀ G₁ hL hP hsim hwin
  | n + 1, tpos, opos, hsim, ⟨hiso, hstep⟩ => by
      refine ⟨isPartialIsoUncolored_of_simulates G₀ G₁ hL hP hsim hiso, fun s => ?_⟩
      obtain ⟨f, hf⟩ := hstep s
      have hfcol : ∀ v : OrigVertex S, (f v).color = v.color := by
        intro v
        have hiso' := (hf v).isPartialIso
        have hcol := (hiso' s s v v (f v) (f v) (by simp) (by simp)).2.2
        exact hcol.symm
      refine ⟨liftPerm f hfcol, fun x => ?_⟩
      cases hx : owner x with
      | none =>
          let i₀ : S.BitClass := Nonempty.some S.bitNonempty
          let v₀ : OrigVertex S := .bit i₀ ⟨0, S.bitSize_pos i₀⟩
          refine no_transfer_N G₀ G₁ L P hL hP (n := n) ?_ (hf v₀)
          intro s' y y' hy
          by_cases hs : s' = s
          · subst hs
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hy
            rcases hy with ⟨rfl, rfl⟩
            refine ⟨(role_liftPerm f hfcol x).symm, ?_, ?_⟩
            · intro vx hvx
              rw [hx] at hvx
              cases hvx
            · intro _
              rw [owner_liftPerm, hx]
              rfl
          · simp only [Function.update_of_ne hs] at hy
            obtain ⟨hry, hoy_some, hoy_none⟩ := hsim s' y y' hy
            refine ⟨hry, ?_, hoy_none⟩
            intro vy hvy
            obtain ⟨vy', hoy', hopy⟩ := hoy_some vy hvy
            exact ⟨vy', hoy', by simp [Function.update_of_ne hs, hopy]⟩
      | some vx =>
          refine no_transfer_N G₀ G₁ L P hL hP (n := n) ?_ (hf vx)
          intro s' y y' hy
          by_cases hs : s' = s
          · subst hs
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hy
            rcases hy with ⟨rfl, rfl⟩
            refine ⟨(role_liftPerm f hfcol x).symm, ?_, ?_⟩
            · intro vx' hvx'
              rw [hx] at hvx'
              cases hvx'
              refine ⟨f vx, ?_, by simp⟩
              rw [owner_liftPerm, hx]
              rfl
            · intro hnone
              rw [hx] at hnone
              cases hnone
          · simp only [Function.update_of_ne hs] at hy
            obtain ⟨hry, hoy_some, hoy_none⟩ := hsim s' y y' hy
            refine ⟨hry, ?_, hoy_none⟩
            intro vy hvy
            obtain ⟨vy', hoy', hopy⟩ := hoy_some vy hvy
            exact ⟨vy', hoy', by simp [Function.update_of_ne hs, hopy]⟩

/-- Finite-horizon NO transfer starting from the empty pebble configuration. -/
theorem no_transfer_empty_N
    (G₀ G₁ : ColoredMatrixGraph S) (L P : ℕ)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (m n : ℕ)
    (h : DuplicatorWinsN G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color m n (emptyPos m)) :
    DuplicatorWinsNUncolored (transferGraph G₀ L P hL hP)
      (transferGraph G₁ L P hL hP) m n (emptyPos m) :=
  no_transfer_N G₀ G₁ L P hL hP (Simulates.empty m) h

/-- Infinite-horizon NO transfer starting from the empty pebble configuration. -/
theorem no_transfer
    (G₀ G₁ : ColoredMatrixGraph S) (L P : ℕ)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (m : ℕ)
    (h : DuplicatorWins G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color m (emptyPos m)) :
    DuplicatorWinsUncolored (transferGraph G₀ L P hL hP)
      (transferGraph G₁ L P hL hP) m (emptyPos m) :=
  fun n => no_transfer_empty_N G₀ G₁ L P hL hP m n (h n)

end NOTransfer

end WlTransfer
