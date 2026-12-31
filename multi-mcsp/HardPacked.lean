module

public import HardCells
public import HardSimulation

@[expose] public section
noncomputable section
namespace Multi.Hard
open Multi.TM

variable {X Q A : Type} [Fintype Q] [Fintype A] {m n : X → ℕ} {Γ : X → Store}
  {x : X → List Bool} {c : X → OneTape.Cfg Q A}

/-- Two scalar slots, then the simulated finite tape. -/
def slots (n : ℕ) (c : OneTape.Cfg Q A) : List ℕ :=
  c.pos :: code c.q :: (List.range n).map (fun i => code (c.tape i))

def Packed (m : X → ℕ) (Γ : X → Store) (n : X → ℕ) (c : X → OneTape.Cfg Q A) :=
  C m Γ (fun y => pack (slots (n y) (c y)))

theorem slots_size (n : ℕ) (c : OneTape.Cfg Q A) (hp : c.pos ≤ n) :
    (pack (slots n c)).length ≤ (n+2) * (n+Fintype.card Q+Fintype.card A+1) := by
  refine (pack_bound _ (n+Fintype.card Q+Fintype.card A) ?_).trans ?_
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    rcases List.mem_cons.mp hi with rfl|hi
    · have : code c.q < Fintype.card Q := (Fintype.equivFin Q c.q).isLt
      omega
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    have : code (c.tape j) < Fintype.card A := (Fintype.equivFin A (c.tape j)).isLt
    omega
  · simp [slots]

theorem Packed.position (h : Packed m Γ n c) : U m Γ (fun y => (c y).pos) :=
  C.unpack (l := fun y => slots (n y) (c y)) h (U.const 0)

theorem Packed.state (h : Packed m Γ n c) : U m Γ (fun y => code (c y).q) :=
  C.unpack (l := fun y => slots (n y) (c y)) h (U.const 1)

theorem Packed.cell (h : Packed m Γ n c) {i : X → ℕ} (idx : U m Γ i) (room : ∀ y, i y < n y) :
    U m Γ (fun y => code ((c y).tape (i y))) := by
  refine (C.unpack (l := fun y => slots (n y) (c y)) h (idx.op (U.const 2) .add)).congr ?_
  intro y
  change (slots (n y) (c y))[i y + 2]?.getD 0 = _
  change ((List.range (n y)).map (fun j => code ((c y).tape j)))[i y]?.getD 0 = _
  simp only [List.getElem?_eq_getElem (show i y <
    ((List.range (n y)).map (fun j => code ((c y).tape j))).length by simpa using room y),
    List.getElem_map,List.getElem_range,Option.getD_some]

theorem initial_packed (M : OneTape Q A) (hx : C m Γ x) (hn : U m Γ n) :
    Packed m Γ n (fun y => M.initial (x y)) := by
  have init := tabulate hn (fun y i => code ((M.initial (x y)).tape i)) (Fintype.card A)
    (fun _ _ _ => (Fintype.equivFin A _).isLt.le) (by
      intro Y d Δ r i _ lift idx
      have tail := (lift hx).drop idx
      refine (tail.cond none (U.const (code M.blank)).bits
        (tail.cond (some true) (U.const (code (M.bit true))).bits
          (U.const (code (M.bit false))).bits)).congr ?_
      intro y
      simp only [List.head?_drop,OneTape.initial]
      cases (x (r y))[i y]? with
      | none => rfl
      | some b => cases b <;> rfl)
  exact (init.pack_cons (U.const (code M.start))).pack_cons (U.const 0)

theorem next_packed (M : OneTape Q A) (h : Packed m Γ n c) (hn : U m Γ n)
    (room : ∀ y, (c y).pos < n y) : Packed m Γ n (fun y => M.step (c y) false) := by
  have sym := h.cell h.position room
  have state : U m Γ (fun y => code (M.step (c y) false).q) :=
    (finitePair h.state sym (fun q a => code (M.move q a false).1)).congr
      fun y => by simp only [step_view]
  have write := finitePair h.state sym (fun q a => code (M.move q a false).2.1)
  have move := finitePair h.state sym (fun q a => (M.move q a false).2.2.val)
  have pos : U m Γ (fun y => (M.step (c y) false).pos) := by
    refine (chooseNat move (U.const 0) (h.position.op (U.const 1) .sub)
      (chooseNat move (U.const 1) h.position (h.position.op (U.const 1) .add))).congr ?_
    intro y
    simp only [step_view,Exec.Op.apply,Fin.ext_iff,Fin.val_zero,Fin.val_one]
  have cells := tabulate hn (fun y i => code ((M.step (c y) false).tape i)) (Fintype.card A)
    (fun _ _ _ => (Fintype.equivFin A _).isLt.le) (by
      intro Y d Δ r i room' lift idx
      have pulled : Packed d Δ (fun y => n (r y)) (fun y => c (r y)) := lift h
      refine (chooseNat idx (lift.word h.position) (lift.word write) (pulled.cell idx room')).congr ?_
      intro y
      simp only [step_view]
      split <;> rfl)
  exact (cells.pack_cons state).pack_cons pos

end Multi.Hard
