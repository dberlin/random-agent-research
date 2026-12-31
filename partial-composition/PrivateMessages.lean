module

public import PrivateCalibration

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Private

/-- Compile a whole one-way message to single-bit moves. Bob recovers the
    original word from the transcript and answers locally. -/
theorem transmit {X Y : Type} (c : ℕ) (send : X → Cube (Fin c)) (decode : Cube (Fin c) → Y → Bool) :
    ∃ P : Protocol X Y c, ∀ x y, P.run x y = decode (send x) y := by
  induction c with
  | zero =>
    refine ⟨.right (decode (fun _ => false)),fun x y => ?_⟩
    exact congrArg (fun z => decode z y) (Subsingleton.elim _ (send x))
  | succ c ih =>
    let rest := fun x => Fin.tail (send x)
    let next := fun b (z : Cube (Fin c)) => decode (Fin.cons b z)
    obtain ⟨l,hl⟩ := ih rest (next true)
    obtain ⟨r,hr⟩ := ih rest (next false)
    refine ⟨.askLeft (fun x => send x 0) l r,fun x y => ?_⟩
    have full : next (send x 0) (rest x) y = decode (send x) y := by
      unfold next rest
      rw [Fin.cons_self_tail]
    rw [Protocol.run,hl,hr]
    cases h : send x 0 <;> rw [h] at full <;> exact full

variable {I : Type} {f : Promise (Cube I)} {c : ℕ}

def certain : Coins Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩

/-- A deterministic special case of the private-tape model, with no
    additional communication for the local output bit. -/
theorem send_input (h : OneWay f c) :
    ∃ P : Protocol (Alice I (Fin 2) × Unit) (Bob I (Fin 2) × Unit) c,
      Solves certain certain P f := by
  obtain ⟨send,decode,ok⟩ := h
  obtain ⟨P,run⟩ := transmit c (fun x : Alice I (Fin 2) × Unit => send x.1)
    (fun z (y : Bob I (Fin 2) × Unit) => decode z y.1)
  refine ⟨P,?_⟩
  intro x y b legal
  have e : accept certain certain P x y = if b then 1 else 0 := by
    simp only [accept,Coins.mean,Fintype.sum_unique,run,ok x y b legal,certain,one_mul]
  rw [e]
  cases b <;> norm_num

def Separation (f : Promise (Cube I)) (L : ℝ) (n : ℕ) :=
  Cost f L ∧ ∃ P : Protocol (Alice I (Fin 2) × Unit) (Bob I (Fin 2) × Unit) n,
    Solves certain certain P f

lemma separation [Fintype I] {L : ℝ} (h : Calibrated f 1 L) :
    Separation f L (2 * Fintype.card I) := ⟨private_cost h,send_input (one_way f).2⟩

end PartialComposition.Pattern.Private
