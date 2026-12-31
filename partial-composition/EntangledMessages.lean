module

public import EntangledCalibration

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open scoped Matrix Classical
variable {X Y B : Type}

def basis (b : B) : Matrix Unit B ℂ := Matrix.of fun _ j => if j = b then 1 else 0

private def prepare (b : Bool) : Matrix (Unit × Bool) Unit ℂ :=
  Matrix.of fun i _ => if i.2 = b then 1 else 0

private lemma ready (b : Bool) : Gate (prepare b) := by
  unfold Gate
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  cases b <;> simp [prepare,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]

private lemma deliver (b : B) (d : Bool) : wire (prepare d * basis b) = basis (b,d) := by
  apply Matrix.ext
  rintro ⟨⟩ ⟨j,k⟩
  by_cases a : j = b <;> by_cases e : k = d <;>
    simp [wire,prepare,basis,Matrix.mul_apply,Prod.ext_iff,a,e]

private lemma answer [Fintype B] (b : B) (d : B → Bool) :
    observe d (basis b)ᵀ = if d b then 1 else 0 := by
  unfold observe
  rw [Finset.sum_eq_single b]
  · simp [basis]
  · intro j _ h
    simp [basis,h]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The initial product state is fixed. Alice prepares and sends one
    qubit per bit, and Bob keeps the accumulated word as a basis state. -/
theorem transmit (Y : Type) (c : ℕ) (send : X → Cube (Fin c)) :
    ∃ (B : Type) (_ : Fintype B) (enc : Cube (Fin c) → B) (dec : B → Cube (Fin c)),
      (∀ z, dec (enc z) = z) ∧
      Reach X Y (basis ()) c (fun x _ => basis (enc (send x))) := by
  induction c with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => (),fun _ _ => false,fun z => ?_,.start ?_⟩
    · funext i
      exact Fin.elim0 i
    · simp [mass_eq,basis]
  | succ c ih =>
    obtain ⟨B,inst,enc,dec,decode,h⟩ := ih (fun x => Fin.tail (send x))
    refine ⟨B × Bool,inferInstance,fun z => (enc (Fin.tail z),z 0),
      fun b => Fin.cons b.2 (dec b.1),?_,?_⟩
    · intro z
      change Fin.cons (z 0) (dec (enc (Fin.tail z))) = z
      rw [decode,Fin.cons_self_tail]
    · have e := (h.alice (fun x => prepare (send x 0)) (fun x => ready (send x 0))).toBob
      simpa only [deliver] using e

variable {I : Type} {f : Promise (Cube I)} {c : ℕ}

/-- A deterministic one-way protocol is a special case of this model.
    No shared entanglement is needed for the upper bound. -/
theorem send_input (h : OneWay f c) :
    ∃ q : Alice I (Fin 2) → Bob I (Fin 2) → ℝ, Implements c q ∧ Correct f q := by
  obtain ⟨send,decode,ok⟩ := h
  obtain ⟨B,inst,enc,dec,recover,r⟩ := transmit (Bob I (Fin 2)) c send
  refine ⟨fun x y => if decode (send x) y then 1 else 0,
    ⟨_,_,_,_,_,_,_,_,_,_,r,Or.inr ⟨fun y j => decode (dec j) y,?_⟩⟩,?_⟩
  · intro x y
    simp only [answer,recover]
  · intro x y b legal
    simp only [ok x y b legal]
    cases b <;> norm_num

def Separation (f : Promise (Cube I)) (d : ℝ) (n : ℕ) :=
  Cost f d ∧ ∃ q : Alice I (Fin 2) → Bob I (Fin 2) → ℝ, Implements n q ∧ Correct f q

lemma separation [Fintype I] {d : ℝ} (h : Calibrated f 2 d) :
    Separation f d (2*Fintype.card I) := ⟨cost h,send_input (one_way f).2⟩

end PartialComposition.Pattern.Entangled
