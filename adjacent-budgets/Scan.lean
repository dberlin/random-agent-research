module
public import External

@[expose] public section
namespace Adjacent.Scan
open Finset Filter Layout Protocol Product Adjacent.Uniform Hash Machine Portfolio
variable {s b c N m n r p g a : ℕ} {coins : ℕ → ℕ} {Ω : Type}

def indexOf (u : Mask p g a m n r) (d : ℕ) :=
  Compute.first (fun j => (d ≠ 0 ∨ j ≠ 0) ∧ (u.rows j).card ≤ n)

def read (d : ℕ) (A : Selector coins) (b : ℕ) : Solver b coins := fun N u =>
  if h : Active b N then
    let mask := splitMask (placement h) (A N u)
    let word := decode (mask.rows (indexOf mask d))
    (leftBatch word,rightBatch word)
  else (fun _ _ => false,fun _ _ => false)

theorem read_eq (d : ℕ) (A : Selector coins) (b : ℕ) : read d A b = Protocol.read d A b := by
  funext N u
  unfold read Protocol.read
  split_ifs
  · dsimp only [indexOf,readBatches,readIndex]
    simp only [Compute.first_eq]
    rfl
  rfl

/-- Physical insertion checks the q×t addresses, not all possible batches. -/
def overlay {q t : ℕ} (f : Fin q × Fin t → Fin N) (x : Word N) (z : Batch q t) : Word N :=
  fun i => if ∃ j, f j = i then decide (∃ j, f j = i ∧ z j.1 j.2 = true) else x i

theorem overlay_eq {q t : ℕ} (f : Fin q × Fin t → Fin N) (hf : Function.Injective f)
    (x : Word N) (z : Batch q t) : overlay f x z = setBits f x z := by
  funext i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    rw [setBits,hf.extend_apply,overlay,ite_eq_left (show ∃ a, f a = f j from ⟨j,rfl⟩)]
    simp [hf.eq_iff]
  rw [overlay,ite_eq_right h,setBits,Function.extend_apply' _ _ _ h]

def embedded (d : Fin 2) (A : Selector coins) (b N : ℕ) :
    Algorithm (Query (index b N)) (Witness (index b N)) (Samples coins N) ((index b N)^6) :=
  fun z u => if h : Active b N then
    chooseBatch d (read d.val A b) N (overlay (position h d) u.1 z,u.2)
  else fun _ _ => false

theorem embedded_eq (d : Fin 2) (A : Selector coins) (b N : ℕ) :
    embedded d A b N = embed d (Protocol.read d.val A b) N := by
  funext z u
  unfold embedded embed
  split_ifs with h
  · rw [read_eq,overlay_eq _ (position_inj h d)]
  rfl

/-- Fully applied success predicates have a supplied algorithm. The retained
minimum witnesses the same position as the extensional search. -/
def pick {k : ℕ} {W : Type} [Inhabited W] (P : Fin k → Prop) [DecidablePred P] (f : Fin k → W) :=
  if h : (univ.filter P).Nonempty then f ((univ.filter P).min' h) else default

theorem pick_eq {k : ℕ} {W : Type} [Inhabited W] (P : Fin k → Prop) [D : DecidablePred P]
    (f : Fin k → W) : pick P f = @pick k W _ P (fun _ => Classical.propDecidable _) f := by
  congr 1

def searchBatch {q T : ℕ} (d : Fin 2) (B : Algorithm (Query s) (Witness s) Ω q)
    (y : Query s) (u : Fin T → Tape (Query s) Ω q) :=
  letI := Compute.verify s d y
  let tr := fun i j => proposed id B y (u i) j
  pick (fun i => ∃ j, Compute.policy s d y (tr i j))
    (fun i => pick (fun j => Compute.policy s d y (tr i j)) (tr i))

theorem batch_eq {q T : ℕ} (d : Fin 2) (B : Algorithm (Query s) (Witness s) Ω q)
    (y : Query s) (u : Fin T → Tape (Query s) Ω q) :
    searchBatch d B y u = Product.search id (Compute.policy s d) B y u := by
  unfold searchBatch
  dsimp only
  rw [pick_eq]
  have eq (i : Fin T) := pick_eq (fun j => Compute.policy s d y (proposed id B y (u i) j))
    (proposed id B y (u i)) (D := fun j => Compute.verify s d y _)
  simp only [eq]
  rfl

def finder (d : Fin 2) (A : Selector coins) (b c N : ℕ) (y : Query (index b N))
    (u : Randomness coins b N c) := searchBatch d (embedded d A b N) y u

theorem finder_eq (d : Fin 2) (A : Selector coins) (b c N : ℕ) :
    finder d A b c N = Uniform.finder Compute.policy d A b c N := by
  funext y u
  rw [finder,batch_eq,embedded_eq]; rfl

def valid (p : Code s) (d : Fin 2) (y : Word s) (w : Witness s) :
    Decidable (validExternal Compute.accept (command universal p) d y w) := by
  unfold validExternal Compute.accept
  infer_instance

def answer (p : Code s) (d : Fin 2) (A : Query s → Ω → Witness s)
    (y : Word s) (t : Random s Ω) : Witness s :=
  letI := valid p d y
  letI : DecidablePred fun j => success universal Compute.accept p d A y (t j) :=
    fun _ => by unfold success; infer_instance
  pick (fun j => success universal Compute.accept p d A y (t j)) (fun j =>
    let r := t j
    tryLevel p A y r (Compute.first fun i =>
      validExternal Compute.accept (command universal p) d y (tryLevel p A y r i)))

theorem answer_eq (p : Code s) (d : Fin 2) (A : Query s → Ω → Witness s)
    (y : Word s) (t : Random s Ω) :
    answer p d A y t = solve universal Compute.accept p d A y t := by
  unfold answer
  dsimp only
  rw [pick_eq]
  simp only [Compute.first_eq]
  rfl

def decideAt (A : Selector coins) (b c N p n : ℕ) (y : List Bool)
    (t : External.TrialTape coins b c N) : Bool :=
  let s := index b N
  let w := answer (External.code s p n) 0 (finder 0 A b c N) (tag s y) t
  Compute.satCheck s (tag s y) (witnessParts s w).2

theorem decide_eq (A : Selector coins) (b c N p n : ℕ) (y : List Bool)
    (t : External.TrialTape coins b c N) :
    decideAt A b c N p n y t = External.decideAt A b c N p n y t := by
  simp only [decideAt,finder_eq,answer_eq,External.decideAt,External.decision]

#print axioms decide_eq
#print axioms answer_eq
#print axioms finder_eq
end Adjacent.Scan
