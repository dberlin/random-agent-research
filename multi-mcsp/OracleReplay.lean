module

public import Synthesis

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Finset Classical

variable {A D E : Type} {a p k : ℕ} {F : Table D} {G : Table E} {W : Finset (Table A)}

/-- Each argument, including the guard, must be an actual available wire.
    The two row functions merely describe their values on the scalar input. -/
def Call (W : Finset (Table A)) (F : Table D) (f : Table A) : Prop :=
  ∃ (guardBit : Bool → Finset A → Bool) (row : Bool → Finset A → Finset D),
    Has W (fun b X => guardBit b X = true) ∧ (∀ j, Has W (fun b X => j ∈ row b X)) ∧
    f = fun b X => F (guardBit b X) (row b X)

/-- Straight-line generator on a fixed graph. The two oracle types allow
    the unmasked and masked edge OR to occur in any order. All earlier
    results are retained, so a call may depend on all previous answers. -/
inductive Uses (F : Table D) (G : Table E) : ℕ → ℕ → Finset (Table A) → Prop where
  | start : Uses F G 0 0 ∅
  | gate {a p W f} : Uses F G a p W → Step W f → Uses F G (a+1) p (insert f W)
  | probe {a p W f} : Uses F G a p W → (Call W F f ∨ Call W G f) →
      Uses F G a (p+1) (insert f W)

private def Kept (W : Finset (Table A)) (l : List (Table A)) :=
  ∀ g, Has W g → Has l.toFinset g

private theorem keep_insert {l r : List (Table A)} {f : Table A} (old : Kept W l)
    (sub : l.toFinset ⊆ r.toFinset) (fresh : Has r.toFinset f) : Kept (insert f W) r := by
  rintro g (free|mem)
  · exact .inl free
  rcases mem_insert.mp mem with rfl|h
  · exact fresh
  exact (old g (.inr h)).mono sub

private theorem replay {l : List (Table A)} {f : Table A} (hl : Program l) (old : Kept W l)
    (call : Call W F f) (cost : Fits {F} k) :
    ∃ r, Program r ∧ r.length ≤ k+l.length ∧ Kept (insert f W) r := by
  obtain ⟨σ,τ,hg,hi,rfl⟩ := call
  let lift := fun q : Table D => fun b X => q (σ b X) (τ b X)
  have move {q : List (Table D)} {g : Table D} (h : Has q.toFinset g) :
      Has (q.map lift ++ l).toFinset (lift g) := by
    rcases h with (rfl | ⟨j,rfl⟩) | mem
    · exact (old _ hg).mono (by simp)
    · have eq : lift (mono {j}) = (fun b X => j ∈ τ b X) := by funext b X; simp [lift,mono]
      rw [eq]
      exact (old _ (hi j)).mono (by simp)
    · exact .inr (List.mem_toFinset.mpr (List.mem_append_left _
        (List.mem_map.mpr ⟨g,List.mem_toFinset.mp mem,rfl⟩)))
  obtain ⟨q,hq,size,wire⟩ := cost
  refine ⟨q.map lift ++ l,?_,by simp; omega,
    keep_insert old (by simp) (move (wire F (mem_singleton_self _)))⟩
  clear size wire
  induction hq with
  | nil => exact hl
  | cons _ step ih =>
    apply Program.cons ih
    cases step with
    | conj x y => exact .conj (move x) (move y)
    | disj x y => exact .disj (move x) (move y)
    | inv x => exact .inv (move x)

private theorem expand (h : Uses F G a p W) (plain : Fits {F} k) (masked : Fits {G} k) :
    ∃ l, Program l ∧ l.length ≤ a+p*k ∧ Kept W l := by
  induction h with
  | start => exact ⟨[],.nil,by simp,fun _ h => h⟩
  | @gate a p W f _ step ih =>
    obtain ⟨l,hl,size,old⟩ := ih
    have pay : Step l.toFinset f := by
      cases step with
      | conj x y => exact .conj (old _ x) (old _ y)
      | disj x y => exact .disj (old _ x) (old _ y)
      | inv x => exact .inv (old _ x)
    exact ⟨f :: l,.cons hl pay,by rw [List.length_cons]; omega,
      keep_insert old (by simp) (.inr (by simp))⟩
  | @probe a p W f _ call ih =>
    obtain ⟨l,hl,size,old⟩ := ih
    obtain ⟨r,hr,nr,keep⟩ := call.elim (fun q => replay hl old q plain)
      (fun q => replay hl old q masked)
    exact ⟨r,hr,by rw [Nat.succ_mul]; omega,keep⟩

/-- No expansion of the ordinary gates supplying arguments, even when the
    same query result or the same argument wire has many later users. -/
theorem substitute (h : Uses F G a p W) (plain : Fits {F} k) (masked : Fits {G} k)
    {f : Table A} (out : Has W f) : Fits {f} (a+p*k) := by
  obtain ⟨l,hl,size,kept⟩ := expand h plain masked
  refine ⟨l,hl,size,fun g hg => ?_⟩
  rw [mem_singleton.mp hg]
  exact kept f out

end Multi.OracleReplay
