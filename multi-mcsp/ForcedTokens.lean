module

public import ForcedPaths

@[expose] public section
namespace Multi.Hard.Path
open Multi.BudgetPins Multi.QueryTail Multi.ParityEdges

variable {b : ℕ}

def fixed (a : Pins b) (i : ℕ) := if h : i < b then decide ((⟨i,h⟩ : Fin b) ∈ a.fixed) else false

def value (a : Pins b) (i : ℕ) := if h : i < b then a.word ⟨i,h⟩ else false

/-- Token 0/1 ends the OR with a constant. Every other token contains the
    coordinate and polarity of a literal. Duplicates and order are retained. -/
def literal (i : Fin b) (v : Bool) := 2*(i.val+1)+v.toNat

def tokens : Query b → List ℕ
  | .stop v => [v.toNat]
  | .lit i v q => literal i v :: tokens q

def packet : Option (Query b) → List ℕ
  | none => []
  | some q => tokens q

def coord (t : ℕ) := t/2-1

def selectStep (a : Pins b) (t r : ℕ) : ℕ :=
  if t < 2 then t else if fixed a (coord t) then
    if (value a (coord t)).toNat = t%2 then 1 else r else t

def select (a : Pins b) : List ℕ → ℕ
  | [] => 0
  | t :: ts => selectStep a t (select a ts)

theorem select_drop (a : Pins b) (l : List ℕ) (i : ℕ) :
    selectStep a (l[i]?.getD 0) (select a (l.drop (i+1))) = select a (l.drop i) := by
  by_cases hi : i < l.length
  · rw [List.drop_eq_getElem_cons hi,List.getElem?_eq_getElem hi,select]; rfl
  · rw [List.drop_eq_nil_of_le (le_of_not_gt hi),List.getElem?_eq_none (le_of_not_gt hi)]; rfl

theorem select_bound (a : Pins b) (l : List ℕ) (ok : ∀ t ∈ l, t ≤ 2*b+1) :
    select a l ≤ 2*b+1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
    have ht := ok t (List.mem_cons_self ..)
    have hr := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    rw [select,selectStep]
    split_ifs <;> omega

theorem packet_bound (q : Option (Query b)) : ∀ t ∈ packet q, t ≤ 2*b+1 := by
  cases q with
  | none => simp [packet]
  | some q =>
    change ∀ t ∈ tokens q, t ≤ _
    induction q with
    | stop v => simp [tokens]; have := Bool.toNat_le v; omega
    | lit i v q ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · unfold literal; have := Bool.toNat_le v; omega
      · exact ih _ h

/-- One selected literal can update at most one slot. The returned code 1
    also covers a true literal which had already been forced. -/
def newFixed (a : Pins b) (t i : ℕ) := if t/2 = i+1 then true else fixed a i

def newValue (a : Pins b) (t i : ℕ) := if t/2 = i+1 then decide (t%2 = 1) else value a i

theorem select_force (a : Pins b) (q : Query b) :
    let t := select a (tokens q)
    (forceQuery a q).2.toNat = min 1 t ∧
    ∀ i : Fin b, fixed (forceQuery a q).1 i = newFixed a t i ∧
      value (forceQuery a q).1 i = newValue a t i := by
  induction q with
  | stop v => cases v <;> simp [forceQuery,tokens,select,selectStep,newFixed,newValue]
  | lit j v q ih =>
    have := Bool.toNat_le v
    have lo : ¬ literal j v < 2 := by unfold literal; omega
    have co : coord (literal j v) = j.val := by unfold coord literal; omega
    have pol : literal j v % 2 = v.toNat := by unfold literal; omega
    have half : literal j v / 2 = j.val+1 := by unfold literal; omega
    simp only [tokens,select,selectStep,ite_eq_right lo,co,pol]
    by_cases assigned : j ∈ a.fixed
    · by_cases same : a.word j = v
      · simp [forceQuery,assigned,same,fixed,value,j.isLt,newFixed,newValue]
      · have ne : (a.word j).toNat ≠ v.toNat := by cases w : a.word j <;> cases v <;> simp_all
        simpa [forceQuery,assigned,same,fixed,value,j.isLt,ne] using ih
    · simp only [forceQuery,ite_eq_right assigned]
      have free : fixed a j.val = false := by simp [fixed,assigned]
      rw [free,ite_eq_right (by decide : ¬false = true)]
      refine ⟨(min_eq_left (by omega : 1 ≤ literal j v)).symm,?_⟩
      intro i
      by_cases hij : i = j
      · subst i
        cases v <;> simp [newFixed,newValue,fixed,value,half,pol]
      · have ne : j.val ≠ i.val := fun e => hij (Fin.ext e.symm)
        simp [newFixed,newValue,fixed,value,half,ne,hij]

end Multi.Hard.Path
