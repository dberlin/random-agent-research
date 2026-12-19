module

public import Neighbors
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
open Neighbors Neighbors.Var Classical
namespace Wire

def On (v : State) (l : Lit) := v l.1 = l.2
@[simp] theorem inv (v : State) (l : Lit) : On v (flip l) ↔ ¬ On v l := by
  simp [On, Neighbors.flip, Bool.eq_not_iff]

@[simp] theorem ins (v : State) (l : Lit) (C : Clause) : Holds v (insert l C) ↔ On v l ∨ Holds v C := by
  simp [Holds,On]
@[simp] theorem unit (v : State) (l : Lit) : Holds v {l} ↔ On v l := by simp [Holds,On]
@[simp] theorem union (v : State) (P Q : Pool) : Models v (P ∪ Q) ↔ Models v P ∧ Models v Q := by
  simp [Models, or_imp, forall_and]
@[simp] theorem add (v : State) (C : Clause) (P : Pool) : Models v (insert C P) ↔ Holds v C ∧ Models v P := by
  simp [Models]

def Gate (o : Lit) (D : Clause) : Pool := insert (insert (flip o) D) (D.image fun l => {o, flip l})

theorem gate_iff (v : State) (o : Lit) (D : Clause) : Models v (Gate o D) ↔ (On v o ↔ Holds v D) := by
  simp only [Gate,add,ins,inv]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨fun ho => ha.resolve_left (not_not.mpr ho), ?_⟩
    rintro ⟨l,hl,h⟩
    have hx : Holds v {o,flip l} := hb _ (Finset.mem_image_of_mem _ hl)
    exact (ins _ _ _ |>.mp hx).resolve_right (by rw [unit,inv]; exact not_not.mpr h)
  · intro he
    refine ⟨or_iff_not_imp_left.mpr (fun h => he.mp (not_not.mp h)), ?_⟩
    intro C hc
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hc
    simp only [ins,unit,inv]
    exact or_iff_not_imp_right.mpr fun h => he.mpr ⟨l,hl,not_not.mp h⟩

/-- Realize either no true literal of C, or exactly a prescribed one. -/
def Probe (P : Pool) (C : Clause) := ∀ r : Lit → Prop, (∀ l k, r l → r k → l = k) →
    ∃ v, (∀ K ∈ P, K ≠ C → Holds v K) ∧ ∀ l ∈ C, On v l ↔ r l

/-- It suffices to realize the zero row and each singleton row with either output bit,
    while satisfying all definitions outside the gate. -/
theorem gate_probe {P : Pool} {o : Lit} {D : Clause}
    (realize : ∀ (p : Lit → Prop), (∀ l k, p l → p k → l = k) → ∀ b : Prop,
      ∃ v, Models v P ∧ (On v o ↔ b) ∧ ∀ l ∈ D, On v l ↔ p l)
    (C : Clause) (hc : C ∈ Gate o D) : Probe (Gate o D ∪ P) C := by
  intro r hr
  rcases Finset.mem_insert.mp hc with rfl|hc
  · obtain ⟨v,hp,ho,hd⟩ := realize r hr (¬ r (flip o))
    refine ⟨v,?_,?_⟩
    · intro K hk ne
      rcases Finset.mem_union.mp hk with h|h
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp h).resolve_left ne)
        simp only [ins,unit,inv,ho,hd l hl]
        by_cases h1 : r (flip o)
        · right; intro h2
          have e := hr _ _ h1 h2
          have : flip o ∈ D := e.symm ▸ hl
          have clash := realize (fun _ => False) (by simp) False
          obtain ⟨u,_,hu,hd'⟩ := clash
          have bad := hd' _ this
          simp [hu] at bad
        · exact .inl h1
      · exact hp _ h
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h
      · simp [ho]
      · exact hd _ h
  · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v,hp,ho,hd⟩ := realize (fun k => k = l ∧ ¬ r (flip l)) (by grind) (r o)
    refine ⟨v,?_,?_⟩
    · intro K hk ne
      rcases Finset.mem_union.mp hk with h|h
      · rcases Finset.mem_insert.mp h with rfl|h
        · simp only [ins,inv,ho]
          by_cases ht : r o
          · refine .inr ⟨l,hl,(hd l hl).mpr ⟨rfl,?_⟩⟩
            intro hu
            have eq := hr _ _ ht hu
            obtain ⟨u,_,hu',hd'⟩ := realize (fun _ => False) (by simp) False
            rw [eq,inv] at hu'
            exact (hd' l hl).mp (not_not.mp (fun hn => hu'.mp hn))
          · exact .inl ht
        · obtain ⟨k,hkd,rfl⟩ := Finset.mem_image.mp h
          have diff : k ≠ l := fun e => ne (by rw [e])
          simp [hd k hkd,diff]
      · exact hp K h
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact ho
      · simp [hd l hl]

structure Base where
  I : Finset ℕ
  X : Finset ℕ
  row : ℕ → Clause
  data : ∀ i ∈ I, ∀ l ∈ row i, ∃ j ∈ X, l.1 = raw j
  impossible : ∀ v, ¬ ∀ i ∈ I, Holds v (row i)
  critical : ∀ i ∈ I, ∃ v, ∀ j ∈ I, Holds v (row j) ↔ j ≠ i

abbrev a := arm false
abbrev b := arm true
abbrev w := mode
abbrev t := mark 0
abbrev q (i : ℕ) := mark (2*i+1)
abbrev sel (i : ℕ) := mark (2*i+2)

def state (x : State) (u y z d : Bool) (m s : ℕ → Bool) : State
  | raw j => x (raw j)
  | arm false => u
  | arm true => y
  | mode => z
  | mark 0 => d
  | mark (j+1) => if j % 2 = 0 then m (j/2) else s (j/2)

@[simp] theorem atQ (x u y z d m s i) : state x u y z d m s (q i) = m i := by
  simp [state]
@[simp] theorem atSel (x u y z d m s i) : state x u y z d m s (sel i) = s i := by
  simp [state,show (2*i+1)/2 = i by omega]

namespace Base
variable (F : Base)
def inputs (i : ℕ) := insert (a,true) (F.row i)
def rowGate (i : ℕ) := Gate (q i,true) (F.inputs i)
def lows := F.I.biUnion F.rowGate
def failures : Clause := F.I.image fun i => (q i,false)
def high := Gate (b,false) F.failures
def core := F.high ∪ F.lows
def source := F.I.image F.row

theorem row_eq (i) (hi : i ∈ F.I) (x u y z d m s) :
    Holds (state x u y z d m s) (F.row i) ↔ Holds x (F.row i) := by
  have e (l) (hl : l ∈ F.row i) : state x u y z d m s l.1 = x l.1 := by
    obtain ⟨j,_,h⟩ := F.data i hi l hl
    rw [h]; rfl
  exact ⟨fun ⟨l,hl,h⟩ => ⟨l,hl,(e l hl).symm.trans h⟩, fun ⟨l,hl,h⟩ => ⟨l,hl,(e l hl).trans h⟩⟩

theorem low_iff (v : State) (i : ℕ) : Models v (F.rowGate i) ↔
    (v (q i) = true ↔ v a = true ∨ Holds v (F.row i)) := by
  rw [rowGate,gate_iff,inputs,ins]; rfl

theorem high_iff (v : State) : Models v F.high ↔ (v b = false ↔ ∃ i ∈ F.I, v (q i) = false) := by
  simp [high,gate_iff,On,Holds,failures]

theorem lows_iff (v : State) : Models v F.lows ↔ ∀ i ∈ F.I, Models v (F.rowGate i) := by
  constructor
  · exact fun h i hi C hc => h C (Finset.mem_biUnion.mpr ⟨i,hi,hc⟩)
  · intro h C hc
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hc
    exact h i hi C he

theorem equal (v) (h : Models v F.core) : v b = v a := by
  obtain ⟨hh,hl⟩ := (union _ _ _).mp h
  rw [F.high_iff] at hh
  rw [F.lows_iff] at hl
  by_cases u : v a = true
  · have hn : v b ≠ false := by
      intro e
      obtain ⟨i,hi,he⟩ := hh.mp e
      have := (F.low_iff v i).mp (hl i hi)
      simp [he,u] at this
    simp [u,hn]
  · have hb : v b = false := by
      by_contra hn
      apply F.impossible v
      intro i hi
      have ht : v (q i) ≠ false := fun e => hn (hh.mpr ⟨i,hi,e⟩)
      exact (((F.low_iff v i).mp (hl i hi)).mp (by simpa using ht)).resolve_left u
    simp [hb,u]

def values (x : State) (u : Bool) (i : ℕ) := decide (u = true ∨ Holds x (F.row i))

theorem honest (x : State) (u z d : Bool) (s : ℕ → Bool) :
    Models (state x u u z d (F.values x u) s) F.core := by
  rw [core,union,high_iff,lows_iff]
  constructor
  · simp only [atQ,values,decide_eq_false_iff_not]
    change u = false ↔ _
    cases u
    · simpa using F.impossible x
    · simp
  · intro i hi
    rw [low_iff, F.row_eq i hi, atQ]
    simp [values,state]

/-- Each row may be falsified alone, or made true by any one of its literals. -/
theorem patterns {i} (hi : i ∈ F.I) (p : Lit → Prop) (hp : ∀ l k, p l → p k → l = k) :
    ∃ x : State, ∀ l ∈ F.row i, On x l ↔ p l := by
  obtain ⟨v,hv⟩ := F.critical i hi
  have hn : ∀ l ∈ F.row i, v l.1 ≠ l.2 := fun l hl he => (hv i hi).mp ⟨l,hl,he⟩ rfl
  by_cases h : ∃ l ∈ F.row i, p l
  · obtain ⟨l,hl,he⟩ := h
    refine ⟨fun j => if j = l.1 then l.2 else v j, ?_⟩
    intro k hk
    by_cases e : k.1 = l.1
    · have eq : k = l := by
        have h1 := hn k hk
        have h2 := hn l hl
        rw [e] at h1
        exact Prod.ext e (by cases hv' : v l.1 <;> simp [hv'] at h1 h2 <;> simp [h1,h2])
      subst k; simp [On,he]
    · have hk' : ¬ p k := fun H => e (congrArg Prod.fst (hp _ _ H he))
      simp [On,e,hk',hn k hk]
  · exact ⟨v,fun l hl => iff_of_false (hn l hl) (fun he => h ⟨l,hl,he⟩)⟩

theorem probe (C) (hc : C ∈ F.core) : Probe F.core C := by
  rcases Finset.mem_union.mp hc with h|h
  · apply gate_probe _ C h
    intro p hp bit
    have ex : ∃ x u, ∀ j ∈ F.I, F.values x u j = false ↔ p (q j,false) := by
      by_cases h : ∃ i ∈ F.I, p (q i,false)
      · obtain ⟨i,hi,he⟩ := h
        obtain ⟨v,hv⟩ := F.critical i hi
        refine ⟨v,false,?_⟩
        intro j hj
        have iff' : p (q j,false) ↔ j = i := by
          constructor
          · intro hx
            have := hp _ _ hx he
            simp [q] at this
            omega
          · rintro rfl; exact he
        simp [values,hv j hj,iff']
      · refine ⟨fun _ => false,true,?_⟩
        intro j hj
        have : ¬ p (q j,false) := fun e => h ⟨j,hj,e⟩
        simp [values,this]
    obtain ⟨x,u,hu⟩ := ex
    refine ⟨state x u (!decide bit) false false (F.values x u) (fun _ => false),?_,?_,?_⟩
    · rw [lows_iff]
      intro i hi
      rw [low_iff,F.row_eq i hi,atQ]
      simp [values,state]
    · simp [On,state]
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      simpa [On] using hu i hi
  · obtain ⟨i,hi,hc⟩ := Finset.mem_biUnion.mp h
    let P := F.high ∪ (F.I.erase i).biUnion F.rowGate
    have eq : F.core = F.rowGate i ∪ P := by
      unfold core lows P
      conv => lhs; rhs; lhs; rw [← Finset.insert_erase hi]
      rw [Finset.biUnion_insert,Finset.union_left_comm]
    rw [eq]
    apply gate_probe _ C hc
    intro p hp bit
    obtain ⟨x,hx⟩ := F.patterns hi p hp
    let u := decide (p (a,true))
    let m := fun j => if j = i then decide bit else F.values x u j
    let y := decide (¬ ∃ j ∈ F.I, m j = false)
    refine ⟨state x u y false false m (fun _ => false),?_,?_,?_⟩
    · unfold P
      rw [union,high_iff]
      constructor
      · simp only [atQ]; change y = false ↔ _; simp [y]
      · intro K hk
        obtain ⟨j,hj,hk⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
        suffices hg : Models (state x u y false false m (fun _ => false)) (F.rowGate j) from hg K hk
        rw [low_iff,F.row_eq j hj,atQ]
        simp [m,ne,values,state]
    · simp [On,m]
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h
      · simp [On,a,state,u]
      · obtain ⟨j,_,he⟩ := F.data i hi l h
        simpa [On,he,state] using hx l h
end Base
end Wire
