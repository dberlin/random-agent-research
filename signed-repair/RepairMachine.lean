module
public import RepairHardness
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section
namespace SignedRepair
open Finset

/-- A product of finite alphabets, indexed by mixed-radix arithmetic. -/
def digits {X Y : Type} {m n : ℕ} (e : X ≃ Fin m) (d : Y ≃ Fin n) : X × Y ≃ Fin (m*n) :=
  (e.prodCongr d).trans finProdFinEquiv

section Selector
variable {P A : Type} [Fintype P] [DecidableEq P] {N : ℕ}
  (enc : P × A ≃ Fin N) (ok : P → A → Bool) (compat : P → A → P → A → Bool)

def constraintGraph : Graph N := fun i j =>
  let u := enc.symm i
  let v := enc.symm j
  decide (u.1 ≠ v.1) && ok u.1 u.2 && compat u.1 u.2 v.1 v.2

/-- One vertex is selected per position. Both directions of compatibility
    are checked, so that local transitions can be oriented forward in time. -/
theorem selector (other : ∀ i : P, ∃ j, i ≠ j) (self : ∀ i a, compat i a i a = true) :
    Clique (constraintGraph enc ok compat) (Fintype.card P) ↔
      ∃ f : P → A, (∀ i, ok i (f i) = true) ∧ ∀ i j, compat i (f i) j (f j) = true := by
  constructor
  · rintro ⟨S,hc,hs⟩
    let pos (v : Fin N) := (enc.symm v).1
    have edge (u) (hu : u ∈ S) (v) (hv : v ∈ S) (hne : u ≠ v) :
        (pos u ≠ pos v ∧ ok (pos u) (enc.symm u).2 = true) ∧
        compat (pos u) (enc.symm u).2 (pos v) (enc.symm v).2 = true := by
      simpa [pos,constraintGraph] using hs u hu v hv hne
    have inj : Set.InjOn pos ↑S := by
      intro u hu v hv e
      by_contra h; exact (edge u hu v hv h).1.1 e
    have sur : ∀ i, ∃ u ∈ S, pos u = i := by
      intro i
      exact surjOn_of_injOn_of_card_le pos (t := univ) (fun _ _ => mem_univ _) inj
        (by rw [card_univ]; exact hc) (mem_univ i)
    choose u hu hpos using sur
    have hit (i j) (h : i ≠ j) : ok i (enc.symm (u i)).2 = true ∧
        compat i (enc.symm (u i)).2 j (enc.symm (u j)).2 = true := by
      have hn : u i ≠ u j := by intro he; apply h; rw [← hpos i,he,hpos]
      have e := edge _ (hu i) _ (hu j) hn
      rw [hpos,hpos] at e
      exact ⟨e.1.2,e.2⟩
    refine ⟨fun i => (enc.symm (u i)).2,fun i => ?_,fun i j => ?_⟩
    · obtain ⟨j,h⟩ := other i; exact (hit i j h).1
    · by_cases h : i = j
      · subst j; exact self _ _
      · exact (hit i j h).2
  · rintro ⟨f,ho,hc⟩
    let u (i) := enc (i,f i)
    have hin : Function.Injective u := fun _ _ h => congrArg Prod.fst (enc.injective h)
    refine ⟨univ.image u,by rw [card_image_of_injective _ hin,card_univ],?_⟩
    intro i hi j hj hn
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    obtain ⟨q,_,rfl⟩ := mem_image.mp hj
    have hpq : p ≠ q := fun e => hn (congrArg u e)
    simp [constraintGraph,u,hpq,ho,hc]
end Selector

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Language := ∀ n : ℕ, Word n → Prop

/-- One semi-infinite tape; 0 is blank, 1 and 2 are input symbols.
    The transition table is finite and fixed, independent of input length. -/
structure Machine (s a : ℕ) where
  start : Fin (s+1)
  accept : Fin (s+1) → Bool
  rules : Fin (s+1) → Fin (a+3) → Fin (s+1) → Fin (a+3) → Fin 3 → Bool

namespace Machine
variable {s a n T : ℕ} (M : Machine s a)
abbrev Pos (T : ℕ) := Fin (T+1)
abbrev Tape (a T : ℕ) := Pos T → Fin (a+3)
abbrev Ctrl (s a T : ℕ) := Fin (s+1) × Pos T × Fin (a+3) × Fin (a+3)
abbrev Tile (s a T : ℕ) := Ctrl s a T × Fin (a+3)
abbrev Place (T : ℕ) := Pos T × Pos T

def initial (w : Word n) (i : Pos T) : Fin (a+3) :=
  if h : i.val < n then (if w ⟨i.val,h⟩ then 1 else 2) else 0

def legal (q : Fin (s+1)) (i : Pos T) (read write : Fin (a+3)) (q' : Fin (s+1)) (j : Pos T) : Bool :=
  (M.accept q && decide (q' = q ∧ j = i ∧ write = read)) ||
  (M.rules q read q' write 0 && decide (j.val = i.val - 1)) ||
  (M.rules q read q' write 1 && decide (j = i)) ||
  (M.rules q read q' write 2 && decide (j.val = i.val + 1))

/-- The clock T also bounds the largest reachable tape address: the head
    starts at zero and moves by at most one. Accepting paths can wait. -/
def Accepts (w : Word n) (T : ℕ) : Prop :=
  ∃ (q : Pos T → Fin (s+1)) (head : Pos T → Pos T) (tape : Pos T → Tape a T),
    (q 0 = M.start ∧ head 0 = 0 ∧ tape 0 = initial w) ∧ M.accept (q (Fin.last T)) = true ∧
    ∀ t : Fin T, ∃ write, M.legal (q t.castSucc) (head t.castSucc)
      (tape t.castSucc (head t.castSucc)) write (q t.succ) (head t.succ) = true ∧
      ∀ i, tape t.succ i = if i = head t.castSucc then write else tape t.castSucc i

def localOK (w : Word n) (p : Place T) (u : Tile s a T) : Bool :=
  let (q,h,b,_) := u.1
  decide ((p.1 = 0 → q = M.start ∧ h = 0 ∧ u.2 = initial w p.2) ∧
    (p.1 = Fin.last T → M.accept q = true) ∧ (p.2 = h → b = u.2))

def agrees (p : Place T) (u : Tile s a T) (r : Place T) (v : Tile s a T) : Bool :=
  let (q,h,b,c) := u.1
  decide ((p.1 = r.1 → u.1 = v.1) ∧ (r.1.val = p.1.val + 1 →
    M.legal q h b c v.1.1 v.1.2.1 = true ∧
    (p.2 = r.2 → v.2 = if p.2 = h then c else u.2)))

def vertices (s a T : ℕ) := ((T+1)*(T+1)) * (((s+1)*((T+1)*((a+3)*(a+3))))*(a+3))

def code (s a T : ℕ) : Place T × Tile s a T ≃ Fin (vertices s a T) :=
  digits (digits (.refl _) (.refl _))
    (digits (digits (.refl _) (digits (.refl _) (digits (.refl _) (.refl _)))) (.refl _))

def matrix (w : Word n) (T : ℕ) := constraintGraph (code s a T) (M.localOK w) M.agrees

theorem tableau (w : Word n) (ht : 2 ≤ T) :
    Clique (M.matrix w T) ((T+1)*(T+1)) ↔ M.Accepts w T := by
  have other (p : Place T) : ∃ r, p ≠ r := by
    by_cases h : p.1 = 0
    · refine ⟨(Fin.last T,0),fun he => ?_⟩
      have hl : (Fin.last T).val = 0 := congrArg Fin.val ((congrArg Prod.fst he).symm.trans h)
      simp at hl; omega
    · exact ⟨(0,0),fun he => h (congrArg Prod.fst he)⟩
  have self (p : Place T) (u : Tile s a T) : M.agrees p u p u = true := by simp [agrees]
  have he := selector (code s a T) (M.localOK w) M.agrees other self
  rw [show Fintype.card (Place T) = (T+1)*(T+1) by simp [Place,Pos]] at he
  unfold matrix
  rw [he]
  constructor
  · rintro ⟨f,hf,hc⟩
    simp only [localOK,decide_eq_true_eq] at hf
    simp only [agrees,decide_eq_true_eq] at hc
    let c (t : Pos T) := (f (t,0)).1
    let tape (t i : Pos T) := (f (t,i)).2
    have ctrl (t i : Pos T) : (f (t,i)).1 = c t := (hc (t,i) (t,0)).1 rfl
    have hr (t : Pos T) : (c t).2.2.1 = tape t (c t).2.1 := by
      have h := (hf (t,(c t).2.1)).2.2
      have he := ctrl t (c t).2.1
      exact (congrArg (fun u : Ctrl s a T => u.2.2.1) he).symm.trans
        (h (congrArg (fun u : Ctrl s a T => u.2.1) he.symm))
    have h0 := (hf (0,0)).1 rfl
    refine ⟨fun t => (c t).1,fun t => (c t).2.1,tape,⟨h0.1,h0.2.1,?_⟩,
      (hf (Fin.last T,0)).2.1 rfl,?_⟩
    · funext i; exact ((hf (0,i)).1 rfl).2.2
    · intro t
      refine ⟨(c t.castSucc).2.2.2,?_,fun i => ?_⟩
      · rw [← hr]; exact ((hc (t.castSucc,0) (t.succ,0)).2 rfl).1
      · have h := ((hc (t.castSucc,i) (t.succ,i)).2 rfl).2 rfl
        exact h.trans (congrArg (fun u : Ctrl s a T =>
          if i = u.2.1 then u.2.2.2 else tape t.castSucc i) (ctrl t.castSucc i))
  · rintro ⟨q,h,tape,⟨hq,hh,h0⟩,ha,hs⟩
    choose b hb using hs
    let write : Pos T → Fin (a+3) := Fin.lastCases 0 b
    let f (p : Place T) : Tile s a T := ((q p.1,h p.1,tape p.1 (h p.1),write p.1),tape p.1 p.2)
    refine ⟨f,?_,?_⟩
    · rintro ⟨t,i⟩
      simp only [localOK,f,decide_eq_true_eq]
      exact ⟨fun ht => by subst t; simp [hq,hh,h0],fun ht => by subst t; exact ha,
        fun hi => congrArg _ hi.symm⟩
    · rintro ⟨t,i⟩ ⟨t',j⟩
      simp only [agrees,f,decide_eq_true_eq]
      refine ⟨fun e => by subst t'; rfl,fun he => ?_⟩
      let l : Fin T := ⟨t.val,by omega⟩
      have ht : t = l.castSucc := rfl
      have ht' : t' = l.succ := Fin.ext he
      rw [ht,ht']
      simp only [write,Fin.lastCases_castSucc]
      exact ⟨(hb l).1,fun e => by subst j; exact (hb l).2 i⟩
end Machine
end SignedRepair
