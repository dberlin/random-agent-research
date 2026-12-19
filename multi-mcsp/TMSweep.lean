module

public import TMBase

@[expose] public section
namespace Multi.TM.Sweep
open SignedRepair (Poly)

namespace Scanning

variable {Q A : Type}

/-- A forced, nonaccepting stretch of the run. In particular, any run from `c`
    to an accepting configuration must pass through `d`. -/
private structure Leg (M : OneTape Q A) (c : OneTape.Cfg Q A) (k : ℕ)
    (d : OneTape.Cfg Q A) : Prop where
  prepend : ∀ {n e}, M.Run d n e → M.Run c (k+n) e
  strip : ∀ {n e}, M.Run c n e → M.accept e.q = true → ∃ l ≤ n, M.Run d l e

namespace Leg
variable {M : OneTape Q A} {c d e : OneTape.Cfg Q A} {k l : ℕ}

private theorem refl : Leg M c 0 c :=
  ⟨fun h => by simpa using h, fun h _ => ⟨_,le_rfl,h⟩⟩

private theorem one (hc : M.accept c.q = false) (h : ∀ b, M.step c b = d) :
    Leg M c 1 d := by
  constructor
  · intro n e hr
    rw [Nat.one_add]
    exact .cons (b := false) (by rw [h]; exact hr)
  · intro n e hr ha
    cases hr with
    | nil => simp [hc] at ha
    | @cons _ b n _ hr => rw [h] at hr; exact ⟨n,Nat.le_succ _,hr⟩

private theorem trans (h : Leg M c k d) (g : Leg M d l e) : Leg M c (k+l) e := by
  constructor
  · intro n z hr
    rw [Nat.add_assoc]
    exact h.prepend (g.prepend hr)
  · intro n z hr ha
    obtain ⟨i,hi,ri⟩ := h.strip hr ha
    obtain ⟨j,hj,rj⟩ := g.strip ri ha
    exact ⟨j,hj.trans hi,rj⟩

end Leg

private def put (t : Row A) (i : ℕ) (a : A) : Row A := fun j => if j = i then a else t j

private theorem put_self (t : Row A) (i : ℕ) : put t i (t i) = t := by
  funext j
  by_cases h : j = i <;> simp [put,h]

private theorem step_of {M : OneTape Q A} {q r : Q} {i j : ℕ} {t w : Row A} {b : Bool}
    {a : A} {d : Fin 3} (h : M.move q (t i) b = (r,a,d))
    (hp : (if d = 0 then i - 1 else if d = 1 then i else i + 1) = j) (ht : put t i a = w) :
    M.step ⟨q,i,t⟩ b = ⟨r,j,w⟩ := by
  subst w j
  simp only [OneTape.step,h]
  rfl

/-- Each cell holds a saved left neighbor, its current value, and a bit for
    membership in the active prefix. Input bits start active, even if their
    value in the sweep alphabet is indistinguishable from the blank. -/
private abbrev Symbol (A : Type) := Option A × A × Bool

/-- Store the chosen transition, not the choice bit. Equal sweep transitions
    therefore give equal one-tape moves even on the branch-selection step. -/
private abbrev Action (Q A : Type) := Q × (Option A → A → A → A)

private inductive State (Q A : Type) where
  | ready (q : Q)
  | right (act : Action Q A) (prev : Option A)
  | left (act : Action Q A) (next : A)
  | done (accept : Bool)

private theorem state_finite [Finite Q] [Finite A] : Finite (State Q A) := by
  classical
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite A
  let enc : State Q A → Q ⊕ (Action Q A × (Option A ⊕ A)) ⊕ Bool
    | .ready q => .inl q
    | .right act prev => .inr (.inl (act,.inl prev))
    | .left act next => .inr (.inl (act,.inr next))
    | .done b => .inr (.inr b)
  apply Finite.of_injective enc
  intro x y
  cases x <;> cases y <;> simp [enc]

private abbrev Config (Q A : Type) := OneTape.Cfg (State Q A) (Symbol A)

private def choose (S : Sweep Q A) (q : Q) (h : A) (b : Bool) : Action Q A :=
  (S.next q h b, S.cell q h b)

private def machine (S : Sweep Q A) : OneTape (State Q A) (Symbol A) where
  start := .ready S.start
  blank := (none,S.blank,false)
  bit b := (none,S.bit b,true)
  accept
    | .done b => b
    | _ => false
  output a := S.output a.2.1
  move
    | .ready q, a, b =>
      (if S.halt q then .done (S.accept q a.2.1) else .right (choose S q a.2.1 b) none, a, 1)
    | .right act prev, (_,a,active), _ =>
      if active then (.right act (some a), (prev,a,true), 2)
      else (.left act S.blank, (prev,a,true), 1)
    | .left act next, (prev,a,_), _ =>
      (if prev.isSome then .left act a else .ready act.1, (none,act.2 prev a next,true), 0)
    | .done v, a, _ => (.done v, a, 1)

private theorem deterministic {S : Sweep Q A} (h : S.Deterministic) : (machine S).Deterministic := by
  intro q a b
  cases q with
  | ready q =>
    have he : choose S q a.2.1 b = choose S q a.2.1 false :=
      Prod.ext (h.1 _ _ _) (funext fun l => funext fun c => funext fun r => h.2 _ _ _ l c r)
    simp only [machine,he]
  | _ => rfl

private theorem done_step (S : Sweep Q A) (v b : Bool) (i : ℕ) (t : Row (Symbol A)) :
    (machine S).step ⟨.done v,i,t⟩ b = ⟨.done v,i,t⟩ :=
  step_of (a := t i) (d := 1) rfl rfl (put_self t i)

private theorem absorbing (S : Sweep Q A) (c : Config Q A) (b : Bool)
    (h : (machine S).accept c.q = true) : (machine S).step c b = c := by
  rcases c with ⟨q,i,t⟩
  cases q with
  | done v => exact done_step S v b i t
  | _ => contradiction

private def Bounded (S : Sweep Q A) (u : Row A) (n : ℕ) := ∀ i, n ≤ i → u i = S.blank

private theorem initial_bound (S : Sweep Q A) (x : Bits) : Bounded S (S.initial x) x.length := by
  intro i hi
  simp [Sweep.initial,List.getElem?_eq_none hi]

private theorem step_bound {S : Sweep Q A} (hs : S.Quiet) {u : Row A} {n : ℕ}
    (h : Bounded S u n) (q : Q) (b : Bool) : Bounded S (S.step q u b) (n+1) := by
  intro i hi
  unfold Sweep.step
  rw [ite_eq_right (by omega : i ≠ 0),h (i-1) (by omega),h i (by omega),h (i+1) (by omega)]
  exact hs _ _ _

private def tape (u : Row A) (n : ℕ) : Row (Symbol A) := fun i => (none,u i,decide (i < n))

private def ready (q : Q) (u : Row A) (n : ℕ) : Config Q A := ⟨.ready q,0,tape u n⟩

private theorem initial_eq (S : Sweep Q A) (x : Bits) :
    (machine S).initial x = ready S.start (S.initial x) x.length := by
  simp only [OneTape.initial,ready,OneTape.Cfg.mk.injEq]
  refine ⟨rfl,trivial,?_⟩
  funext i
  by_cases h : i < x.length <;> simp [machine,tape,Sweep.initial,h]

private def prev (u : Row A) (i : ℕ) := if i = 0 then none else some (u (i-1))

private def updated (act : Action Q A) (u : Row A) : Row A :=
  fun i => act.2 (prev u i) (u i) (u (i+1))

/-- On both passes, cells left of the cut store the old value and its old
    left neighbor. To the right are either untouched or fully updated cells. -/
private def mix (u : Row A) (k : ℕ) (t : Row (Symbol A)) : Row (Symbol A) :=
  fun i => if i < k then (prev u i,u i,true) else t i

private theorem mix_zero (u : Row A) (t : Row (Symbol A)) : mix u 0 t = t := by
  funext i
  simp [mix]

private theorem mix_add (u : Row A) (i : ℕ) (t : Row (Symbol A)) :
    put (mix u i t) i (prev u i,u i,true) = mix u (i+1) t := by
  funext j
  by_cases h : j = i
  · simp [put,mix,h]
  · simp [put,mix,h,show j < i+1 ↔ j < i by omega]

private theorem mix_remove (u : Row A) (i : ℕ) (t : Row (Symbol A)) :
    put (mix u (i+1) t) i (t i) = mix u i t := by
  funext j
  by_cases h : j = i
  · simp [put,mix,h]
  · simp [put,mix,h,show j < i+1 ↔ j < i by omega]

private def outward (act : Action Q A) (u : Row A) (n i : ℕ) : Config Q A :=
  ⟨.right act (prev u i),i,mix u i (tape u n)⟩

private def inward (act : Action Q A) (u : Row A) (n i : ℕ) : Config Q A :=
  ⟨.left act (u (i+1)),i,mix u (i+1) (tape (updated act u) (n+1))⟩

private theorem go_right (S : Sweep Q A) (act : Action Q A) (u : Row A) (n i : ℕ) (hi : i ≤ n) :
    Leg (machine S) (outward act u n 0) i (outward act u n i) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    refine (ih (by omega)).trans (.one rfl fun b => ?_)
    apply step_of (d := 2) _ rfl (mix_add u i (tape u n))
    simp [machine,mix,tape,prev,show i < n by omega]

private theorem turn {S : Sweep Q A} {act : Action Q A} {u : Row A} {n : ℕ}
    (hu : Bounded S u n) (hv : Bounded S (updated act u) (n+1)) :
    Leg (machine S) (outward act u n n) 1 (inward act u n n) := by
  refine .one rfl fun b => ?_
  apply step_of (a := (prev u n,u n,true)) (d := 1) _ rfl
  · rw [mix_add]
    funext i
    by_cases hi : i < n+1
    · simp [mix,hi]
    · simp [mix,tape,hi,show ¬i < n by omega,hu i (by omega),hv i (by omega)]
  · simp [machine,mix,tape,hu (n+1) (by omega)]

private theorem go_left (S : Sweep Q A) (act : Action Q A) (u : Row A) (n i : ℕ) (hi : i ≤ n) :
    Leg (machine S) (inward act u n i) (i+1) (ready act.1 (updated act u) (n+1)) := by
  have move (j : ℕ) (hj : j ≤ n) (b : Bool) : (machine S).step (inward act u n j) b =
      ⟨if j = 0 then .ready act.1 else .left act (u j),j-1,
        mix u j (tape (updated act u) (n+1))⟩ := by
    apply step_of (d := 0) _ rfl (mix_remove u j (tape (updated act u) (n+1)))
    by_cases hz : j = 0 <;> simp [machine,mix,tape,updated,prev,hz,show j < n+1 by omega]
  induction i with
  | zero =>
    refine .one rfl fun b => ?_
    simpa [ready,mix_zero] using move 0 hi b
  | succ i ih =>
    rw [Nat.add_comm (i+1) 1]
    refine Leg.trans (.one rfl fun b => ?_) (ih (by omega))
    simpa [inward] using move (i+1) hi b

private theorem select_step (S : Sweep Q A) (q : Q) (u : Row A) (n : ℕ) (b : Bool) :
    (machine S).step (ready q u n) b =
      if S.halt q then ⟨.done (S.accept q (u 0)),0,tape u n⟩
      else outward (choose S q (u 0) b) u n 0 := by
  cases hh : S.halt q <;> simp only [outward,mix_zero,Bool.false_eq_true,↓reduceIte] <;>
    apply step_of (a := tape u n 0) (d := 1) _ rfl (put_self _ _) <;>
    simp [machine,tape,hh,prev]

/-- The first step selects one sweep transition. The next `2*n+2` steps
    are forced, with one extra active cell at the next sweep boundary. -/
private theorem round_trip {S : Sweep Q A} (hs : S.Quiet) {u : Row A} {n : ℕ}
    (hu : Bounded S u n) (q : Q) (b : Bool) :
    Leg (machine S) (outward (choose S q (u 0) b) u n 0) (2*n+2)
      (ready (S.next q (u 0) b) (S.step q u b) (n+1)) := by
  let act := choose S q (u 0) b
  have h := (go_right S act u n n le_rfl).trans
    ((turn (act := act) hu (step_bound hs hu q b)).trans (go_left S act u n n le_rfl))
  rw [show 2*n+2 = n+(1+(n+1)) by omega]
  exact h

private theorem simulate {S : Sweep Q A} (hs : S.Quiet) {u v : Row A} {n t : ℕ} {q r : Q}
    (hu : Bounded S u n) (hr : S.Finishes q u t r v) :
    ∃ k ≤ t * (2*(n+t)+3)+1, (machine S).Run (ready q u n) k
      ⟨.done (S.accept r (v 0)),0,tape v (n+t)⟩ := by
  induction hr generalizing n with
  | @stop q u hh =>
    refine ⟨1,by simp,.cons (b := false) ?_⟩
    rw [select_step,hh]
    exact .nil
  | @more q u b t r v hh _ ih =>
    obtain ⟨k,hk,hkRun⟩ := ih (step_bound hs hu q b)
    rw [show n+1+t = n+(t+1) by omega] at hk hkRun
    refine ⟨2*n+2+k+1,?_,.cons (b := b) ?_⟩
    · rw [Nat.succ_mul t]
      omega
    · rw [select_step,hh]
      exact (round_trip hs hu q b).prepend hkRun

private theorem done_run {S : Sweep Q A} {v : Bool} {i n : ℕ} {t : Row (Symbol A)}
    {d : Config Q A} (hr : (machine S).Run ⟨.done v,i,t⟩ n d) : d = ⟨.done v,i,t⟩ := by
  induction n with
  | zero => cases hr; rfl
  | succ n ih =>
    cases hr with
    | cons hr => rw [done_step] at hr; exact ih hr

private theorem reflect_run {S : Sweep Q A} (hs : S.Quiet) {u : Row A} {n k : ℕ}
    {q : Q} {d : Config Q A} (hu : Bounded S u n) (hr : (machine S).Run (ready q u n) k d)
    (ha : (machine S).accept d.q = true) :
    ∃ t r v, S.Finishes q u t r v ∧ S.accept r (v 0) = true := by
  induction k using Nat.strong_induction_on generalizing q u n with
  | ind k ih =>
    cases hr with
    | nil => contradiction
    | @cons _ b k _ hr =>
      rw [select_step] at hr
      cases hh : S.halt q with
      | true =>
        simp only [hh,↓reduceIte] at hr
        rw [done_run hr] at ha
        exact ⟨0,q,u,.stop hh,ha⟩
      | false =>
        simp only [hh,Bool.false_eq_true,↓reduceIte] at hr
        obtain ⟨l,hl,hlRun⟩ := (round_trip hs hu q b).strip hr ha
        obtain ⟨t,r,v,ht,hv⟩ := ih l (by omega) (step_bound hs hu q b) hlRun
        exact ⟨t+1,r,v,.more hh ht,hv⟩

end Scanning

open Scanning

/-- Compile a finite quiet sweep to a finite one-tape machine. A sweep run
    of length `t` on `x` takes at most `N*(2*N+3)+1` tape steps, where
    `N = x.length + t`. Acceptance is reflected even for longer tape runs. -/
theorem toTM_exists {Q A : Type} [Finite Q] [Finite A] (S : Sweep Q A) (hS : S.Quiet) :
    ∃ (Q' A' : Type) (_ : Finite Q') (_ : Finite A') (M : OneTape Q' A') (p : ℕ → ℕ),
      Poly p ∧ (S.Deterministic → M.Deterministic) ∧
      (∀ (c : OneTape.Cfg Q' A') b, M.accept c.q = true → M.step c b = c) ∧
      (∀ x t q u, S.Finishes S.start (S.initial x) t q u →
        ∃ k ≤ p (x.length+t), ∃ d, M.Run (M.initial x) k d ∧
          M.accept d.q = S.accept q (u 0) ∧ ∀ i, M.output (d.tape i) = S.output (u i)) ∧
      ∀ x n, M.Accepts x n →
        ∃ t q u, S.Finishes S.start (S.initial x) t q u ∧ S.accept q (u 0) = true := by
  let _ := Fintype.ofFinite A
  refine ⟨State Q A,Symbol A,state_finite,Finite.of_fintype _,machine S,
    fun n => n*(2*n+3)+1,.add (.mul .arg (.add (.mul (.const 2) .arg) (.const 3))) (.const 1),
    deterministic,absorbing S,?_,?_⟩
  · intro x t q u ht
    obtain ⟨k,hk,hr⟩ := simulate hS (initial_bound S x) ht
    refine ⟨k,hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) _),
      ⟨.done (S.accept q (u 0)),0,tape u (x.length+t)⟩,?_,rfl,fun _ => rfl⟩
    rw [initial_eq]
    exact hr
  · rintro x n ⟨k,_,d,hr,ha⟩
    rw [initial_eq] at hr
    exact reflect_run hS (initial_bound S x) hr ha

end Multi.TM.Sweep
