module
public import Hierarchy

@[expose] public section
namespace Oracle.PH
open Word

/-- Bit positions in a prefix have their original absolute indices. -/
def readBit : Word → Tape
  | empty, _ => false
  | push w b, q => if q = len w then b else readBit w q

theorem read_view (A : Tape) {n q : ℕ} (h : q < n) : readBit (view A n) q = A q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [view, readBit,len_view]
    split
    · next he => rw [he]
    · exact ih (by omega)

theorem answer_congr (V : Machine) (k : ℕ) (pol : Bool) (x : Input) {A B : Tape}
    (h : ∀ q < 2^clock V x.length-1, A q = B q) : answer V k pol A x = answer V k pol B x := by
  have eq : restrict (clock V x.length) A = restrict (clock V x.length) B := by
    funext q; unfold restrict; split; exact h q ‹_›; rfl
  simp only [answer,verify,eq]

structure Account where
  pred : ℕ
  side : Bool
  machine : Machine

def Account.k (a : Account) := a.pred + 1

def encode (a : Account) : ℕ :=
  Nat.pair a.pred (Nat.pair a.side.toNat (Nat.pair a.machine.exponent
    (Nat.pair a.machine.code a.machine.negate.toNat)))

def decode (i : ℕ) : Account :=
  let (r,a) := i.unpair
  let (s,b) := a.unpair
  let (e,c) := b.unpair
  let (code,f) := c.unpair
  ⟨r,decide (s ≠ 0),⟨e,code,decide (f ≠ 0)⟩⟩

theorem decode_encode (a : Account) : decode (encode a) = a := by
  rcases a with ⟨r,s,e,c,f⟩
  cases s <;> cases f <;> simp [decode,encode,Nat.unpair_pair]

theorem decode_size (i : ℕ) : (decode i).pred ≤ i ∧ (decode i).machine.exponent ≤ i ∧
    (decode i).machine.code ≤ i := by
  have h := Nat.unpair_right_le i
  have h' := (Nat.unpair_right_le _).trans h
  have h'' := (Nat.unpair_right_le _).trans h'
  exact ⟨Nat.unpair_left_le _, (Nat.unpair_left_le _).trans h', (Nat.unpair_left_le _).trans h''⟩

def active (a : Account) (j : ℕ) := clock a.machine (tally j) < tally (j+1)
instance (a : Account) (j : ℕ) : Decidable (active a j) := by unfold active; infer_instance

theorem clock_le (V : Machine) (t : ℕ) : t+2 ≤ clock V t := Nat.le_self_pow (by omega) _

theorem active_later (a : Account) : Later (active a) := by
  refine ⟨2*a.machine.exponent+2, fun j hj => ?_⟩
  have ht : 2 ≤ tally j := (show 2 ≤ tally 0 by decide).trans (tally_strict.monotone (Nat.zero_le j))
  unfold active clock
  rw [tally_step]
  calc
    _ ≤ (tally j ^ 2) ^ (a.machine.exponent+1) := Nat.pow_le_pow_left (by nlinarith) _
    _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right ht (by omega)

def selector (a : Account) (j : ℕ) (A : Tape) := answer a.machine a.k (!a.side) A (unary j)
def target (a : Account) (j : ℕ) (A : Tape) :=
  let b := answer positive a.k true A (unary j)
  if a.side then b else !b

/-- The account is constant on a skipped stage. -/
def tests : Tests := fun i j =>
  let a := decode i
  if active a j then ⟨fun w => selector a j (readBit w),fun w => target a j (readBit w)⟩
  else ⟨fun _ => false,fun _ => false⟩

theorem end_congr (V : Machine) (k j : ℕ) (pol : Bool) (A : Tape)
    (h : clock V (tally j) ≤ tally (j+1)) :
    answer V k pol (readBit (finalWord calendar A j)) (unary j) = answer V k pol A (unary j) := by
  apply answer_congr
  intro q hq
  simp only [unary,List.length_replicate] at hq
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  apply read_view
  change q < 2^tally (j+1)-1
  omega

def traceClass (A : Tape) (k : ℕ) (pol : Bool) (E : ℕ → Prop) :=
  ∃ L ∈ level A k pol, ∀ j, E j ↔ unary j ∈ L

theorem trace_all (A : Tape) (k : ℕ) (pol : Bool) : traceClass A k pol (fun _ => True) :=
  ⟨Set.univ, all_level A k pol, fun _ => by simp⟩

theorem enumeration (G : Source) (A : Tape) (r : ℕ) (side : Bool) :
    Covers calendar (seeds G tests) A
      (fun j => if side then unary j ∈ left A (r+1) else ¬unary j ∈ left A (r+1))
      (traceClass A (r+1) (!side)) := by
  rintro E ⟨L,⟨V,hV⟩,he⟩
  let a : Account := ⟨r,side,V⟩
  obtain ⟨n,h⟩ := active_later a
  refine ⟨encode a,n,fun j hj => ?_⟩
  have ha := h j hj
  have hp : clock positive (tally j) ≤ tally (j+1) := by
    have := (clock_le V (tally j)).trans (le_of_lt ha)
    simpa [clock,positive] using this
  simp only [picks,hit,seeds,tests,decode_encode,ite_eq_left ha,selector,target,
    end_congr positive _ j _ A hp, he,hV]
  cases side <;> simp [a,Account.k,left,end_congr V _ j _ A (le_of_lt ha)]

def immune (L : Language) (C : Set Language) :=
  L.Infinite ∧ ∀ E ∈ C, E.Infinite → ¬ E ⊆ L

theorem often_infinite {L : Language} (h : Often fun j => unary j ∈ L) : L.Infinite := by
  intro hf
  have bound : ∃ n, ∀ x ∈ L, x.length < n := by
    clear h
    induction L, hf using Set.Finite.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x s _ _ ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+x.length+1,fun y hy => ?_⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · omega
      · have := hn y hy; omega
  obtain ⟨n,hn⟩ := bound
  obtain ⟨j,hj,hm⟩ := h n
  have hl : tally j < n := by simpa [unary] using hn _ hm
  exact (not_lt_of_ge (hj.trans (tally_strict.id_le j))) hl

theorem infinite_often {L : Language} (h : L.Infinite) (hs : L ⊆ support) :
    Often fun j => unary j ∈ L := by
  intro n
  obtain ⟨x,hx,hnot⟩ := h.exists_notMem_finite ((Finset.range n).finite_toSet.image unary)
  obtain ⟨j,rfl⟩ := hs hx
  exact ⟨j, le_of_not_gt (fun hj => hnot ⟨j, Finset.mem_range.mpr hj,rfl⟩),hx⟩

theorem lift_immune {L : Language} {X : ℕ → Prop} {A : Tape} {k : ℕ} {pol : Bool}
    (hs : L ⊆ support) (hx : ∀ j, X j ↔ unary j ∈ L)
    (hi : Immune X (traceClass A k pol)) : immune L (level A k pol) := by
  refine ⟨often_infinite ?_,fun E he hin sub => ?_⟩
  · intro n; obtain ⟨j,hj,h⟩ := hi.1 n; exact ⟨j,hj,(hx j).mp h⟩
  · exact hi.2 _ ⟨E,he,fun _ => Iff.rfl⟩ (infinite_often hin (sub.trans hs))
      (fun j h => (hx j).mpr (sub h))

def Dual (A : Tape) (k : ℕ) : Prop :=
  left A k ∪ right A k = support ∧ Disjoint (left A k) (right A k) ∧
  left A k ∈ level A k true ∧ immune (left A k) (level A k false) ∧
  right A k ∈ level A k false ∧ immune (right A k) (level A k true)

theorem separation {A : Tape} (h : ∀ k, 1 ≤ k → Dual A k) :
    (∀ k, 1 ≤ k → level A k true ≠ level A k false) ∧ ¬ collapse A := by
  have missL (k) (hk : 1 ≤ k) : left A k ∉ level A k false := by
    have hi := (h k hk).2.2.2.1
    exact fun he => hi.2 _ he hi.1 (Set.Subset.rfl)
  have missR (k) (hk : 1 ≤ k) : right A k ∉ level A k true := by
    have hi := (h k hk).2.2.2.2.2
    exact fun he => hi.2 _ he hi.1 (Set.Subset.rfl)
  refine ⟨fun k hk eq => missL k hk (eq ▸ left_member A k), ?_⟩
  rintro ⟨k,pol,eq⟩
  have hl (r) : left A r ∈ level A k pol := eq ▸ (show left A r ∈ hierarchy A from ⟨r,true,left_member ..⟩)
  have hr (r) : right A r ∈ level A k pol := eq ▸ (show right A r ∈ hierarchy A from ⟨r,false,right_member ..⟩)
  cases k with
  | zero => exact missL 1 le_rfl (deterministic_lift (hl 1) 1 false)
  | succ r => cases pol
              · exact missL (r+1) (by omega) (hl _)
              · exact missR (r+1) (by omega) (hr _)

def capital (G : Source) := mixture calendar (desk (seeds G tests))

theorem dual_of_sound (G : Source) (ok : ∀ i, Later (SoundStage calendar (seeds G tests) i))
    (A : Tape) (loses : ¬ Wins (capital G) A) (k : ℕ) (hk : 1 ≤ k) : Dual A k := by
  cases k with
  | zero => omega
  | succ r =>
    have hi := simultaneous calendar (seeds G tests) A ok loses
      (fun j => unary j ∈ left A (r+1)) (traceClass A (r+1) false) (traceClass A (r+1) true)
      (enumeration G A r true) (enumeration G A r false) (trace_all ..) (trace_all ..)
    refine ⟨?_,?_,left_member ..,lift_immune (left_subset ..) (fun _ => Iff.rfl) hi.1,
      right_member ..,lift_immune (fun _ h => h.1) ?_ hi.2⟩
    · ext x
      change (x ∈ left A (r+1) ∨ x ∈ support ∧ x ∉ left A (r+1)) ↔ x ∈ support
      by_cases hx : x ∈ left A (r+1)
      · simp [hx,left_subset A (r+1) hx]
      · simp [hx]
    · exact Set.disjoint_left.mpr (fun _ hl hr => hr.2 hl)
    · intro j; exact ⟨fun h => ⟨⟨j,rfl⟩,h⟩,fun h => h.2⟩

#print axioms enumeration
#print axioms dual_of_sound
#print axioms separation
end Oracle.PH
