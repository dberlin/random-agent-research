module

public import TMBase

namespace Multi.TM
open SignedRepair

namespace SignedBridge
open Machine (Pos Tape)
open scoped Classical
noncomputable section

variable {Q A : Type} {s a T : ℕ} (M : OneTape Q A) (e : Q ≃ Fin s) (f : A ≃ Fin a)

def state : Fin (s+1) → Q := Fin.cases M.start e.symm

/-- The three raw input codes are separate from the work alphabet, even when
    the machine interprets two of them as the same symbol. -/
def symbol : Fin (a+3) → A :=
  Fin.cases M.blank (Fin.cases (M.bit true) (Fin.cases (M.bit false) f.symm))

def machine : Machine s a where
  start := 0
  accept q := M.accept (state M e q)
  rules q x q' y d := decide (∃ b,
    M.move (state M e q) (symbol M f x) b = (state M e q', symbol M f y, d))

structure Row (s a T : ℕ) where
  q : Fin (s+1)
  head : Pos T
  tape : Tape a T

def Edge (N : Machine s a) (r u : Row s a T) : Prop :=
  ∃ y, N.legal r.q r.head (r.tape r.head) y u.q u.head = true ∧
    ∀ i, u.tape i = if i = r.head then y else r.tape i

def Path (N : Machine s a) (r : Row s a T) (k : ℕ) : Prop :=
  ∃ v : Pos k → Row s a T, v 0 = r ∧ N.accept (v (Fin.last k)).q = true ∧
    ∀ t : Fin k, Edge N (v t.castSucc) (v t.succ)

theorem path_iff {n : ℕ} (N : Machine s a) (w : Word n) (t : ℕ) :
    N.Accepts w t ↔ Path N (T := t) ⟨N.start, 0, Machine.initial w⟩ t := by
  constructor
  · rintro ⟨q,h,u,⟨hq,hh,hu⟩,ha,hs⟩
    exact ⟨fun i => ⟨q i,h i,u i⟩, by simp [hq,hh,hu], ha, hs⟩
  · rintro ⟨v,h,ha,hs⟩
    exact ⟨fun i => (v i).q, fun i => (v i).head, fun i => (v i).tape,
      ⟨congrArg Row.q h, congrArg Row.head h, congrArg Row.tape h⟩, ha, hs⟩

theorem path_succ (N : Machine s a) (r : Row s a T) (k : ℕ) :
    Path N r (k+1) ↔ N.accept r.q = true ∨ ∃ u, Edge N r u ∧ Path N u k := by
  constructor
  · rintro ⟨v,rfl,ha,hs⟩
    exact Or.inr ⟨v (Fin.succ 0), hs 0, fun i => v i.succ, rfl, ha, fun t => hs t.succ⟩
  · rintro (ha | ⟨u,h,⟨v,hv,ha,hs⟩⟩)
    · refine ⟨fun _ => r, rfl, ha, fun _ => ⟨r.tape r.head, ?_, ?_⟩⟩
      · simp [Machine.legal,ha]
      · intro i; split <;> simp [*]
    · refine ⟨Fin.cons r v, Fin.cons_zero .., ?_, ?_⟩
      · simpa only [← Fin.succ_last, Fin.cons_succ] using ha
      · intro i
        induction i using Fin.cases with
        | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hv] using h
        | succ i => simpa only [Fin.castSucc_succ, Fin.cons_succ] using hs i

def Can (c : OneTape.Cfg Q A) (k : ℕ) : Prop :=
  ∃ j ≤ k, ∃ d, M.Run c j d ∧ M.accept d.q = true

theorem can_succ (c : OneTape.Cfg Q A) (k : ℕ) :
    Can M c (k+1) ↔ M.accept c.q = true ∨ ∃ b, Can M (M.step c b) k := by
  constructor
  · rintro ⟨j,hj,d,h,ha⟩
    cases h with
    | nil => exact .inl ha
    | @cons _ b n _ h => exact .inr ⟨b,n,Nat.le_of_succ_le_succ hj,d,h,ha⟩
  · rintro (ha | ⟨b,j,hj,d,h,ha⟩)
    · exact ⟨0,Nat.zero_le _,c,.nil,ha⟩
    · exact ⟨j+1,Nat.succ_le_succ hj,d,.cons h,ha⟩

def Matches (r : Row s a T) (c : OneTape.Cfg Q A) : Prop :=
  state M e r.q = c.q ∧ r.head.val = c.pos ∧ ∀ i, symbol M f (r.tape i) = c.tape i.val

def advance (i : ℕ) (d : Fin 3) := if d = 0 then i - 1 else if d = 1 then i else i + 1

variable {M e f} {r u : Row s a T} {c : OneTape.Cfg Q A}

theorem legal_iff (h : Matches M e f r c) (ha : M.accept c.q ≠ true) (y : Fin (a+3)) :
    (machine M e f).legal r.q r.head (r.tape r.head) y u.q u.head = true ↔
      ∃ b d, M.move c.q (c.tape c.pos) b = (state M e u.q, symbol M f y, d) ∧
        u.head.val = advance c.pos d := by
  simp only [Machine.legal, machine, h.1, h.2.2, h.2.1, Bool.eq_false_iff.mpr ha,
    Bool.false_and, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨⟨b,hb⟩,hj⟩ | ⟨⟨b,hb⟩,hj⟩) | ⟨⟨b,hb⟩,hj⟩)
    · exact ⟨b,0,hb,hj⟩
    · exact ⟨b,1,hb,congrArg Fin.val hj |>.trans h.2.1⟩
    · exact ⟨b,2,hb,hj⟩
  · rintro ⟨b,d,hb,hj⟩
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · exact .inl (.inl ⟨⟨b,hb⟩,hj⟩)
    · exact .inl (.inr ⟨⟨b,hb⟩,Fin.ext (hj.trans h.2.1.symm)⟩)
    · exact .inr ⟨⟨b,hb⟩,hj⟩

theorem matches_step (h : Matches M e f r c) {b : Bool} {d : Fin 3} {y : Fin (a+3)}
    (hm : M.move c.q (c.tape c.pos) b = (state M e u.q, symbol M f y, d))
    (hj : u.head.val = advance c.pos d)
    (ht : ∀ i, u.tape i = if i = r.head then y else r.tape i) :
    Matches M e f u (M.step c b) := by
  unfold OneTape.step
  rw [hm]
  refine ⟨rfl,hj,fun i => ?_⟩
  simp only [ht, ← h.2.1, ← Fin.ext_iff, apply_ite (symbol M f), h.2.2]

/-- With k steps remaining the finite row has room for even k right moves.
    Tape cells beyond this row need not be represented. -/
theorem simulate {k : ℕ} (h : Matches M e f r c) (bound : c.pos + k ≤ T) :
    Path (machine M e f) r k ↔ Can M c k := by
  induction k generalizing r c with
  | zero =>
    constructor
    · rintro ⟨v,rfl,ha,_⟩
      exact ⟨0,le_rfl,c,.nil,by rw [← h.1]; exact ha⟩
    · rintro ⟨j,hj,d,hr,ha⟩
      obtain rfl := Nat.eq_zero_of_le_zero hj
      cases hr
      exact ⟨fun _ => r,rfl,by change M.accept (state M e r.q) = true; rw [h.1,ha],
        fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [path_succ, can_succ, show (machine M e f).accept r.q = M.accept c.q from
      congrArg M.accept h.1]
    by_cases ha : M.accept c.q = true
    · exact iff_of_true (.inl ha) (.inl ha)
    rw [or_iff_right ha, or_iff_right ha]
    have room (b : Bool) : (M.step c b).pos + k ≤ T := by
      simp only [OneTape.step]; split_ifs <;> omega
    constructor
    · rintro ⟨u,⟨y,hl,ht⟩,hp⟩
      obtain ⟨b,d,hm,hj⟩ := (legal_iff h ha y).mp hl
      exact ⟨b,(ih (matches_step h hm hj ht) (room b)).mp hp⟩
    · rintro ⟨b,hb⟩
      rcases hm : M.move c.q (c.tape c.pos) b with ⟨q,x,d⟩
      let y := (f x).succ.succ.succ
      let j : Pos T := ⟨advance c.pos d, by unfold advance; split_ifs <;> omega⟩
      let u : Row s a T := ⟨(e q).succ, j, fun i => if i = r.head then y else r.tape i⟩
      have move : M.move c.q (c.tape c.pos) b = (state M e u.q, symbol M f y, d) := by
        simp [hm, u, state, symbol, y]
      exact ⟨u,⟨y,(legal_iff h ha y).mpr ⟨b,d,move,rfl⟩,fun _ => rfl⟩,
        (ih (matches_step h move rfl (fun _ => rfl)) (room b)).mpr hb⟩

end
end SignedBridge

open SignedBridge

/-- A fixed finite signed-repair table preserves acceptance at every clock,
    including the empty input and a zero-step computation. -/
public theorem to_signed {Q A : Type} [Finite Q] [Finite A] (M : OneTape Q A) :
    ∃ s a, ∃ N : Machine s a, ∀ n (w : Word n) t, N.Accepts w t ↔ M.Accepts (List.ofFn w) t := by
  obtain ⟨s,⟨e⟩⟩ := Finite.exists_equiv_fin Q
  obtain ⟨a,⟨f⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨s,a,machine M e f,fun n w t => ?_⟩
  rw [path_iff]
  apply simulate (c := M.initial (List.ofFn w))
  · refine ⟨rfl,rfl,fun i => ?_⟩
    simp only [Machine.initial, OneTape.initial, List.getElem?_ofFn]
    split
    · rename_i hi
      cases w ⟨i.val,hi⟩ <;> rfl
    · rfl
  · exact Nat.zero_add t |>.le

/-- The clocks used by the signed tableau dominate every syntactic polynomial. -/
public theorem poly_clock {p : ℕ → ℕ} (hp : Poly p) : ∃ d, ∀ n, p n ≤ clock d n := by
  unfold clock
  induction hp with
  | const c =>
    exact ⟨c,fun n => Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by omega : 2 ≤ n+2) c).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ c)))⟩
  | arg => exact ⟨0,fun n => by simp⟩
  | add _ _ hf hg =>
    obtain ⟨d,hd⟩ := hf
    obtain ⟨e,he⟩ := hg
    refine ⟨max d e + 1,fun n => ?_⟩
    have h₁ := (hd n).trans (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_left d e)))
    have h₂ := (he n).trans (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_right d e)))
    rw [Nat.pow_succ]
    exact (Nat.add_le_add h₁ h₂).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  | mul _ _ hf hg =>
    obtain ⟨d,hd⟩ := hf
    obtain ⟨e,he⟩ := hg
    refine ⟨d+1+e,fun n => ?_⟩
    rw [Nat.add_assoc (d+1), Nat.pow_add]
    exact Nat.mul_le_mul (hd n) (he n)
  | pow _ k hf =>
    obtain ⟨d,hd⟩ := hf
    refine ⟨(d+1)*k,fun n => ?_⟩
    apply le_trans _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (hd n) k

end Multi.TM
