module

public import MachineLang
public import RepairNP

@[expose] public section
namespace Multi.Exec
open Finset
open SignedRepair (Poly)

/-- Natural semantics for a deterministic word machine. Each instruction returns
    its register and the number of steps taken. Only these recursive equations
    give an execution; programs cannot construct a result or inspect a clock. -/
abbrev Result := ℕ × ℕ

/-- Bounded left-to-right scan. Charge one loop step per update and one on exit. -/
def scan {α : Type} (z : α) (step : ℕ → α → α × ℕ) : ℕ → α × ℕ
  | 0 => (z,1)
  | t+1 =>
    let (v,k) := scan z step t
    let (w,l) := step t v
    (w,k+l+1)

/-- Shift a one only if it fits, otherwise return the cap. -/
def satShift (a b : ℕ) := if Nat.log 2 b < a then b else 2^a % (b+1)

theorem shift_correct (a b : ℕ) : satShift a b = min (2^a) b := by
  by_cases hz : b = 0
  · simp [satShift,hz,Nat.mod_one]
  unfold satShift
  split
  · rename_i h
    exact (min_eq_right ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le.trans
      (Nat.pow_le_pow_right (by decide) h))).symm
  · rename_i h
    have le := (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h)).trans (Nat.pow_log_le_self 2 hz)
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le le), min_eq_left le]

def tally (body : Env → Result) (ρ : Env) (i acc : ℕ) : Result :=
  let (v,k) := body (push (fun _ => i) ρ)
  (acc + if v ≠ 0 then 1 else 0, k+1)

def appendCell (body : Env → Result) (ρ : Env) (b i : ℕ) (mem : ℕ → ℕ) : (ℕ → ℕ) × ℕ :=
  let (v,k) := body (push (fun _ => i) (push mem ρ))
  (fun j => Nat.casesOn j (min v b) mem, k+1)

def Expr.run : Expr → Env → Result
  | .lit n, _ => (n,1)
  | .read p i, ρ => let (v,k) := i.run ρ; (ρ p v,k+1)
  | .drop e, ρ => let (v,k) := e.run (fun j => ρ (j+1)); (v,k+1)
  | .swap e, ρ => let (v,k) := e.run (fun j => ρ (Equiv.swap 0 1 j)); (v,k+1)
  | .op f a b, ρ =>
    let (u,k) := a.run ρ
    let (v,l) := b.run ρ
    (f.apply u v,k+l+1)
  | .pow2 a b, ρ =>
    let (u,k) := a.run ρ
    let (v,l) := b.run ρ
    (satShift u v,k+l+1)
  | .count n body, ρ =>
    let (u,k) := n.run ρ
    let (v,l) := scan 0 (tally body.run ρ) u
    (v,k+l+1)
  | .tab n b body i, ρ =>
    let (u,k) := n.run ρ
    let (w,l) := b.run ρ
    let (mem,t) := scan (fun _ => 0) (appendCell body.run ρ w) u
    let (j,r) := i.run ρ
    (mem j,k+l+t+r+1)

private theorem tally_eq (body : Expr) (ρ : Env) (h : ∀ η, (body.run η).1 = body.eval η) (n : ℕ) :
    (scan 0 (tally body.run ρ) n).1 =
    (univ.filter fun i : Fin n => body.eval (push (fun _ => i.val) ρ) ≠ 0).card := by
  let p := fun i => body.eval (push (fun _ => i) ρ) ≠ 0
  have aux : (scan 0 (tally body.run ρ) n).1 = ((range n).filter p).card := by
    induction n with
    | zero => simp [scan]
    | succ n ih =>
      simp only [scan,tally,ih,h,range_add_one,filter_insert]
      change _ + (if p n then 1 else 0) = _
      by_cases hn : p n <;> simp [hn]
  rw [aux]
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi; exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h' => Fin.ext h'
  · intro i hi
    obtain ⟨hr,hp⟩ := mem_filter.mp hi
    exact ⟨⟨i,mem_range.mp hr⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

private theorem cells_eq (body : Expr) (ρ : Env) (h : ∀ η, (body.run η).1 = body.eval η) (b n : ℕ) :
    (scan (fun _ => 0) (appendCell body.run ρ b) n).1 = history body.eval ρ b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scan,appendCell,history,ih,h]

theorem Expr.correct (e : Expr) (ρ : Env) : (e.run ρ).1 = e.eval ρ := by
  induction e generalizing ρ with
  | count n body hn hb => simp only [run,eval,hn,tally_eq body ρ hb]
  | tab n b body i hn hc hb hi => simp only [run,eval,hn,hc,hi,cells_eq body ρ hb]
  | _ => simp_all only [run,eval,shift_correct]

def Small (ρ : Env) (m : ℕ) : Prop := ∀ j i, ρ j i ≤ m

theorem Small.push {ρ : Env} {m : ℕ} {v : ℕ → ℕ} (h : Small ρ m) (hv : ∀ i, v i ≤ m) :
    Small (Exec.push v ρ) m := by
  intro j i; cases j with
  | zero => exact hv i
  | succ j => exact h j i

theorem Small.mono {ρ : Env} {m k : ℕ} (h : Small ρ m) (le : m ≤ k) : Small ρ k :=
  fun j i => (h j i).trans le

private theorem scan_bound {α : Type} (z : α) (step : ℕ → α → α × ℕ) (inv : ℕ → α → Prop)
    (n c : ℕ) (hz : inv 0 z)
    (hs : ∀ i, i < n → ∀ v, inv i v → inv (i+1) (step i v).1 ∧ (step i v).2 ≤ c) :
    inv n (scan z step n).1 ∧ (scan z step n).2 ≤ 1+n*(c+1) := by
  induction n with
  | zero => simpa [scan]
  | succ n ih =>
    obtain ⟨hv,hk⟩ := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    obtain ⟨hw,hl⟩ := hs n (Nat.lt_succ_self n) _ hv
    simp only [scan,Nat.succ_mul]
    exact ⟨hw,by omega⟩

private theorem op_bound (f : Op) {a b m n : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    f.apply a b ≤ m+n+m*n+1 := by
  cases f <;> simp only [Op.apply]
  · omega
  · omega
  · exact (Nat.mul_le_mul ha hb).trans (by omega)
  · exact (Nat.div_le_self ..).trans (by omega)
  · exact (Nat.mod_le ..).trans (by omega)
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · exact (Nat.log_le_self ..).trans (by omega)

/-- For a fixed program, both the result and elapsed steps have polynomial
    majorants. The induction applies also to every intermediate instruction:
    in particular the word bound does not rely on correctness of the program. -/
theorem Expr.polynomial (e : Expr) {p : ℕ → ℕ} (hp : Poly p) :
    ∃ q, Poly q ∧ ∀ x ρ, Small ρ (p x) → (e.run ρ).1 ≤ q x ∧ (e.run ρ).2 ≤ q x := by
  induction e generalizing p with
  | lit n => exact ⟨_,.const (n+1),fun _ _ _ => ⟨Nat.le_succ _,Nat.succ_pos _⟩⟩
  | read j i ih =>
    obtain ⟨q,hq,H⟩ := ih hp
    refine ⟨_,(hp.add hq).add (.const 1),fun x ρ h => ?_⟩
    simp only [run]
    exact ⟨(h j _).trans (by omega), Nat.add_le_add_right ((H x ρ h).2.trans (Nat.le_add_left ..)) _⟩
  | drop e ih =>
    obtain ⟨q,hq,H⟩ := ih hp
    refine ⟨_,hq.add (.const 1),fun x ρ h => ?_⟩
    obtain ⟨hv,ht⟩ := H x (fun j => ρ (j+1)) (fun j => h (j+1))
    simp only [run]; constructor <;> omega
  | swap e ih =>
    obtain ⟨q,hq,H⟩ := ih hp
    refine ⟨_,hq.add (.const 1),fun x ρ h => ?_⟩
    obtain ⟨hv,ht⟩ := H x (fun j => ρ (Equiv.swap 0 1 j)) (fun j => h _)
    simp only [run]; constructor <;> omega
  | op f a b ia ib =>
    obtain ⟨q,hq,H⟩ := ia hp
    obtain ⟨r,hr,G⟩ := ib hp
    refine ⟨_,((hq.add hr).add (hq.mul hr)).add (.const 1),fun x ρ h => ?_⟩
    obtain ⟨ha,ta⟩ := H x ρ h
    obtain ⟨hb,tb⟩ := G x ρ h
    simp only [run]; exact ⟨op_bound f ha hb,by omega⟩
  | pow2 a b ia ib =>
    obtain ⟨q,hq,H⟩ := ia hp
    obtain ⟨r,hr,G⟩ := ib hp
    refine ⟨_,(hq.add hr).add (.const 1),fun x ρ h => ?_⟩
    obtain ⟨_,ta⟩ := H x ρ h
    obtain ⟨hb,tb⟩ := G x ρ h
    simp only [run,shift_correct]; constructor <;> omega
  | count n body hn ih =>
    obtain ⟨q,hq,H⟩ := hn hp
    obtain ⟨r,hr,G⟩ := ih (hp.add hq)
    refine ⟨_,(hq.add (hq.mul (hr.add (.const 2)))).add (.const 2),fun x ρ h => ?_⟩
    obtain ⟨hn,tn⟩ := H x ρ h
    have aux := scan_bound 0 (tally body.run ρ) (fun i acc => acc ≤ i) (n.run ρ).1
      (r x+1) le_rfl (by
        intro i hi v hv
        have ht := (G x (push (fun _ => i) ρ) ((h.mono (Nat.le_add_right ..)).push (fun _ => by omega))).2
        simp only [tally]; constructor
        · split <;> omega
        · omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at aux
    have hm := Nat.mul_le_mul_right (r x+2) hn
    simp only [run]; constructor <;> omega
  | tab n b body i inum ib ih ii =>
    obtain ⟨q,hq,H⟩ := inum hp
    obtain ⟨r,hr,G⟩ := ib hp
    obtain ⟨s,hs,J⟩ := ii hp
    obtain ⟨t,ht,K⟩ := ih ((hp.add hq).add hr)
    refine ⟨_,((((hq.add hr).add hs).add (hq.mul (ht.add (.const 2)))).add (.const 2)),
      fun x ρ h => ?_⟩
    obtain ⟨hn,tn⟩ := H x ρ h
    obtain ⟨hb,tb⟩ := G x ρ h
    have ti := (J x ρ h).2
    obtain ⟨hm,tm⟩ := scan_bound (fun _ => 0) (appendCell body.run ρ (b.run ρ).1)
      (fun _ mem => ∀ j, mem j ≤ r x) (n.run ρ).1 (t x+1) (fun _ => Nat.zero_le _) (by
        intro k hk mem inv
        have hρ : Small ρ (p x + q x + r x) := h.mono (by omega)
        have hu := (K x (push (fun _ => k) (push mem ρ))
          ((hρ.push (fun j => (inv j).trans (by omega))).push (fun _ => by omega))).2
        simp only [appendCell]; constructor
        · intro j; cases j with
          | zero => exact (min_le_right ..).trans hb
          | succ j => exact inv j
        · omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at tm
    have hl := Nat.mul_le_mul_right (t x+2) hn
    simp only [run]; exact ⟨(hm _).trans (by omega),by omega⟩

end Multi.Exec
