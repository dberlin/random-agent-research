module

public import Execution

@[expose] public section
namespace Multi.Exec
open SignedRepair (Poly)

/-- Words read and written by each instruction. The loop frames are exactly
    those of `run`, including the running count and the clipped table entries.
    This trace is for accounting only; the program cannot read it. -/
def Expr.words : Expr → Env → List ℕ
  | .lit n, _ => [n]
  | .read p i, ρ => p :: (i.run ρ).1 :: (Expr.run (.read p i) ρ).1 :: i.words ρ
  | .drop e, ρ => (Expr.run (.drop e) ρ).1 :: e.words (fun j => ρ (j+1))
  | .swap e, ρ => (Expr.run (.swap e) ρ).1 :: e.words (fun j => ρ (Equiv.swap 0 1 j))
  | .op f a b, ρ => (a.run ρ).1 :: (b.run ρ).1 :: (Expr.run (.op f a b) ρ).1 ::
      (a.words ρ ++ b.words ρ)
  | .pow2 a b, ρ => (a.run ρ).1 :: (b.run ρ).1 :: (Expr.run (.pow2 a b) ρ).1 ::
      (a.words ρ ++ b.words ρ)
  | .count n body, ρ =>
    let t := (n.run ρ).1
    t :: (Expr.run (.count n body) ρ).1 :: (n.words ρ ++ (List.range t).flatMap fun i =>
      let η := push (fun _ => i) ρ
      let acc := (scan 0 (tally body.run ρ) i).1
      i :: acc :: (body.run η).1 :: (tally body.run ρ i acc).1 :: body.words η)
  | .tab n b body j, ρ =>
    let t := (n.run ρ).1
    let cap := (b.run ρ).1
    t :: cap :: (j.run ρ).1 :: (Expr.run (.tab n b body j) ρ).1 ::
      (n.words ρ ++ b.words ρ ++ j.words ρ ++ (List.range t).flatMap fun i =>
        let mem := (scan (fun _ => 0) (appendCell body.run ρ cap) i).1
        let η := push (fun _ => i) (push mem ρ)
        i :: cap :: (body.run η).1 :: min (body.run η).1 cap :: body.words η)

def Writer.words (w : Writer) (ρ : Env) :=
  let t := (w.length.run ρ).1
  t :: (w.length.words ρ ++ (List.range t).flatMap fun i =>
    let η := push (fun _ => i) ρ
    i :: (w.bit.run η).1 :: 1 :: w.bit.words η)

def bitCost (l : List ℕ) := (l.map fun n => Nat.log 2 n + 1).sum

/-- A stronger aggregate majorant, counting each word in unary. -/
private def mass (l : List ℕ) := (l.map (· + 1)).sum

private theorem covers (l : List ℕ) : bitCost l ≤ mass l ∧ ∀ n ∈ l, n ≤ mass l := by
  induction l with
  | nil => simp [bitCost,mass]
  | cons a l ih =>
    have hm : mass (a :: l) = a + 1 + mass l := by simp [mass]
    have hb : bitCost (a :: l) = Nat.log 2 a + 1 + bitCost l := by simp [bitCost]
    rw [hm,hb]
    constructor
    · exact Nat.add_le_add (Nat.add_le_add_right (Nat.log_le_self ..) _) ih.1
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | h
      · omega
      · exact (ih.2 n h).trans (Nat.le_add_left ..)

private def Bounded (p : ℕ → ℕ) (a : Env → ℕ) :=
  ∃ q, Poly q ∧ ∀ x ρ, Small ρ (p x) → a ρ ≤ q x

private def Charged (p : ℕ → ℕ) (l : Env → List ℕ) := Bounded p (fun ρ => mass (l ρ))

variable {p : ℕ → ℕ} {l r : Env → List ℕ} {a : Env → ℕ}

private theorem value (hp : Poly p) (e : Expr) : Bounded p (fun ρ => (e.run ρ).1) := by
  obtain ⟨q,hq,H⟩ := e.polynomial hp
  exact ⟨q,hq,fun x ρ h => (H x ρ h).1⟩

private theorem constant (p : ℕ → ℕ) (k : ℕ) : Bounded p (fun _ => k) :=
  ⟨_,.const k,fun _ _ _ => le_rfl⟩

private theorem Charged.cons (ha : Bounded p a) (hl : Charged p l) :
    Charged p (fun ρ => a ρ :: l ρ) := by
  obtain ⟨f,hf,F⟩ := ha
  obtain ⟨g,hg,G⟩ := hl
  refine ⟨_,(hf.add (.const 1)).add hg,fun x ρ h => ?_⟩
  exact Nat.add_le_add (Nat.add_le_add_right (F x ρ h) _) (G x ρ h)

private theorem Charged.append (hl : Charged p l) (hr : Charged p r) :
    Charged p (fun ρ => l ρ ++ r ρ) := by
  obtain ⟨f,hf,F⟩ := hl
  obtain ⟨g,hg,G⟩ := hr
  refine ⟨_,hf.add hg,fun x ρ h => ?_⟩
  simpa [mass] using Nat.add_le_add (F x ρ h) (G x ρ h)

private theorem Charged.reindex (hl : Charged p l) (f : ℕ → ℕ) :
    Charged p (fun ρ => l (fun i => ρ (f i))) := by
  obtain ⟨q,hq,H⟩ := hl
  exact ⟨q,hq,fun x ρ h => H x _ (fun i => h (f i))⟩

private theorem scan_mass (n m : ℕ) (f : ℕ → List ℕ) (h : ∀ i < n, mass (f i) ≤ m) :
    mass ((List.range n).flatMap f) ≤ n*m := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have b := Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))
    simpa [mass,List.range_succ,Nat.succ_mul] using b

private theorem tally_le (e : Expr) (ρ : Env) (i : ℕ) : (scan 0 (tally e.run ρ) i).1 ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [scan,tally]; split <;> omega

private theorem cells_le (e : Expr) (ρ : Env) (b i : ℕ) :
    ∀ j, (scan (fun _ => 0) (appendCell e.run ρ b) i).1 j ≤ b := by
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih =>
    intro j; cases j with
    | zero => exact min_le_right ..
    | succ j => exact ih j

private theorem trace_bound (e : Expr) (hp : Poly p) : Charged p e.words := by
  induction e generalizing p with
  | lit n => exact ⟨_,.const (n+1),fun _ _ _ => by simp [mass,Expr.words]⟩
  | read j i ih =>
    exact Charged.cons (constant p j) (Charged.cons (value hp i)
      (Charged.cons (value hp (.read j i)) (ih hp)))
  | drop e ih => exact Charged.cons (value hp (.drop e)) ((ih hp).reindex (· + 1))
  | swap e ih => exact Charged.cons (value hp (.swap e)) ((ih hp).reindex (Equiv.swap 0 1))
  | op f a b ha hb =>
    exact Charged.cons (value hp a) (Charged.cons (value hp b)
      (Charged.cons (value hp (.op f a b)) ((ha hp).append (hb hp))))
  | pow2 a b ha hb =>
    exact Charged.cons (value hp a) (Charged.cons (value hp b)
      (Charged.cons (value hp (.pow2 a b)) ((ha hp).append (hb hp))))
  | count n body hn ih =>
    simp only [Expr.words]
    refine Charged.cons (value hp n) (Charged.cons (value hp (.count n body))
      ((hn hp).append ?_))
    obtain ⟨q,hq,H⟩ := value hp n
    obtain ⟨r,hr,R⟩ := value (hp.add hq) body
    obtain ⟨g,hg,G⟩ := ih (hp.add hq)
    refine ⟨_,hq.mul ((((hq.mul (.const 3)).add hr).add hg).add (.const 5)),fun x ρ h => ?_⟩
    refine le_trans (scan_mass _ _ _ ?_) (Nat.mul_le_mul_right _ (H x ρ h))
    intro i hi
    have hq' := H x ρ h
    dsimp only at hq'
    have he : Small (push (fun _ => i) ρ) (p x + q x) :=
      (h.mono (Nat.le_add_right ..)).push (fun _ => by omega)
    have hv := R x _ he
    have hw := G x _ he
    dsimp only at hv
    have ha := tally_le body ρ i
    simp only [mass,List.map_cons,List.sum_cons,tally] at hw ⊢
    split <;> omega
  | tab n b body j hn hb ih hj =>
    simp only [Expr.words]
    refine Charged.cons (value hp n) (Charged.cons (value hp b) (Charged.cons (value hp j)
      (Charged.cons (value hp (.tab n b body j)) ((((hn hp).append (hb hp)).append (hj hp)).append ?_))))
    obtain ⟨q,hq,H⟩ := value hp n
    obtain ⟨c,hc,C⟩ := value hp b
    obtain ⟨r,hr,R⟩ := value ((hp.add hq).add hc) body
    obtain ⟨g,hg,G⟩ := ih ((hp.add hq).add hc)
    refine ⟨_,hq.mul ((((hq.add (hc.mul (.const 2))).add hr).add hg).add (.const 4)),fun x ρ h => ?_⟩
    refine le_trans (scan_mass _ _ _ ?_) (Nat.mul_le_mul_right _ (H x ρ h))
    intro i hi
    have hq' := H x ρ h
    have hc' := C x ρ h
    dsimp only at hq' hc'
    have hρ : Small ρ (p x + q x + c x) := h.mono (by omega)
    have hm := hρ.push (fun j => (cells_le body ρ (b.run ρ).1 i j).trans (by omega))
    have he := hm.push (v := fun _ => i) (fun _ => by omega)
    have hv := R x _ he
    have hw := G x _ he
    dsimp only at hv
    simp only [mass,List.map_cons,List.sum_cons] at hw ⊢
    omega

private theorem charges {w : Env → List ℕ} (h : Charged p w) :
    ∃ q, Poly q ∧ ∀ x ρ, Small ρ (p x) → bitCost (w ρ) ≤ q x ∧ ∀ n ∈ w ρ, n ≤ q x := by
  obtain ⟨q,hq,H⟩ := h
  exact ⟨q,hq,fun x ρ hρ => ⟨(covers _).1.trans (H x ρ hρ),fun n hn =>
    ((covers _).2 n hn).trans (H x ρ hρ)⟩⟩

/-- The sum of operand and result bit lengths, and every individual word
    (including read addresses), are polynomially bounded throughout execution. -/
theorem Expr.bit_polynomial (e : Expr) (hp : Poly p) :
    ∃ q, Poly q ∧ ∀ x ρ, Small ρ (p x) → bitCost (e.words ρ) ≤ q x ∧ ∀ n ∈ e.words ρ, n ≤ q x :=
  charges (trace_bound e hp)

theorem Writer.bit_polynomial (w : Writer) (hp : Poly p) :
    ∃ q, Poly q ∧ ∀ x ρ, Small ρ (p x) → bitCost (w.words ρ) ≤ q x ∧ ∀ n ∈ w.words ρ, n ≤ q x := by
  apply charges
  unfold Writer.words
  refine Charged.cons (value hp w.length) ((trace_bound w.length hp).append ?_)
  obtain ⟨q,hq,H⟩ := value hp w.length
  obtain ⟨r,hr,R⟩ := value (hp.add hq) w.bit
  obtain ⟨g,hg,G⟩ := trace_bound w.bit (hp.add hq)
  refine ⟨_,hq.mul (((hq.add hr).add hg).add (.const 4)),fun x ρ h => ?_⟩
  refine le_trans (scan_mass _ _ _ ?_) (Nat.mul_le_mul_right _ (H x ρ h))
  intro i hi
  have hq' := H x ρ h
  dsimp only at hq'
  have he : Small (push (fun _ => i) ρ) (p x + q x) :=
    (h.mono (Nat.le_add_right ..)).push (fun _ => by omega)
  have hv := R x _ he
  have hw := G x _ he
  dsimp only at hv
  simp only [mass,List.map_cons,List.sum_cons] at hw ⊢
  omega

end Multi.Exec
