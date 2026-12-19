module

public import TMArith
public import TMTable

@[expose] public section
namespace Multi.TM
open Multi.Exec Finset

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {ρ : X → Env}
  {f : X → Bits} {a n b : X → ℕ}

theorem C.prefix (h : C m Γ f) {u : X → Store} {k : ℕ} (hu : ∀ x, (u x).length = k) :
    C m (fun x => u x ++ Γ x) f := by
  induction k generalizing u with
  | zero =>
    have he : ∀ x, u x = [] := fun x => List.length_eq_zero_iff.mp (hu x)
    simpa only [he, List.nil_append] using h
  | succ k ih =>
    have ht := ih (u := fun x => (u x).tail) (by intro x; simp [hu])
    have he : (fun x => (u x).head?.getD [] :: ((u x).tail ++ Γ x)) =
        (fun x => u x ++ Γ x) := by
      funext x
      have hx := hu x
      cases hx' : u x with
      | nil => simp [hx'] at hx
      | cons => rfl
    rw [← he]
    exact ht.skip _

theorem U.prefix (h : U m Γ a) {u : X → Store} {k : ℕ} (hu : ∀ x, (u x).length = k) :
    U m (fun x => u x ++ Γ x) a := h.bits.prefix hu

/-- A port can be read at any computable address, including one calculated
    in a nested loop with a fixed number of extra stack registers. -/
def Ports (m : X → ℕ) (Γ : X → Store) (ρ : X → Env) : Prop :=
  ∀ ⦃Y : Type⦄ (r : Y → X) (k : ℕ) (u : Y → Store) (_ : ∀ y, (u y).length = k)
    (j : ℕ) (i : Y → ℕ), U (fun y => m (r y)) (fun y => u y ++ Γ (r y)) i →
      U (fun y => m (r y)) (fun y => u y ++ Γ (r y)) (fun y => ρ (r y) j (i y))

theorem Ports.pushConst (h : Ports m Γ ρ) (ha : U m Γ a) :
    Ports m Γ (fun x => push (fun _ => a x) (ρ x)) := by
  intro Y r k u hu j i hi
  cases j with
  | zero => exact (ha.pull r).prefix hu
  | succ j => exact h r k u hu j i hi

private theorem Ports.up (h : Ports m Γ ρ) (s : X → Bits) (v : X → ℕ → Bits) :
    Ports (fun y : StepsOf s => m y.1) (frame Γ s v) (fun y => ρ y.1) := by
  intro Y r k u hu j i hi
  let w := fun y => u y ++ [v (r y).1 (r y).2, (s (r y).1).drop (r y).2, unary (r y).2]
  have hw : ∀ y, (w y).length = k + 3 := by intro y; simp [w, hu]
  have he : (fun y => w y ++ Γ (r y).1) = (fun y => u y ++ frame Γ s v (r y)) := by
    funext y; simp [w, frame]
  rw [← he] at hi ⊢
  exact h (fun y => (r y).1) _ w hw j i hi

private def Compiles (e : Expr) : Prop :=
  ∀ {Y : Type} {m : Y → ℕ} {Γ : Y → Store} {ρ : Y → Env},
    Ports m Γ ρ → U m Γ (fun y => e.eval (ρ y))

private def hits (body : Expr) (η : Env) (t : ℕ) : ℕ :=
  ((range t).filter fun i => body.eval (push (fun _ => i) η) ≠ 0).card

private theorem hits_succ (body : Expr) (η : Env) (t : ℕ) :
    hits body η (t+1) = hits body η t +
      (if 0 < body.eval (push (fun _ => t) η) then 1 else 0) := by
  unfold hits
  rw [range_add_one, filter_insert]
  by_cases ht : body.eval (push (fun _ => t) η) ≠ 0 <;> simp [Nat.pos_iff_ne_zero, ht]

private theorem hits_fin (body : Expr) (η : Env) (t : ℕ) :
    hits body η t = (univ.filter fun i : Fin t => body.eval (push (fun _ => i.val) η) ≠ 0).card := by
  symm
  apply card_bij (fun i _ => i.val)
  · intro i hi; exact mem_filter.mpr ⟨mem_range.mpr i.isLt, (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ he => Fin.ext he
  · intro i hi
    obtain ⟨hr, hp⟩ := mem_filter.mp hi
    exact ⟨⟨i, mem_range.mp hr⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

private theorem count_term (h : Ports m Γ ρ) (hn : U m Γ n) {body : Expr}
    (hb : Compiles body) : U m Γ (fun x => hits body (ρ x) (n x)) := by
  let s := fun x => unary (n x)
  let v := fun x t => unary (hits body (ρ x) t)
  have hs : C m Γ s := hn.bits
  have hz : C m Γ (fun x => v x 0) := by
    simpa only [v, hits, range_zero, filter_empty, card_empty, unary, List.replicate_zero]
      using (C.nil (m := m) (Γ := Γ))
  have ha : U (fun y : StepsOf s => m y.1) (frame Γ s v)
      (fun y => hits body (ρ y.1) y.2.val) := by
    apply C.acc s v
    apply (hs.bound.pull (fun y : StepsOf s => y.1)).mono
    intro y
    rw [show (v y.1 y.2).length = hits body (ρ y.1) y.2.val from unary_length _]
    exact (card_filter_le _ _).trans ((card_range _).le.trans y.2.isLt.le)
  have ht := hb ((h.up s v).pushConst (hs.idx v))
  have step := ha.op ((U.const 0).op ht .lt) .add
  refine (hs.fold v hz ?_).congr ?_
  · exact step.bits.congr fun y => congrArg unary (hits_succ body (ρ y.1) y.2.val).symm
  · intro x; simp only [s, v, unary_length]

/-- The finite prefix of the history, newest first. Missing entries read as zero. -/
private def rows (body : Expr) (η : Env) (cap : ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 => min (body.eval (push (fun _ => t) (push (history body.eval η cap t) η))) cap ::
      rows body η cap t

private theorem rows_read (body : Expr) (η : Env) (cap t i : ℕ) :
    (rows body η cap t)[i]?.getD 0 = history body.eval η cap t i := by
  induction t generalizing i with
  | zero => simp [rows, history]
  | succ t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem rows_bound (body : Expr) (η : Env) (cap t : ℕ) :
    (pack (rows body η cap t)).length ≤ t * (cap + 1) := by
  have hl : (rows body η cap t).length = t := by
    induction t with
    | zero => rfl
    | succ t ih => simp [rows, ih]
  refine (pack_bound _ cap ?_).trans (by rw [hl])
  clear hl
  induction t with
  | zero => simp [rows]
  | succ t ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact min_le_right ..
    · exact ih i hmem

private theorem Ports.pushRows (h : Ports m Γ ρ) {body : Expr}
    (hc : C m Γ (fun x => pack (rows body (ρ x) (b x) (n x)))) :
    Ports m Γ (fun x => push (history body.eval (ρ x) (b x) (n x)) (ρ x)) := by
  intro Y r k u hu j i hi
  cases j with
  | zero =>
    exact (((hc.pull r).prefix hu).unpack hi).congr fun _ => rows_read ..
  | succ j => exact h r k u hu j i hi

private theorem table_term (h : Ports m Γ ρ) (hn : U m Γ n) (hc : U m Γ b)
    {body : Expr} (hb : Compiles body) (hi : U m Γ a) :
    U m Γ (fun x => history body.eval (ρ x) (b x) (n x) (a x)) := by
  let s := fun x => unary (n x)
  let v := fun x t => pack (rows body (ρ x) (b x) t)
  have hs : C m Γ s := hn.bits
  have hz : C m Γ (fun x => v x 0) := by
    simpa only [v, rows, pack_nil] using (C.nil (m := m) (Γ := Γ))
  have ha := C.acc s v (m := m) (Γ := Γ) (by
    apply ((hs.bound.mul (hc.bound.add (Bound.const 1))).pull (fun y : StepsOf s => y.1)).mono
    intro y
    exact (rows_bound body (ρ y.1) (b y.1) y.2.val).trans (Nat.mul_le_mul_right _ y.2.isLt.le))
  have ht := hb (((h.up s v).pushRows (body := body) (b := fun y => b y.1)
    (n := fun y => y.2.val) ha).pushConst (hs.idx v))
  have step := C.pack_cons (l := fun y : StepsOf s => rows body (ρ y.1) (b y.1) y.2.val)
    ha (ht.min (hc.up s v))
  have result := hs.fold v hz step
  refine (C.unpack (l := fun x => rows body (ρ x) (b x) (s x).length) result hi).congr ?_
  intro x
  rw [rows_read, show (s x).length = n x from unary_length _]

theorem eval_term (h : Ports m Γ ρ) (e : Expr) : U m Γ (fun x => e.eval (ρ x)) := by
  induction e generalizing X with
  | lit k => exact U.const k
  | read j i ih => exact h id 0 (fun _ => []) (fun _ => rfl) j _ (ih h)
  | drop e ih =>
    exact ih (ρ := fun x j => ρ x (j+1)) fun ⦃_⦄ r k u hu j => h r k u hu (j+1)
  | swap e ih =>
    exact ih (ρ := fun x j => ρ x (Equiv.swap 0 1 j))
      fun ⦃_⦄ r k u hu j => h r k u hu (Equiv.swap 0 1 j)
  | op op a b ha hb => exact (ha h).op (hb h) op
  | pow2 a b ha hb => exact (ha h).pow2 (hb h)
  | count n body hn hb =>
    exact (count_term h (hn h) (body := body) @hb).congr fun _ => hits_fin ..
  | tab n b body i hn hc hb hi =>
    exact table_term h (hn h) (hc h) (body := body) @hb (hi h)

end Multi.TM
