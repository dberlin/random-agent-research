module
public import MixtureList

@[expose] public section
namespace Adjacent.Mixture
open Machine
variable {X Y : World} {a b : X → ℕ} {w : X → Tape}

/-- A dynamic number can be used wherever a printer index can, by taking a
bounded disjunction and checking the guessed index before its first use. -/
theorem D.graph (bound : V b) (le : ∀ x, a x ≤ b x)
    (test : ∀ ⦃Y : World⦄ (p : Hom Y X) {i : Y → ℕ}, V i → R (fun y => a (p y) = i y)) : D a := by
  intro Y p P k
  have h := R.ex (Q := fun y i => a (p y) = i.val ∧ P y) ((p.var bound).add (V.const 1)) (by
    intro Z q i v
    apply R.guard (test (p.comp q) v)
    intro W u e
    have eq : (fun z => a (p (q (u z)))) = (fun z => (i (u z)).val) := funext e
    exact k (q.comp u) (show V (fun z => a (p (q (u z)))) by rw [eq]; exact u.var v))
  exact h.congr fun y => ⟨fun ⟨_,_,hp⟩ => hp,fun hp =>
    ⟨⟨_,Nat.lt_succ_of_le (le (p y))⟩,rfl,hp⟩⟩

def mark (n : ℕ) (t : Tape) := Nat.findGreatest (fun i => t i = true) n

theorem Bits.marked (hn : V a) (h : Bits w) : D (fun x => mark (a x) (w x)) := by
  apply D.graph hn (fun _ => Nat.findGreatest_le _)
  intro Y p i v
  have cond := (v.zero.or (h p v true))
  have tail := R.all (Q := fun y j => j.val ≤ i y ∨ w (p y) j.val = false)
    ((p.var hn).add (V.const 1)) (by
      intro Z q j u
      exact (u.le (q.var v)).or (h (p.comp q) u false))
  apply (((v.le (p.var hn)).and (cond.and tail))).congr
  intro y
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨le,hc,ht⟩
    refine ⟨le,fun ne => hc.resolve_left ne,?_⟩
    intro n gt hle
    have bad := (ht ⟨n,Nat.lt_succ_of_le hle⟩).resolve_left (not_le.mpr gt)
    exact Bool.eq_false_iff.mp bad
  rintro ⟨le,hc,ht⟩
  refine ⟨le,or_iff_not_imp_left.mpr hc,fun j => ?_⟩
  exact or_iff_not_imp_left.mpr fun hl => Bool.eq_false_iff.mpr
    (ht (lt_of_not_ge hl) (Nat.le_of_lt_succ j.isLt))

def row (cap : ℕ) (t : Tape) (i : ℕ) := List.ofFn
  (front (mark cap (fun k => t (Nat.pair i (Nat.pair 0 k))))
    (fun k => t (Nat.pair i (Nat.pair 1 k))))

def record (f : ℕ → List Bool) (i : ℕ) : Bool :=
  let z := i.unpair
  let u := z.2.unpair
  if u.1 = 0 then decide ((f z.1).length = u.2) else atBit (f z.1) u.2

theorem row_record {cap i : ℕ} {f : ℕ → List Bool} (h : (f i).length ≤ cap) :
    row cap (record f) i = f i := by
  have len : mark cap (fun j => record f (Nat.pair i (Nat.pair 0 j))) = (f i).length := by
    rw [mark,Nat.findGreatest_eq_iff]
    exact ⟨h,by simp [record],fun _ gt _ => by simp [record,gt.ne]⟩
  unfold row
  rw [len]
  apply List.ext_getElem
  · simp
  intro j _ hj
  simp [front,record,atBit,hj]

theorem Bits.row (h : Bits w) (ha : V a) (hb : V b) :
    L (fun x => Mixture.row (a x) (w x) (b x)) := by
  have sub (u : ℕ) : Bits (fun x k => w x (Nat.pair (b x) (Nat.pair u k))) :=
    fun _ p _ v => h p ((p.var hb).pair ((V.const u).pair v))
  unfold Mixture.row
  apply L.localize
  intro Y p P k
  apply ((Bits.marked ha (sub 0)).pull p).bind
  intro Z q n
  exact k q (L.tab n ((sub 1).pull (p.comp q)))

/-- A single guessed table covers the entire iteration. There is one check
per transition, not an expansion of the previous row into the next. -/
theorem L.table {n cap : X → ℕ} {f : X → ℕ → List Bool} {step : X → ℕ → List Bool → List Bool}
    (hn : D n) (hc : D cap) (le : ∀ x i, i ≤ n x → (f x i).length ≤ cap x)
    (init : L (fun x => f x 0))
    (advance : ∀ x i, f x (i+1) = step x i (f x i))
    (hs : ∀ ⦃Y : World⦄ (p : Hom Y X) {i : Y → ℕ}, V i → ∀ {l : Y → List Bool}, L l →
      L (fun y => step (p y) (i y) (l y))) : L (fun x => f x (n x)) := by
  apply L.localize
  intro Y p P k
  apply (hn.pull p).bind; intro Z q nz
  apply (hc.pull (p.comp q)).bind; intro W r cw
  let u := (p.comp q).comp r
  have nw : V (fun z => n (u z)) := r.var nz
  let ok := fun (z : W) (t : Tape) => row (cap (u z)) t 0 = f (u z) 0 ∧
    ∀ i : Fin (n (u z)), row (cap (u z)) t (i.val+1) =
      step (u z) i.val (row (cap (u z)) t i.val)
  have cert : R (fun z : W => ∃ t, ok z t ∧ P (q (r z))) := by
    apply R.guess
    intro A g t ht
    have first := (ht.row (g.var cw) (.const 0)).eq (init.pull (u.comp g))
    have check : R (fun y => ok (g y) (t y)) := by
      apply first.and
      apply R.all (g.var nw)
      intro C v i vi
      exact ((ht.pull v).row (v.var (g.var cw)) (vi.add (.const 1))).eq
        (hs ((u.comp g).comp v) vi ((ht.pull v).row (v.var (g.var cw)) vi))
    apply check.guard
    intro C v e
    apply k ((q.comp r).comp (g.comp v))
    have eq (c : C) (i : ℕ) (hi : i ≤ n (u (g (v c)))) :
        f (u (g (v c))) i = row (cap (u (g (v c)))) (t (v c)) i := by
      induction i with
      | zero => exact (e c).1.symm
      | succ i ih => rw [advance,ih (by omega)]; exact ((e c).2 ⟨i,hi⟩).symm
    change L (fun c => f (u (g (v c))) (n (u (g (v c)))))
    have eq' := funext fun c => eq c _ le_rfl
    rw [eq']
    exact (ht.pull v).row (v.var (g.var cw)) (v.var (g.var nw))
  apply cert.congr
  intro z
  refine ⟨fun ⟨_,_,hp⟩ => hp,fun hp => ⟨record (f (u z)),⟨row_record (le _ _ (Nat.zero_le _)),?_⟩,hp⟩⟩
  intro i
  rw [row_record (le _ _ i.isLt),row_record (le _ _ i.isLt.le),advance]

#print axioms L.table
end Adjacent.Mixture
