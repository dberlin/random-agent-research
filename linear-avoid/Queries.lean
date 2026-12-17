module

public import PathCompare

/-! An operational query calculus. Only `ask` can consult the oracle. In
`seq` the next computation is chosen as a function of the previous result. -/
@[expose] public section
namespace LinearAvoid.Path
abbrev Oracle (X : Type) := X → X × Bool

inductive Reads {X : Type} : {R : Type} → ℕ → (Oracle X → R) → Prop where
  | pure {R : Type} (x : R) : Reads 0 (fun _ => x)
  | ask (x : X) : Reads 1 (fun g => g x)
  | seq {S R : Type} {i j : ℕ} {f : Oracle X → S} (g : S → Oracle X → R) :
      Reads i f → (∀ x, Reads j (g x)) → Reads (i+j) (fun a => g (f a) a)
  | weaken {S : Type} {i j : ℕ} {f : Oracle X → S} : Reads i f → i ≤ j → Reads j f

variable {X Y Z : Type} {i j n L : ℕ} {f : Oracle X → Y}

theorem Reads.map (u : Y → Z) (h : Reads i f) : Reads i (fun a => u (f a)) :=
  Reads.seq (fun y _ => u y) h (fun _ => .pure _)

theorem Reads.const (z : Y) : Reads (X := X) i (fun _ => z) :=
  (Reads.pure z).weaken (Nat.zero_le _)

theorem read_grow (t : ℕ) (x : X) (bs : List Bool) :
    Reads t (fun g => grow g t x bs) := by
  induction t generalizing x bs with
  | zero => exact .pure _
  | succ t ih =>
    rw [show t+1 = 1+t by omega]
    conv => arg 2; ext g; rw [Nat.add_comm,grow]
    exact Reads.seq (fun u g => grow g t u.1 (u.2::bs)) (.ask x) (fun _ => ih ..)

variable (m : Model n L X)

def load (g : Oracle X) := { m with g }

theorem read_branch (x : X) : Reads n (fun g => branch (load m g) x) :=
  (read_grow n x []).map (fun z => (m.word.read z.2,z.1))

theorem read_split (x : X) : Reads L (fun g => splitHead (load m g) x) :=
  (read_grow L x []).map (fun z => (z.1,m.head.read z.2))

theorem read_trace (x : X) (d : ℕ) : Reads (d*n) (fun g => trace (load m g) x d) := by
  induction d with
  | zero => rw [Nat.zero_mul]; exact .pure x
  | succ d ih =>
    rw [Nat.succ_mul]
    exact Reads.seq (fun z g => let a := branch (load m g) z; if m.bit x d then a.2 else a.1)
      ih (fun z => (read_branch m z).map (fun a => if m.bit x d then a.2 else a.1))

theorem read_slot (d : Fin n) (p : Head n X) :
    Reads (n*n+L) (fun g => slot (load m g) d p) := by
  by_cases eq : p.1.val = n
  · by_cases hit : m.bit p.2 d.val = true
    · have z := Reads.seq (fun x g => ((branch (load m g) x).1,p)) (read_trace m p.2 d.val)
        (fun x => (read_branch m x).map (fun a => (a.1,p)))
      have le : d.val*n+n ≤ n*n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ d.isLt
      simpa [slot,pop,load,eq,hit] using z.weaken (show d.val*n+n ≤ n*n+L by omega)
    · simp only [slot,pop,load,eq,hit,ite_true]; exact .const _
  · by_cases hit : p.1.val = d.val
    · simpa [slot,pop,hit,load,d.isLt.ne] using (read_split m p.2).weaken (Nat.le_add_left L (n*n))
    · simp only [slot,pop,eq,hit,ite_false,Option.getD_none]; exact .const _

theorem read_special (x : X) (d : ℕ) : Reads (d*n) (fun g => specialWalk (load m g) x d) := by
  induction d with
  | zero => rw [Nat.zero_mul]; exact .pure (x,[])
  | succ d ih =>
    rw [Nat.succ_mul]
    exact Reads.seq (fun y g => let p := branch (load m g) y.1
      if m.bit x d then (p.2,(d,p.1)::y.2) else (p.1,y.2)) ih
      (fun y => (read_branch m y.1).map (fun p =>
        if m.bit x d then (p.2,(d,p.1)::y.2) else (p.1,y.2)))

theorem read_scan (d : ℕ) (p : Head n X) : Reads (d*(L+n)) (fun g => scan (load m g) d p) := by
  induction d generalizing p with
  | zero => rw [Nat.zero_mul]; exact .pure []
  | succ d ih =>
    simp only [scan]
    by_cases eq : p.1.val = n
    · simp only [ite_eq_left eq]
      exact ((read_special m _ _).map Prod.snd).weaken (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    rw [Nat.succ_mul]
    simp only [ite_eq_right eq]
    by_cases hit : p.1.val = d
    · simp only [ite_eq_left hit]
      exact (Reads.seq (fun v g => (d,v.1)::scan (load m g) d v.2) (read_split m p.2)
        (fun v => (ih v.2).map (List.cons (d,v.1)))).weaken (j := d*(L+n)+(L+n)) (by omega)
    · simp only [ite_eq_right hit]
      exact (ih p).weaken (by omega)

def prep (n L : ℕ) := n*n+L+n+n*(L+n)

theorem read_cut (k : Key n X) (hk : Valid L k) :
    Reads (prep n L) (fun g => compress (load m g) k) := by
  cases k with
  | push d x b bs =>
    have bound := Nat.mul_le_mul_right (L+n) d.isLt.le
    exact (Reads.seq (fun z g =>
        (nest (d.val+1) (scan (load m g) d.val (m.head.read z.2)) (.whole z.1),bs.length+1))
      (read_grow (L-(bs.length+1)) x (b::bs)) (fun z =>
        (read_scan m d.val (m.head.read z.2)).map (fun s => (nest (d.val+1) s (.whole z.1),bs.length+1))))
      |>.weaken (by unfold prep; omega)
  | merge d p t x b =>
    change t < n at hk
    have bound := Nat.mul_le_mul_right (L+n) d.isLt.le
    exact (Reads.seq (fun v g =>
        let z := grow g t x (b::(m.word.pack v.1).drop (t+1))
        (nest (d.val+1) ((d.val,m.word.read z.2)::scan (load m g) d.val v.2) (.whole z.1),n-t))
      (read_slot m d p) (fun v => Reads.seq (fun z g =>
        (nest (d.val+1) ((d.val,m.word.read z.2)::scan (load m g) d.val v.2) (.whole z.1),n-t))
        (read_grow t x (b::(m.word.pack v.1).drop (t+1)))
        (fun z => (read_scan m d.val v.2).map (fun s =>
          (nest (d.val+1) ((d.val,m.word.read z.2)::s) (.whole z.1),n-t)))))
      |>.weaken (by unfold prep; omega)

variable [DecidableEq X]

theorem read_blue (h : ℕ) (a : List ℕ) (p : Cut X) :
    Reads (n*n+h*n) (fun g => blue (load m g) h a p) := by
  induction h generalizing p with
  | zero =>
    cases p with
    | whole x =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact (read_trace m (m.address a) n).map (fun z => decide (x = m.flip z))
    | _ => exact .const _
  | succ h ih =>
    rw [Nat.succ_mul]
    cases p with
    | left p => exact (ih p).weaken (by omega)
    | right x p => exact (ih (.whole x)).weaken (by omega)
    | whole x =>
      exact (Reads.seq (fun u g => blue (load m g) h a (.whole u.1)) (read_branch m x)
        (fun u => ih (.whole u.1))).weaken (j := n*n+(h*n+n)) (by omega)

omit [DecidableEq X] in
theorem read_view (p : Cut X) : Reads n (fun g => view (load m g) p) := by
  cases p with
  | whole x => exact (read_branch m x).map (fun u => View.fork u.1 (.whole u.2) (some x))
  | _ => exact .const _

theorem read_walk (h : ℕ) (hh : h ≤ n) (a : List ℕ) (p q : Cut X) (u : Oracle X → Tie)
    (hu : Reads (2*n*n) (fun g => u g ())) :
    Reads (2*n*n+h*(2*n)) (fun g => walk (load m g) h ⟨a,p,q,u g⟩) := by
  induction h generalizing a p q u with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    cases p <;> cases q <;> try exact Reads.const (false,0)
    rename_i x y
    by_cases eq : x = y
    · simpa [walk,eq] using hu
    · simp only [walk,ite_eq_right eq]
      exact ((read_trace m (m.address a) n).map (fun z =>
        (decide ([if x = m.flip z then 0 else 2,m.index x] <
          [if y = m.flip z then 0 else 2,m.index y]),n*n))).weaken (by rw [mul_assoc]; omega)
  | succ h ih =>
    have recStep (P Q : View X) : Reads (2*n*n+h*(2*n)) (fun g =>
        walk (load m g) h (move (load m g) h a (u g) P Q)) := by
      have sub := Nat.mul_le_mul_right n (show h ≤ n by omega)
      have cheap : n*n+h*n ≤ 2*n*n := by rw [mul_assoc]; nlinarith
      have low : h ≤ n := by omega
      cases P <;> cases Q <;> simp only [move]
      · exact ih low _ _ _ u hu
      · rename_i v y w _
        exact ih low _ _ _ (fun g _ => (!blue (load m g) h ((n-(h+1))::a) w,(n+h)*n))
          (((read_blue m _ _ w).map (fun b => (!b,(n+h)*n))).weaken cheap)
      · rename_i x v _ w
        exact ih low _ _ _ (fun g _ => (blue (load m g) h ((n-(h+1))::a) v,(n+h)*n))
          (((read_blue m _ _ v).map (fun b => (b,(n+h)*n))).weaken cheap)
      · rename_i x v l y w r
        by_cases eq : x = y
        · simp only [ite_eq_left eq]
          apply ih low _ _ _ (fun g => parents (load m g) l r (u g))
          cases l <;> cases r <;> simp only [parents]
          · exact hu
          · exact .const _
          · exact .const _
          · rename_i i j
            by_cases ij : i = j
            · simpa [ij] using hu
            · simp only [ite_eq_right ij]; exact .const (decide (m.index i < m.index j),0)
        · simp only [ite_eq_right eq]
          exact ih low _ _ _ (fun _ _ => (false,0)) (.const _)
    have z := Reads.seq (fun P g => walk (load m g) h
        (move (load m g) h a (u g) P (view (load m g) q))) (read_view m p)
      (fun P => Reads.seq (fun Q g => walk (load m g) h
        (move (load m g) h a (u g) P Q)) (read_view m q) (recStep P))
    exact (z.map (fun v => (v.1,v.2+2*n))).weaken (j := 2*n*n+(h+1)*(2*n))
      (by rw [Nat.succ_mul h]; omega)

def budget (n L : ℕ) := 2*prep n L+4*n*n

theorem read_earlier (k w : Key n X) (hk : Valid L k) (hw : Valid L w) :
    Reads (budget n L) (fun g => earlier (load m g) k w) := by
  exact (Reads.seq (fun p g => let q := compress (load m g) w
      (walk (load m g) n ⟨[],p.1,q.1,fun _ => (decide (p.2 < q.2),0)⟩).1) (read_cut m k hk)
    (fun p => Reads.seq (fun q g => (walk (load m g) n
        ⟨[],p.1,q.1,fun _ => (decide (p.2 < q.2),0)⟩).1) (read_cut m w hw)
      (fun q => (read_walk m n le_rfl [] p.1 q.1 (fun _ _ => (decide (p.2 < q.2),0))
        (.const _)).map Prod.fst))).weaken (j := budget n L) (by unfold budget; exact le_of_eq (by ring))

#print axioms read_earlier
end LinearAvoid.Path
