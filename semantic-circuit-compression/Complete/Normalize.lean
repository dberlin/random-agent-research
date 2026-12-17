module
public import Circuits
@[expose] public section
namespace BinaryBound
open scoped Classical
variable {n s : ℕ} {S T : Set (Table n)} {f : Table n}
  {a b : Step n} {l p m q : List (Step n)}

def avoids (l : List (Step n)) (x : Table n) := ∀ a ∈ l,¬a.uses x

def charge : List (Step n) → ℕ
  | [] => 0
  | a::l => (if a.tag.mixed then l.length+1 else 0) + charge l

def mixed (l : List (Step n)) := l.countP (fun a => a.tag.mixed)

theorem charge_append (p q : List (Step n)) :
    charge (p++q)=charge p + mixed p * q.length + charge q := by
  induction p with
  | nil => simp [charge,mixed]
  | cons a p ih =>
    unfold mixed at *
    cases h : a.tag.mixed <;> simp [charge,h,ih,Nat.add_mul]
    omega

theorem moves (m : List (Step n)) (x : Table n) (v : valid (insert x S) m) (h : avoids m x) :
    valid S m := by
  induction m generalizing S with
  | nil => trivial
  | cons a m ih =>
    rw [valid] at v ⊢
    have e := h a (by simp)
    refine ⟨?_,ih ?_ (fun c hc => h c (by simp [hc]))⟩
    · have t := v.1; simp only [Gate.ready,Set.mem_insert_iff] at t
      exact ⟨t.1.resolve_left (fun u => e (.inl u)),t.2.resolve_left (fun u => e (.inr u))⟩
    · rw [Set.insert_comm]; exact v.2

theorem valid_mono (v : valid S l) (t : S ⊆ T) : valid T l := by
  induction l generalizing S T with
  | nil => trivial
  | cons a l ih =>
    rw [valid] at v ⊢
    exact ⟨⟨t v.1.1,t v.1.2⟩,ih v.2 (Set.insert_subset_insert t)⟩

theorem program_mono (h : Program S l f) (t : S ⊆ T) : Program T l f := by
  refine ⟨valid_mono h.1 t,h.2.mono ?_⟩
  exact fun _ w => Or.imp_left (fun v => t v) w

theorem Program.split : Program S (l++q) f ↔ valid S l ∧ Program (stock S l) q f := by
  simp [Program,and_assoc]

theorem Program.step : Program S (a::l) f ↔ a.ready S ∧ Program (insert a.value S) l f := by
  simp [Program,valid,and_assoc]

theorem insert_stock (S : Set (Table n)) (l : List (Step n)) (x : Table n) :
    stock (insert x S) l=insert x (stock S l) := by ext; simp [stock,or_assoc]

def Best (S : Set (Table n)) (l : List (Step n)) (f : Table n) :=
  Program S l f ∧ ∀ p, Program S p f → l.length≤p.length ∧ (l.length=p.length → charge l≤charge p)

theorem best_exists (h : Circuit s f) : ∃ p,p.length≤s ∧ Best (inputs n) p f := by
  obtain ⟨l,e,m⟩ := compile h (T:=inputs n) (fun _ t => available_mem t)
  have u : ∃ j,∃ p,Program (inputs n) p f ∧ p.length=j := ⟨_,l,m,rfl⟩
  obtain ⟨p,g,k⟩ := Nat.find_spec u
  have w : ∃ j,∃ p,Program (inputs n) p f ∧ p.length=Nat.find u ∧ charge p=j := ⟨_,p,g,k,rfl⟩
  obtain ⟨p,g,k,r⟩ := Nat.find_spec w
  refine ⟨p,k.le.trans ((Nat.find_min' u ⟨l,m,rfl⟩).trans e),g,fun q t => ?_⟩
  exact ⟨k.le.trans (Nat.find_min' u ⟨q,t,rfl⟩),fun v =>
    r.le.trans (Nat.find_min' w ⟨q,t,v.symm.trans k,rfl⟩)⟩

theorem Best.tail (h : Best S (p++l) f) : Best (stock S p) l f := by
  have r := Program.split.mp h.1
  refine ⟨r.2,fun q t => ?_⟩
  have w := h.2 (p++q) (Program.split.mpr ⟨r.1,t⟩)
  simp only [List.length_append,charge_append] at w
  refine ⟨by omega,fun e => ?_⟩; rw [e] at w; omega

theorem Best.rest (h : Best S (a::l) f) : Best (insert a.value S) l f := by
  simpa using Best.tail (p:=[a]) (l:=l) h

theorem Best.essential (h : Best S (a::l) f) : ¬ Available S a.value := by
  intro e
  obtain ⟨p,w,t⟩ := recompile h.rest.1 (T:=S) (by
    intro x u; rcases u with rfl|u; exact e; exact available_mem u)
  have g := (h.2 p t).1; simp only [List.length_cons] at g; omega

theorem Best.distinct (h : Best S (a::l) f) : a.x≠a.y := by
  intro e
  apply h.essential
  convert (available_mem (Program.step.mp h.1).1.1).unary (fun b => a.tag.eval b b) using 1
  funext z; simp [Gate.value,e]

theorem Best.fresh (h : Best S l f) (u : a ∈ l) : a.value ∉ S := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp u
  exact fun v => h.tail.essential (available_mem (stock_sub _ _ v))

theorem Best.nodup (h : Best S l f) : (l.map Gate.value).Nodup := by
  induction l generalizing S with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.rest⟩
    intro e; obtain ⟨b,u,e⟩ := List.mem_map.mp e
    exact h.rest.fresh u (Or.inl e)

theorem Best.live (h : Best S (a::l) f) (u : l≠[]) : ¬avoids l a.value := by
  intro t
  have v := moves _ _ h.rest.1.1 t
  have e := h.rest.1.2
  rw [insert_stock] at e
  have w : Program S l f ∨ Program S [a] f := by
    rcases e with e|⟨b,g,y|y,rfl⟩
    · exact .inl ⟨v,.inl e⟩
    · subst g; exact .inr ⟨⟨(Program.step.mp h.1).1,trivial⟩,.inr ⟨b,_,by simp,rfl⟩⟩
    · exact .inl ⟨v,.inr ⟨_,_,y,rfl⟩⟩
  rcases w with e|e
  · simpa using (h.2 _ e).1
  · have k := (h.2 _ e).1; simp at k; exact u k

/-- If a mixed gate is used positively, regroup the two positive or two
negative boundary literals. The new bottom gate is never mixed. -/
theorem regroup (ra : a.ready S) (ma : a.tag.mixed=true)
    (rb : b.ready (insert a.value S)) (hb : b.positive a.value) (d : b.x≠b.y) :
    ∃ c e : Step n, c.ready S ∧ c.tag.mixed=false ∧ e.ready (insert c.value S) ∧ e.value=b.value := by
  have t : ∃ x y : Table n,x ∈ S ∧ y ∈ S ∧ ∀ z,a.value z=(x z && !y z) := by
    cases r : a.tag <;> simp [r,Tag.mixed] at ma
    · exact ⟨a.y,a.x,ra.2,ra.1,by simp [Gate.value,r,Tag.eval,Bool.and_comm]⟩
    · exact ⟨a.x,a.y,ra.1,ra.2,by simp [Gate.value,r,Tag.eval]⟩
  obtain ⟨x,y,u,v,t⟩ := t
  have w : ∃ z ∈ S,∃ j : Bool,∀ i,b.value i=(a.value i && xor j (z i)) := by
    rcases hb with ⟨e,r⟩|⟨e,r⟩
    · refine ⟨b.y,rb.2.resolve_left (fun q => d (e.trans q.symm)),?_⟩
      cases p : b.tag <;> simp [p,Tag.checks] at r
      · exact ⟨false,by simp [Gate.value,p,Tag.eval,e]⟩
      · exact ⟨true,by simp [Gate.value,p,Tag.eval,e]⟩
    · refine ⟨b.x,rb.1.resolve_left (fun q => d (q.trans e.symm)),?_⟩
      cases p : b.tag <;> simp [p,Tag.checks,Tag.swap] at r
      · exact ⟨false,by simp [Gate.value,p,Tag.eval,e,Bool.and_comm]⟩
      · exact ⟨true,by simp [Gate.value,p,Tag.eval,e,Bool.and_comm]⟩
  obtain ⟨z,w,j,r⟩ := w
  cases j
  · let c : Step n := ⟨.plain,x,z⟩
    refine ⟨c,⟨.right,c.value,y⟩,⟨u,w⟩,rfl,⟨.inl rfl,.inr v⟩,?_⟩
    funext i; rw [r,t]; simp [c,Gate.value,Tag.eval,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]
  · let c : Step n := ⟨.both,y,z⟩
    refine ⟨c,⟨.plain,c.value,x⟩,⟨v,w⟩,rfl,⟨.inl rfl,.inr u⟩,?_⟩
    funext i; rw [r,t]; simp [c,Gate.value,Tag.eval,Bool.and_assoc,Bool.and_comm]

theorem Best.protected (h : Best S (a::(m++b::q)) f)
    (ma : a.tag.mixed=true) (hb : b.positive a.value) (u : avoids m a.value)
    (v : avoids q a.value) : False := by
  let T := stock S m
  have t := h.rest.tail (p:=m) (l:=b::q)
  rw [insert_stock] at t
  have r := Program.step.mp h.1
  have e := Program.step.mp t.1
  have g := stock_sub S m
  obtain ⟨c,d,rc,w,rd,k⟩ := regroup (S:=T) ⟨g r.1.1,g r.1.2⟩ ma e.1 hb t.distinct
  have vm := moves m a.value (Program.split.mp r.2).1 u
  have j : Program (insert b.value T) q f := by
    have a' := e.2
    rw [Set.insert_comm] at a'
    refine ⟨moves _ _ a'.1 v,?_⟩
    have p := a'.2; rw [insert_stock] at p
    rcases p with p|⟨j,z,z'|z',rfl⟩
    · exact .inl p
    · subst z
      have cheap : Program S [a] (flip j a.value) := ⟨⟨r.1,trivial⟩,.inr ⟨j,_,by simp,rfl⟩⟩
      have z := (h.2 _ cheap).1; simp at z
    · exact .inr ⟨_,_,z',rfl⟩
  have vg : Program S (m++c::d::q) f := by
    refine Program.split.mpr ⟨vm,Program.step.mpr ⟨rc,Program.step.mpr ⟨rd,?_⟩⟩⟩
    rw [k]; exact program_mono j (Set.insert_subset_insert (Set.subset_insert ..))
  have hj := (h.2 _ vg).2 (by simp; omega)
  have ml : mixed m ≤ m.length := List.countP_le_length
  simp only [charge,charge_append,List.length_append,List.length_cons,w,ma,ite_true,
    Bool.false_eq_true,ite_false,Nat.mul_add,Nat.mul_one] at hj
  split_ifs at hj <;> omega

#print axioms best_exists
#print axioms Best.essential
#print axioms Best.nodup
#print axioms Best.live
#print axioms Best.protected
end BinaryBound
