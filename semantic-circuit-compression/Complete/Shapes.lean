module
public import Ranks
@[expose] public section
namespace BinaryBound
open scoped Classical
open Finset
variable {n : ℕ} {l : List (Step n)} {a b : Step n} {f x y : Table n} {S : List (Table n)}

def Down (l : List (Step n)) (T : Set (Table n)) := ∀ a ∈ l,a.value ∈ T → a.ready T

def dep (l : List (Step n)) (x y : Table n) := ∀ T,Down l T → x ∈ T → y ∈ T

noncomputable def cone (l : List (Step n)) (S : List (Table n)) (x : Table n) : Finset (Table n) :=
  univ.filter fun y => dep l x y ∧ y ∉ S

@[simp] theorem cone_mem : y ∈ cone l S x ↔ dep l x y ∧ y ∉ S := by simp [cone]

theorem dep_self (l : List (Step n)) (x) : dep l x x := fun _ _ h => h

theorem dep_down (l : List (Step n)) (x) : Down l {y | dep l x y} := by
  intro a u v
  exact ⟨fun T h t => (h _ u (v T h t)).1,fun T h t => (h _ u (v T h t)).2⟩

theorem Down.union {T U : Set (Table n)} (h : Down l T) (g : Down l U) : Down l (T ∪ U) := by
  intro a e q; rcases q with q|q
  · exact ⟨.inl (h _ e q).1,.inl (h _ e q).2⟩
  · exact ⟨.inr (g _ e q).1,.inr (g _ e q).2⟩

theorem unique_of_nodup (h : (l.map Gate.value).Nodup) (u : a ∈ l) (v : b ∈ l) (e : a.value=b.value) : a=b := by
  induction l with
  | nil => simp at u
  | cons c l ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map] at h
    have hu := List.mem_cons.mp u; have hv := List.mem_cons.mp v
    clear u v
    rcases hu with rfl|u <;> rcases hv with rfl|v
    · rfl
    · exact (h.1 ⟨_,v,e.symm⟩).elim
    · exact (h.1 ⟨_,u,e⟩).elim
    · exact ih h.2 u v

theorem Best.down (h : Best (inputs n) l f) {p q : List (Step n)} (e : l=p++q) :
    Down l (stock (inputs n) p) := by
  subst l
  intro a u t
  have m : a ∈ p := by
    rcases t with t|⟨b,v,w⟩
    · exact (h.fresh u t).elim
    · exact (unique_of_nodup h.nodup (List.mem_append_left _ v) u w) ▸ v
  obtain ⟨r,s,rfl⟩ := List.mem_iff_append.mp m
  rw [stock_append]
  have g := ((valid_append _ _ _).mp ((valid_append _ _ _).mp h.1.1).1).2
  rw [valid] at g
  exact ⟨stock_sub _ _ g.1.1,stock_sub _ _ g.1.2⟩

def Oriented (l : List (Step n)) (a : Step n) := a ∈ l ∨ a.swap ∈ l

theorem Oriented.turn (u : Oriented l a) : Oriented l a.swap := by simpa [Oriented,or_comm] using u

theorem Oriented.ready (u : Oriented l a) {T} (g : Down l T) (e : a.value ∈ T) : a.ready T := by
  rcases u with u|u; exact g _ u e
  have := g _ u (by simpa using e); exact ⟨this.2,this.1⟩

theorem Best.cones (h : Best (inputs n) l f) (u : Oriented l a) (v : a.value ∉ S) :
    cone l S a.value = insert a.value (cone l S a.x ∪ cone l S a.y) ∧
    a.value ∉ cone l S a.x ∪ cone l S a.y := by
  have j : a.ready {z | dep l a.value z} := u.ready (dep_down _ _) (dep_self l _)
  have k : Down l (insert a.value ({z | dep l a.x z} ∪ {z | dep l a.y z})) := by
    intro b t m
    have g := (dep_down l a.x).union (dep_down l a.y)
    rcases m with m|m
    · have z : b=a ∨ b=a.swap := by
        rcases u with u|u
        · exact .inl (unique_of_nodup h.nodup t u m)
        · exact .inr (unique_of_nodup h.nodup t u (by simpa using m))
      rcases z with rfl|rfl
      · exact ⟨.inr (.inl (dep_self l _)),.inr (.inr (dep_self l _))⟩
      · exact ⟨.inr (.inr (dep_self l _)),.inr (.inl (dep_self l _))⟩
    · exact ⟨.inr (g _ t m).1,.inr (g _ t m).2⟩
  constructor
  · ext z; simp only [cone_mem,mem_insert,mem_union]
    constructor
    · rintro ⟨w,r⟩; rcases w _ k (Set.mem_insert ..) with e|e|e
      · exact .inl e
      · exact .inr (.inl ⟨e,r⟩)
      · exact .inr (.inr ⟨e,r⟩)
    · rintro (rfl|⟨w,r⟩|⟨w,r⟩)
      · exact ⟨dep_self l _,v⟩
      · exact ⟨w _ (dep_down l _) j.1,r⟩
      · exact ⟨w _ (dep_down l _) j.2,r⟩
  · obtain ⟨b,t,e⟩ : ∃ b ∈ l,b.value=a.value := by
      rcases u with u|u; exact ⟨_,u,rfl⟩; exact ⟨_,u,by simp⟩
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp t
    have g := h.down (p:=p) (q:=b::q) rfl
    have r := (Program.step.mp h.tail.1).1
    have z : a.ready (stock (inputs n) p) := by
      rcases u with u|u
      · have t := unique_of_nodup h.nodup (List.mem_append_right p (List.mem_cons_self ..)) u e
        rwa [← t]
      · have t := unique_of_nodup h.nodup (List.mem_append_right p (List.mem_cons_self ..)) u (e.trans (Gate.swap_value a).symm)
        rw [t] at r; exact ⟨r.2,r.1⟩
    have d : a.value ∉ stock (inputs n) p := by rw [← e]; exact fun w => h.tail.essential (available_mem w)
    intro w; rcases mem_union.mp w with w|w
    · exact d ((cone_mem.mp w).1 _ g z.1)
    · exact d ((cone_mem.mp w).1 _ g z.2)

inductive Drawing (n : ℕ) where
  | leaf (idx : ℕ) (x : Table n)
  | node (shared : Bool) (tag : Tag) (l r : Drawing n)

namespace Drawing

def shape : Drawing n → Shape
  | leaf i _ => .leaf i
  | node b _ u v => .node b u.shape v.shape

def out : Drawing n → Table n
  | leaf _ x => x
  | node _ t u v => Gate.value ⟨t,u.out,v.out⟩

def vals : Drawing n → List (Table n)
  | leaf .. => []
  | node b t u v => u.vals ++ v.vals ++ [(node b t u v).out]

def ok (l : List (Step n)) (S : List (Table n)) : Drawing n → Prop
  | leaf i x => S[i]? = some x
  | node b t u v => Oriented l ⟨t,u.out,v.out⟩ ∧ u.ok l S ∧ v.ok l (if b then S else S++u.vals)

def mass (c : ℕ) : Drawing n → ℕ
  | leaf i _ => if i<c then 38 else 44
  | node _ _ u v => u.mass c * v.mass c

def aligned (c d : ℕ) : Drawing n → Prop
  | leaf .. => True
  | node b _ u v =>
    (b=true → ¬cross c d (u.vals.length+v.vals.length+1)) ∧
      u.aligned c d ∧ v.aligned c (if b then d else d+u.vals.length)

end Drawing

structure Drawn (l : List (Step n)) (S : List (Table n)) (x : Table n) (c : ℕ)
    (t : Drawing n) (p : Span Shape) : Prop where
  ok : t.ok l S
  aligned : t.aligned c S.length
  out : t.out=x
  vals : t.vals.toFinset=cone l S x
  size : t.vals.length=(cone l S x).card
  obj : p.obj=t.shape
  mass : p.width=t.mass c
  code : Coded c S.length (cone l S x).card p
  width : p.width ≤ 44^((cone l S x).card+1)
  narrow : p.width ≤ 2*half c S.length (cone l S x).card

variable {c : ℕ} {u v : Drawing n} {z w : Span Shape}

theorem Drawn.join {sh : Bool} {T : List (Table n)} (h : Best (inputs n) l f)
    (o : Oriented l a) (e : a.value ∉ S)
    (hu : Drawn l S a.x c u z) (hv : Drawn l T a.y c v w)
    (ht : T = if sh then S else S++u.vals)
    (align : sh=true → ¬cross c S.length (u.vals.length+v.vals.length+1))
    (diff : cone l T a.y = cone l S a.y \ cone l S a.x)
    (code : ∃ p,Coded c S.length ((cone l S a.x).card+(cone l T a.y).card+1) p ∧
      p.width=z.width*w.width ∧ p.obj=.node sh z.obj w.obj) :
    ∃ t p,Drawn l S a.value c t p := by
  obtain ⟨p,pc,pw,po⟩ := code
  have g := h.cones o e
  have eq : cone l S a.value = insert a.value (cone l S a.x ∪ cone l T a.y) := by
    rw [g.1,diff]; ext; simp
  have ne : a.value ∉ cone l S a.x ∪ cone l T a.y := by
    rw [diff]; have j := g.2; simp at j ⊢; tauto
  have dj : Disjoint (cone l S a.x) (cone l T a.y) := by rw [diff]; exact disjoint_sdiff_self_right
  have sz : (cone l S a.value).card=(cone l S a.x).card+(cone l T a.y).card+1 := by
    rw [eq,card_insert_of_notMem ne,card_union_of_disjoint dj]
  have w' := Nat.mul_le_mul hu.width hv.width
  rw [← pow_add,show (cone l S a.x).card+1+((cone l T a.y).card+1)=(cone l S a.value).card+1 by omega,← pw] at w'
  have ov : (Drawing.node sh a.tag u v).out = a.value := by simp [Drawing.out,hu.out,hv.out]
  refine ⟨.node sh a.tag u v,p,?_,?_,ov,?_,?_,?_,?_,sz.symm ▸ pc,w',?_⟩
  · simp only [Drawing.ok,hu.out,hv.out,← ht]; exact ⟨o,hu.ok,hv.ok⟩
  · refine ⟨align,hu.aligned,?_⟩
    have j := hv.aligned; rw [ht] at j; split_ifs at * <;> simpa using j
  · rw [Drawing.vals,ov, List.toFinset_append,List.toFinset_append,hu.vals,hv.vals,eq]; ext; simp
  · simp [Drawing.vals,hu.size,hv.size,sz,Nat.add_assoc]
  · rw [po,hu.obj,hv.obj]; rfl
  · rw [pw,hu.mass,hv.mass]; rfl
  · rw [half,ite_eq_right (by omega)]
    rw [pow_succ] at w'; omega

theorem Drawn.tie (h : Best (inputs n) l f) (hd : 3 ≤ S.length)
    (o : Oriented l a) (e : a.value ∉ S)
    (hu : Drawn l S a.x c u z) (hv : Drawn l S a.y c v w)
    (dj : Disjoint (cone l S a.y) (cone l S a.x))
    (pa : paired c S.length (cone l S a.x).card (cone l S a.y).card)
    (ord : w.start ≤ z.start) :
    ∃ t p,Drawn l S a.value c t p := by
  apply Drawn.join (sh:=true) h o e hu hv rfl (by intro _; rw [hu.size,hv.size]; exact pa.2) (sdiff_eq_self_of_disjoint dj).symm
  have pc := hv.code
  have eq := pa.1
  rw [← eq] at pc pa ⊢
  exact together hd pa hu.code pc ord hu.narrow

/-- Expand the larger remaining dependency cone first. Equal residual
sizes imply that the cones were disjoint, so either visit order works. -/
theorem Best.dfs (h : Best (inputs n) l f) (c : ℕ) (s : Down l {z | z ∈ S})
    (base : ∀ z ∈ inputs n,z ∈ S) (hd : 3 ≤ S.length)
    (r : x ∈ stock (inputs n) l) : ∃ t p,Drawn l S x c t p := by
  induction k : (cone l S x).card using Nat.strong_induction_on generalizing S x with
  | ind size ih =>
    by_cases e : x ∈ S
    · have ce : cone l S x = ∅ := by
        ext y; simp only [cone_mem,notMem_empty,iff_false]
        exact fun t => t.2 (t.1 _ s e)
      have t := List.idxOf_lt_length_iff.mpr e
      refine ⟨.leaf (S.idxOf x) x,leafSpan c (S.idxOf x),List.getElem?_idxOf e,trivial,rfl,by simp [Drawing.vals,ce],
        by simp [Drawing.vals,ce],rfl,rfl,?_,?_,?_⟩
      · rw [ce,card_empty]; unfold Coded; rw [unrank]; exact leaf_good _ t
      · simp [leafSpan,ce]; split <;> omega
      · simp [leafSpan,ce,half]; split_ifs <;> omega
    obtain ⟨a,o,v,le⟩ : ∃ a : Step n,Oriented l a ∧ a.value=x ∧ (cone l S a.y).card ≤ (cone l S a.x).card := by
      rcases r with y|⟨a,m,v⟩
      · exact (e (base _ y)).elim
      rcases le_total (cone l S a.y).card (cone l S a.x).card with b|b
      · exact ⟨a,.inl m,v,b⟩
      · exact ⟨a.swap,.inr (by simpa),by simpa,b⟩
    subst x
    have rd := o.ready (h.down (p:=l) (q:=[]) (by simp)) r
    have g := h.cones o e
    have kl : (cone l S a.x).card < size := by
      rw [← k,g.1,card_insert_of_notMem g.2]
      exact Nat.lt_succ_of_le (card_le_card subset_union_left)
    obtain ⟨u,z,hu⟩ := ih _ kl s base hd rd.1 rfl
    let T := S++u.vals
    have df : cone l T a.y = cone l S a.y \ cone l S a.x := by
      ext j; simp only [T,cone_mem,List.mem_append,mem_sdiff,← List.mem_toFinset (l:=u.vals),hu.vals]; tauto
    have st : Down l {z | z ∈ T} := by
      have eq : {z | z ∈ T} = {z | z ∈ S} ∪ {z | dep l a.x z} := by
        ext j; change j ∈ T ↔ j ∈ S ∨ dep l a.x j
        simp only [T,List.mem_append,← List.mem_toFinset (l:=u.vals),hu.vals,cone_mem]; tauto
      rw [eq]; exact s.union (dep_down _ _)
    have sub : cone l T a.y ⊆ cone l S a.y := by rw [df]; exact sdiff_subset
    have cm := card_le_card sub
    by_cases pa : paired c S.length (cone l S a.x).card (cone l T a.y).card
    · have eq := pa.1
      have j := eq_of_subset_of_card_le sub (by omega)
      rw [j] at pa
      have dj : Disjoint (cone l S a.y) (cone l S a.x) := by
        rw [← j,df]; exact disjoint_sdiff_self_left
      obtain ⟨v,w,hv⟩ := ih _ (le.trans_lt kl) s base hd rd.2 rfl
      rcases le_total w.start z.start with b|b
      · exact Drawn.tie h hd o e hu hv dj pa b
      · rw [← Gate.swap_value a]; apply Drawn.tie h hd o.turn (by simpa) hv hu dj.symm _ b
        change paired c S.length (cone l S a.y).card (cone l S a.x).card
        have t := pa.1
        rw [t] at pa ⊢; exact pa
    · have len : T.length = S.length + (cone l S a.x).card := by simp [T,hu.size]
      obtain ⟨v,w,hv⟩ := ih _ (cm.trans (le) |>.trans_lt kl) st
        (fun y hy => List.mem_append_left _ (base _ hy)) (by omega) rd.2 rfl
      apply Drawn.join (sh:=false) h o e hu hv rfl (by simp) df
      have q := hv.code; rw [len] at q
      exact ordinary (cm.trans le) pa hu.code q

#print axioms Best.dfs

end BinaryBound
