module
public import Shapes
@[expose] public section
namespace BinaryBound
open scoped Classical
variable {n : ℕ} {l : List (Step n)} {a b : Step n} {f x y : Table n} {S : List (Table n)}

private theorem restrict_valid {T U V : Set (Table n)} (h : valid T l) (d : Down l V)
    (sub : T ∩ V ⊆ U) : valid U (l.filter fun a => decide (a.value ∈ V)) := by
  induction l generalizing T U with
  | nil => trivial
  | cons a l ih =>
    rw [valid] at h
    have r : Down l V := fun b hb => d b (by simp [hb])
    rw [List.filter_cons]; split
    next e =>
      have g := d a (by simp) (of_decide_eq_true e)
      refine ⟨⟨sub ⟨h.1.1,g.1⟩,sub ⟨h.1.2,g.2⟩⟩,ih h.2 r ?_⟩
      rintro z ⟨w|w,j⟩; exact .inl w; exact .inr (sub ⟨w,j⟩)
    next e =>
      apply ih h.2 r; rintro z ⟨w|w,j⟩
      · subst z; simp [j] at e
      · exact sub ⟨w,j⟩

theorem Best.need (h : Best (inputs n) l f) (j : x ∈ stock (inputs n) l)
    (out : ∃ b,f=flip b x) (m : a ∈ l) : dep l x a.value := by
  let q := fun a : Step n => decide (dep l x a.value)
  have w := restrict_valid h.1.1 (dep_down l x) (Set.inter_subset_left (t:={y | dep l x y}))
  obtain ⟨b,rfl⟩ := out
  have u : x ∈ stock (inputs n) (l.filter q) := by
    rcases j with j|⟨a,m,rfl⟩
    · exact .inl j
    · exact .inr ⟨_,List.mem_filter.mpr ⟨m,decide_eq_true (dep_self l _)⟩,rfl⟩
  have e := (h.2 _ ⟨w,.inr ⟨b,x,u,rfl⟩⟩).1
  exact of_decide_eq_true (List.length_filter_eq_length_iff.mp (le_antisymm (List.length_filter_le _ _) e) _ m)

theorem Best.other (h : Best (inputs n) l f) (u : a ∈ l) (v : b ∈ l)
    (ma : a.tag.mixed=true) (pos : b.positive a.value) :
    ∃ d ∈ l,d.uses a.value ∧ d.value≠b.value := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp u
  have notold : b ∉ p++[a] := by
    intro m
    have e : a.value ∈ stock (inputs n) p := by
      rcases List.mem_append.mp m with m|m
      · have g := h.down (p:=p) (q:=a::q) rfl b v (.inr ⟨b,m,rfl⟩)
        rcases pos with ⟨e,_⟩|⟨e,_⟩; exact e ▸ g.1; exact e ▸ g.2
      · have t := (Program.step.mp h.tail.1).1
        have k := List.mem_singleton.mp m; subst b
        rcases pos with ⟨e,_⟩|⟨e,_⟩; exact e ▸ t.1; exact e ▸ t.2
    exact h.tail.essential (available_mem e)
  have m : b ∈ q := by simp only [List.mem_append,List.mem_cons] at v notold; tauto
  obtain ⟨r,s,rfl⟩ := List.mem_iff_append.mp m
  by_contra! no
  have y := h.nodup
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons,List.mem_map] at y
  apply h.tail.protected ma pos
  · intro d hd j
    have e := no d (by simp [hd]) j
    exact y.2.1.2.2.2 _ ⟨d,hd,rfl⟩ _ (List.mem_cons_self ..) e
  · intro d hd j
    have e := no d (by simp [hd]) j
    exact y.2.1.2.2.1.1 ⟨d,hd,e⟩

namespace Drawing

def refs : Drawing n → List (Table n)
  | leaf _ x => [x]
  | node _ _ u v => u.refs ++ v.refs

def steps : Drawing n → List (Step n)
  | leaf .. => []
  | node _ t u v => u.steps ++ v.steps ++ [⟨t,u.out,v.out⟩]

theorem map_steps (t : Drawing n) : t.steps.map Gate.value = t.vals := by
  induction t <;> simp [steps,vals,out, *]

theorem orientation {t : Drawing n} (h : t.ok l S) (m : a ∈ t.steps) : Oriented l a := by
  induction t generalizing S with
  | leaf => simp [steps] at m
  | node b t u v lu rv =>
    rw [ok] at h
    simp only [steps,List.mem_append,List.mem_singleton] at m
    rcases m with (m|m)|rfl; exact lu h.2.1 m; exact rv h.2.2 m; exact h.1

theorem uses_bound (t : Drawing n) (x : Table n) :
    (t.steps.filter (fun a => decide (a.uses x))).length + (if t.out=x then 1 else 0) ≤
    t.vals.count x + t.refs.count x := by
  induction t with
  | leaf i y => by_cases e : y=x <;> simp [steps,vals,refs,out,e]
  | node b t u v lu rv =>
    have r : (List.filter (fun a : Step n => decide (a.uses x)) [⟨t,u.out,v.out⟩]).length ≤
        (if u.out=x then 1 else 0)+(if v.out=x then 1 else 0) := by
      by_cases e : u.out=x <;> by_cases g : v.out=x <;> simp [Gate.uses,e,g]
    simp only [steps,vals,refs,List.filter_append,List.length_append,List.count_append,List.count_singleton,beq_iff_eq]
    split_ifs at * <;> omega
end Drawing

theorem Oriented.actual (o : Oriented l a) : ∃ d ∈ l,d.value=a.value ∧ d.tag.mixed=a.tag.mixed ∧
    (∀ x,d.uses x ↔ a.uses x) ∧ (∀ x,d.positive x ↔ a.positive x) := by
  rcases o with o|o
  · exact ⟨a,o,rfl,rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  · refine ⟨a.swap,o,by simp,by simp [Gate.swap],?_,?_⟩
    · simp [Gate.uses,Gate.swap,or_comm]
    · simp [Gate.positive,Gate.swap,or_comm]

structure Faithful (l : List (Step n)) (t : Drawing n) : Prop where
  unique : t.vals.Nodup
  sound : ∀ a ∈ t.steps,Oriented l a
  full : ∀ a ∈ l,a.value ∈ t.vals

variable {t : Drawing n} {c : ℕ} {p : Span Shape}

theorem Drawn.faithful (d : Drawn l S x c t p) (h : Best (inputs n) l f)
    (base : ∀ y,y ∈ S ↔ y ∈ inputs n) (j : x ∈ stock (inputs n) l) (out : ∃ b,f=flip b x) : Faithful l t := by
  refine ⟨?_,fun _ m => Drawing.orientation d.ok m,?_⟩
  · have eq : t.vals.toFinset.card=t.vals.length := by rw [d.vals,d.size]
    rw [List.card_toFinset] at eq
    exact (List.dedup_sublist t.vals).eq_of_length_le eq.ge ▸ List.nodup_dedup t.vals
  · intro a m; rw [← List.mem_toFinset,d.vals,cone_mem]
    exact ⟨h.need j out m,fun e => h.fresh m ((base _).mp e)⟩

theorem Faithful.copy (g : Faithful l t) (h : Best (inputs n) l f) (u : a ∈ l) (m : a.uses x) :
    ∃ d ∈ t.steps,d.uses x ∧ d.value=a.value := by
  have z := g.full _ u; rw [← Drawing.map_steps] at z
  obtain ⟨d,w,e⟩ := List.mem_map.mp z
  obtain ⟨b,v,k,_,r,_⟩ := (g.sound _ w).actual
  have eq := unique_of_nodup h.nodup v u (k.trans e)
  subst b; exact ⟨_,w,(r _).mp m,e⟩

theorem Faithful.hit (g : Faithful l t) (h : Best (inputs n) l f)
    (u : a ∈ t.steps) (v : b ∈ t.steps) (ma : a.tag.mixed=true) (pos : b.positive a.value) : a.value ∈ t.refs := by
  obtain ⟨a',m,k,r,_,_⟩ := (g.sound _ u).actual
  obtain ⟨b',j,p,_,_,w⟩ := (g.sound _ v).actual
  obtain ⟨y,q,e,o⟩ := h.other m j (r.trans ma) ((w _).mpr (by rwa [k]))
  rw [k] at e
  obtain ⟨d,z,uses,val⟩ := g.copy h q e
  by_contra no
  have y := t.uses_bound a.value
  rw [List.count_eq_zero_of_not_mem no] at y
  have m := List.nodup_iff_count_le_one.mp g.unique a.value
  have vb : b.uses a.value := pos.imp And.left And.left
  have vb' : b ∈ t.steps.filter (fun d => decide (d.uses a.value)) := List.mem_filter.mpr ⟨v,decide_eq_true vb⟩
  have vd : d ∈ t.steps.filter (fun d => decide (d.uses a.value)) := List.mem_filter.mpr ⟨z,decide_eq_true uses⟩
  have r := List.length_pos_of_mem vb'
  obtain ⟨g,e⟩ := List.length_eq_one_iff.mp (show (t.steps.filter (fun a => decide (a.uses a'.value))).length=1 by rw [k]; omega)
  rw [k] at e; rw [e] at vb' vd
  have eq := (List.mem_singleton.mp vd).trans (List.mem_singleton.mp vb').symm
  exact o (val.symm.trans ((congrArg Gate.value eq).trans p.symm))

#print axioms Faithful.hit
end BinaryBound
