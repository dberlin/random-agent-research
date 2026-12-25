module

public import TwoListGuardPair

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {I F J D : Type} {X : I → Type} [Field F] {a b c o : I}

/-- The finite combinatorial choices. Sectors index the later input axes and
output. Primary points are repeated by the `live` mask for a marker sector,
whereas the output sector uses disjoint groups. -/
structure Layout (X : I → Type) (J D : Type) (a b c o : I) where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  ao : a ≠ o
  bo : b ≠ o
  co : c ≠ o
  star : X c
  key : X c ↪ X a × X b
  label : X a × X b ↪ X o
  baseline : X o
  unused : ∀ p, label p ≠ baseline
  sector : D → Sector X J a c
  away : ∀ d w, ¬ (sector d).region (key w).1
  disjoint : ∀ d e s, (sector d).region s → (sector e).region s → d = e
  level : I → ℕ
  before : ∀ d i, i ∈ (sector d).past → level i < level (sector d).target
  cover : ∀ i, i = a ∨ i = b ∨ i = c ∨ ∃ d, i = (sector d).target

namespace Layout
variable (M : Layout X J D a b c o)

/-- A field-independent support, using no additional output labels. -/
def marked (j : J) (x : ∀ i, X i) : Prop :=
  let p := (x a,x b)
  if p ∈ Set.range M.key then M.key (x c) = p
  else if x c = M.star then M.label p = x o
  else ∃ d, (M.sector d).region (x a) ∧ (M.sector d).live j (x (M.sector d).target) ∧
    ∀ i ∈ (M.sector d).past, x i = (M.sector d).pt (x (M.sector d).target) i

def data (F : Type) [Field F] (j : J) (x : ∀ i, X i) : F := if M.marked j x then 1 else 0

theorem binary (j : J) (x : ∀ i, X i) : M.data F j x = 0 ∨ M.data F j x = 1 := by
  unfold data; split <;> simp

theorem at_key (j : J) (w : X c) (x : ∀ i, X i) (hit : (x a,x b) = M.key w) :
    M.data F j x = if x c = w then 1 else 0 := by
  have h : M.marked j x ↔ x c = w := by
    unfold marked
    simp only [hit,ite_eq_left (show M.key w ∈ Set.range M.key from ⟨w,rfl⟩),M.key.injective.eq_iff]
  simp [data,h]

variable [Fintype I]

theorem shows (d : D) : (M.sector d).Shows M.star (M.data F) := by
  intro j x hx
  have away : (x a,x b) ∉ Set.range M.key := by
    rintro ⟨w,e⟩
    exact M.away d w (by rw [e]; exact hx.1)
  have h : M.marked j x ↔ (M.sector d).live j (x (M.sector d).target) ∧
      ∀ i ∈ (M.sector d).past, x i = (M.sector d).pt (x (M.sector d).target) i := by
    simp only [marked,ite_eq_right away,ite_eq_right hx.2]
    constructor
    · rintro ⟨e,he,h⟩
      obtain rfl := M.disjoint e d _ he hx.1
      exact h
    · exact fun h => ⟨d,hx.1,h⟩
  by_cases live : (M.sector d).live j (x (M.sector d).target)
  · simp [data,h,live,Sector.row]
  · simp [data,h,live]

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

omit [Fintype I] [∀ i, Nonempty (X i)] in
/-- The difference of two star slices isolates a nonkey. Key slices are
unit points after weighting, since all nonkey products now vanish. -/
private theorem no_product (j : J) (p : X a → F) (q : X b → F)
    (hp : ∃ s, p s = 1) (hq : ∃ t, q t = 1)
    (base : ∀ i, X i)
    (kill : ∀ w v, (v = M.baseline ∨ ∃ z, z ∉ Set.range M.key ∧ M.label z = v) →
      ∑ s, ∑ t, p s * q t * M.data F j
        (xy M.ab (Function.update (Function.update base c w) o v) s t) = 0) : False := by
  let x (w : X c) (v : X o) := Function.update (Function.update base c w) o v
  let y (w v s t) := xy M.ab (x w v) s t
  have key (w v s t z) (eq : (s,t) = M.key z) :
      M.data F j (y w v s t) = if w = z then 1 else 0 := by
    have h : (y w v s t a,y w v s t b) = M.key z := by simp [y,xy,M.ab,eq]
    rw [M.at_key j z _ h]
    simp [y,xy,x,M.ac.symm,M.bc.symm,M.co]
  have nonkey (v s t) (h : (s,t) ∉ Set.range M.key) :
      M.data F j (y M.star v s t) = if M.label (s,t) = v then 1 else 0 := by
    simp [data,marked,y,xy,x,M.ab,M.ac.symm,M.bc.symm,M.co,M.ao.symm,M.bo.symm,h]
  have extract (G : X a → X b → F) (zero : ∑ s, ∑ t, G s t = 0) (s : X a) (t : X b)
      (off : ∀ u v, (u,v) ≠ (s,t) → G u v = 0) : G s t = 0 := by
    rw [sum_eq_single s,sum_eq_single t] at zero
    · exact zero
    · exact fun v _ ne => off _ _ (by simp [ne])
    · simp
    · exact fun u _ ne => sum_eq_zero fun v _ => off _ _ (by simp [ne])
    · simp
  have vanish (s t) (h : (s,t) ∉ Set.range M.key) : p s * q t = 0 := by
    let z := M.label (s,t)
    let G (u v) := p u * q v * M.data F j (y M.star z u v) -
      p u * q v * M.data F j (y M.star M.baseline u v)
    have zero : ∑ u, ∑ v, G u v = 0 := by
      simp only [G,y,x,sum_sub_distrib,kill _ z (.inr ⟨(s,t),h,rfl⟩),kill _ _ (.inl rfl),sub_self]
    have off (u v) (ne : (u,v) ≠ (s,t)) : G u v = 0 := by
      by_cases r : (u,v) ∈ Set.range M.key
      · obtain ⟨w,hw⟩ := r
        simp only [G,key _ _ _ _ _ hw.symm,sub_self]
      · have nz : M.label (u,v) ≠ z := fun e => ne (M.label.injective e)
        simp [G,nonkey _ _ _ r,nz,M.unused]
    have hh := extract G zero s t off
    simpa [G,z,nonkey _ _ _ h,M.unused] using hh
  obtain ⟨s,one⟩ := hp
  obtain ⟨t,two⟩ := hq
  by_cases h : (s,t) ∈ Set.range M.key
  · obtain ⟨w,hw⟩ := h
    let G (u v) := p u * q v * M.data F j (y w M.baseline u v)
    have off (u v) (ne : (u,v) ≠ (s,t)) : G u v = 0 := by
      by_cases r : (u,v) ∈ Set.range M.key
      · obtain ⟨z,hz⟩ := r
        have wz : w ≠ z := by intro e; subst z; exact ne (hz.symm.trans hw)
        simp [G,key _ _ _ _ _ hz.symm,wz]
      · simp [G,vanish u v r]
    have hh := extract G (kill w _ (.inl rfl)) s t off
    simp [G,key _ _ _ _ _ hw.symm,one,two] at hh
  · simpa [one,two] using vanish s t h

theorem first_impossible (j : J) :
    ¬ Rectangular.Realizes (M.data F j) (patterns (pair X M.ab)) := by
  rintro ⟨f,dep,eq⟩
  obtain ⟨dg,du,e⟩ := decode (c := pair X M.ab) dep
  obtain ⟨p,q,hp,hq,kill⟩ := product_kill M.ab dg du (fun x => (eq x).trans (e x))
  exact M.no_product j p q hp hq (Classical.arbitrary _) (fun _ _ _ => kill _)

theorem first_force {S : ∀ i, Finset (X i)} (j : J)
    (ext : Extends S (M.data F j) (patterns (pair X M.ab))) :
    (∀ i, (S i).Nonempty) ∧ (∀ s, s ∈ S a) ∧ (∀ t, t ∈ S b) := by
  have hit (s : X a) (t : X b) : ∃ x : ∀ i, X i, (∀ i, x i ∈ S i) ∧ x a = s ∧ x b = t := by
    by_contra no
    obtain ⟨g,u,dg,du,h,_⟩ := avoid M.ab (M.data F j) s t
    obtain ⟨_,_,dg',du',eq,_⟩ := ext.pair dg du fun x hx => h x fun hs ht =>
      (no ⟨x,hx,hs,ht⟩).elim
    obtain ⟨p,q,hp,hq,kill⟩ := product_kill M.ab dg' du' eq
    exact M.no_product j p q hp hq (Classical.arbitrary _) (fun _ _ _ => kill _)
  obtain ⟨x,hx,_⟩ := hit (Classical.arbitrary _) (Classical.arbitrary _)
  refine ⟨fun i => ⟨_,hx i⟩,fun s => ?_,fun t => ?_⟩
  · obtain ⟨z,hz,rfl,_⟩ := hit s (x b); exact hz a
  · obtain ⟨z,hz,_,rfl⟩ := hit (x a) t; exact hz b

/-- Feasibility alone already fails on the smaller box of baseline and
nonkey-assignment labels with just one retained later tuple. -/
theorem first_on_box (j : J) (S : ∀ i, Finset (X i))
    (base : ∀ i, (S i).Nonempty) (ha : ∀ s, s ∈ S a) (hb : ∀ t, t ∈ S b)
    (hc : ∀ w, w ∈ S c) (ho : M.baseline ∈ S o) (labels : ∀ z ∉ Set.range M.key, M.label z ∈ S o) :
    ¬ Rectangular.Realizes (Rect.keep S (M.data F j)) (patterns (pair X M.ab)) := by
  rintro ⟨f,dep,eq⟩
  obtain ⟨dg,du,e⟩ := decode (c := pair X M.ab) dep
  obtain ⟨p,q,hp,hq,kill⟩ := product_kill M.ab dg du (fun x => (eq x).trans (e x))
  choose x hx using base
  apply M.no_product j p q hp hq x
  intro w v hv
  let y := Function.update (Function.update x c w) o v
  have mem (s t i) : xy M.ab y s t i ∈ S i := by
    by_cases ia : i = a
    · subst i; exact ha _
    by_cases ib : i = b
    · subst i; exact hb _
    by_cases ic : i = c
    · subst i; exact hc _
    by_cases io : i = o
    · subst i
      have vv : v ∈ S o := by
        rcases hv with rfl | ⟨z,hz,rfl⟩
        · exact ho
        · exact labels _ hz
      simpa only [xy,y,Function.update_of_ne ia,Function.update_of_ne ib,Function.update_self] using vv
    simpa only [xy,y,Function.update_of_ne ia,Function.update_of_ne ib,Function.update_of_ne ic,
      Function.update_of_ne io] using hx i
  simpa only [Rect.keep,ite_eq_left (mem _ _)] using kill y

#check first_on_box
#print axioms first_on_box
#check shows
#print axioms shows
#check first_impossible
#print axioms first_impossible
#check first_force
#print axioms first_force
end Layout
end SliceCore.Block.Joint.TwoList
