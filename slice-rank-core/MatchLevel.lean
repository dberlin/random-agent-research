module

public import MatchDesign
public import MatchScaleLimit

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Design
open Classical Finset LevelMatch Guard

namespace Level
variable {r v n L t pad : ℕ}

/-- The last two summands are the private completions of zero vertices
and the isolated padding rows. The axis is part of an input variable. -/
abbrev Letter (r v n L pad : ℕ) := Fin v ⊕ Fin L × Fin n ⊕ Fin r × Fin v ⊕ Fin pad
abbrev Low (r v n L : ℕ) := {x : Point r v n // weight x < L}
abbrev Row (r v n L pad : ℕ) := Low r v n L ⊕ ↥(marks r v n L) ⊕ Fin pad
abbrev Gadget (L : ℕ) (P : Pack r n) := Fin r ⊕ ↥(requirements L P)
abbrev Ticket (r v n pad : ℕ) := (Σ _ : Fin r, Fin v) ⊕ (Σ _ : Group r, Fin n) ⊕ Fin pad

def ticket (i : Fin r) : Cell v n → Ticket r v n pad
  | .inl u => .inl ⟨i,u⟩
  | .inr (a,u) => .inr (.inl ⟨(i,a),u⟩)

/-- Every filler is charged to the original zero vertex, not to the
axis on which the filler happened to be selected. -/
def debit : Fin r × Letter r v n L pad → Ticket r v n pad
  | (i,.inl u) => .inl ⟨i,u⟩
  | (i,.inr (.inl (a,u))) => .inr (.inl ⟨(i,a.val),u⟩)
  | (_,.inr (.inr (.inl (j,u)))) => .inl ⟨j,u⟩
  | (_,.inr (.inr (.inr z))) => .inr (.inr z)

def tickets (L pad : ℕ) (S : Selection r v n) : Finset (Ticket r v n pad) :=
  (univ.sigma S.zero).disjSum (((groups r L).sigma S.pos).disjSum univ)

lemma card_tickets (S : Selection r v n) : #(tickets L pad S) = S.cost L + pad := by
  simp only [tickets,card_disjSum,card_sigma,card_univ,Fintype.card_fin,Selection.cost,add_assoc]

def readSelection (T : Finset (Ticket r v n pad)) : Selection r v n where
  zero i := univ.filter fun u => .inl ⟨i,u⟩ ∈ T
  pos g := univ.filter fun u => .inr (.inl ⟨g,u⟩) ∈ T

lemma cost_le (L : ℕ) (T : Finset (Ticket r v n pad))
    (hp : ∀ z, .inr (.inr z) ∈ T) : (readSelection T).cost L + pad ≤ #T := by
  rw [← card_tickets]
  apply card_le_card
  rintro (⟨i,u⟩ | ⟨g,u⟩ | z) h
  · exact (mem_filter.mp (mem_sigma.mp (inl_mem_disjSum.mp h)).2).2
  · exact (mem_filter.mp (mem_sigma.mp (inl_mem_disjSum.mp (inr_mem_disjSum.mp h))).2).2
  · exact hp z

lemma ticket_omits (T : Finset (Ticket r v n pad)) (i : Fin r) (x : Cell v n) :
    (readSelection T).omits i x ↔ ticket i x ∉ T := by
  rcases x with u | ⟨a,u⟩ <;> simp [readSelection,Selection.omits,ticket]

lemma ticket_mem (S : Selection r v n) (i : Fin r) (x : Cell v n) (hx : level x ≤ L) :
    ticket i x ∈ tickets L pad S ↔ ¬ S.omits i x := by
  rcases x with u | ⟨a,u⟩
  · simp [ticket,tickets,Selection.omits]
  · simp [ticket,tickets,Selection.omits,groups,show a < L from hx]

lemma bound (x : Point r v n) (hx : weight x ≤ L) (i : Fin r) : level (x i) ≤ L :=
  (single_le_sum (f := fun j => level (x j)) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans hx

variable [NeZero L]

def cell : Cell v n → Letter r v n L pad
  | .inl u => .inl u
  | .inr (a,u) => .inr (.inl (Fin.ofNat L a,u))

lemma debit_cell (i : Fin r) (x : Cell v n) (hx : level x ≤ L) :
    debit ((i,cell x) : Fin r × Letter r v n L pad) = ticket i x := by
  rcases x with u | ⟨a,u⟩
  · rfl
  · simp [debit,cell,ticket,Fin.ofNat,Nat.mod_eq_of_lt (show a < L from hx)]

local instance lowFinite (r v n : ℕ) : Fintype (Low r v n L) := by
  apply Fintype.ofInjective (fun x i => cell (x.val i) : Low r v n L → Fin r → Letter r v n L 0)
  intro x y h
  apply Subtype.ext
  funext i
  have he := congrArg (fun u => debit (i,u)) (congrFun h i)
  change debit ((i,cell (x.val i)) : Fin r × Letter r v n L 0) =
    debit ((i,cell (y.val i)) : Fin r × Letter r v n L 0) at he
  rw [debit_cell i _ (bound _ x.property.le i),debit_cell i _ (bound _ y.property.le i)] at he
  generalize x.val i = a, y.val i = b at he ⊢
  rcases a with u | ⟨a,u⟩ <;> rcases b with w | ⟨b,w⟩ <;>
    simp [ticket] at he ⊢ <;> exact he

def point (x : Point r v n) (i : Fin r) : Letter r v n L pad := cell (x i)

def realize (i₀ : Fin r) : Ticket r v n pad → Fin r × Letter r v n L pad
  | .inl ⟨i,u⟩ => (i,cell (.inl u))
  | .inr (.inl ⟨(i,a),u⟩) => (i,cell (.inr (a,u)))
  | .inr (.inr z) => (i₀,.inr (.inr (.inr z)))

lemma realize_ticket (i₀ i : Fin r) (x : Cell v n) :
    realize i₀ (ticket i x : Ticket r v n pad) = ((i,cell x) : Fin r × Letter r v n L pad) := by
  rcases x with u | ⟨a,u⟩ <;> rfl

def pay (i₀ : Fin r) (S : Selection r v n) : Finset (Fin r × Letter r v n L pad) :=
  (tickets L pad S).image (realize i₀)

lemma hit_of_selected (i₀ : Fin r) (S : Selection r v n) (x : Point r v n)
    (hx : weight x ≤ L) (hs : ¬ S.uncovered x) :
    Hit (pay (L := L) (pad := pad) i₀ S) (point x) := by
  unfold Selection.uncovered at hs
  obtain ⟨i,hi⟩ := not_forall.mp hs
  exact ⟨i,mem_image.mpr ⟨ticket i (x i),(ticket_mem _ _ _ (bound x hx i)).mpr hi,
    realize_ticket i₀ i _⟩⟩

lemma selected_of_hit (C : Finset (Fin r × Letter r v n L pad)) (x : Point r v n)
    (hx : weight x ≤ L) (h : Hit C (point x)) : ¬ (readSelection (C.image debit)).uncovered x := by
  obtain ⟨i,hi⟩ := h
  exact fun hu => (ticket_omits _ _ _).mp (hu i)
    (mem_image.mpr ⟨_,hi,debit_cell i _ (bound x hx i)⟩)

def zeroEdge (i : Fin r) (u : Fin v) (j : Fin r) : Letter r v n L pad :=
  if j = i then .inl u else .inr (.inr (.inl (i,u)))

omit [NeZero L] in
lemma zero_debit (i j : Fin r) (u : Fin v) :
    debit ((j,zeroEdge i u j) : Fin r × Letter r v n L pad) = .inl ⟨i,u⟩ := by
  by_cases h : j = i <;> simp [zeroEdge,h,debit]

variable {P : Pack r n}

def positive (z : ↥(requirements L P)) (u : Fin n) : Point r v n :=
  fun i => .inr (z.val.1 i,z.val.2 i u)

lemma positive_bound (z : ↥(requirements L P)) (u : Fin n) (i : Fin r) :
    level (positive (v := v) z u i) ≤ L := by
  have h : (∑ j, z.val.1 j) = L-1 :=
    (mem_finsuppAntidiag.mp (mem_product.mp z.property).1).1
  have hi : z.val.1 i ≤ ∑ j, z.val.1 j :=
    single_le_sum (f := fun j => z.val.1 j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  change z.val.1 i + 1 ≤ L
  have := NeZero.pos L
  omega

/-- Assign distinct slots to the edges, leaving unused slots empty. -/
def place {m : ℕ} {U : Type} (f : Fin m ↪ Tuple r t) (x : Fin m → Fin r → U)
    (e : Tuple r t) : Option (Fin r → U) :=
  if h : ∃ u, f u = e then some (x h.choose) else none

lemma place_at {m : ℕ} {U : Type} (f : Fin m ↪ Tuple r t) (x : Fin m → Fin r → U)
    (u : Fin m) : place f x (f u) = some (x u) := by
  have h : ∃ j, f j = f u := ⟨u,rfl⟩
  rw [place,dite_eq_left h,f.injective h.choose_spec]

lemma placed {m : ℕ} {U : Type} (f : Fin m ↪ Tuple r t) (x : Fin m → Fin r → U)
    {e : Tuple r t} {y : Fin r → U} (he : place f x e = some y) :
    ∃ u, f u = e ∧ x u = y := by
  unfold place at he
  split at he
  · rename_i h
    exact ⟨_,h.choose_spec,Option.some.inj he⟩
  · contradiction

def markRow (pad : ℕ) (z : ↥(marks r v n L)) : Row r v n L pad := .inr (.inl z)

variable (f : Fin v ↪ Tuple r t) (g : Fin n ↪ Tuple r t)

def table (L pad : ℕ) [NeZero L] (P : Pack r n) :
    Design r t (Letter r v n L pad) (Row r v n L pad) (Gadget L P) where
  plain
    | .inl x => point x.val
    | .inr (.inl x) => point x.val
    | .inr (.inr z) => fun _ => .inr (.inr (.inr z))
  marked := univ.image (markRow pad)
  edge
    | .inl i => place f (zeroEdge i)
    | .inr z => place g (fun u => point (positive z u))

lemma meets_iff (C : Finset (Fin r × Letter r v n L pad)) :
    (table f g L pad P).Meets C ↔
      (∀ i u w, ¬ Hit C (zeroEdge i u) → ¬ Hit C (zeroEdge i w) → u = w) ∧
      (∀ z : ↥(requirements L P), ∀ u w,
        ¬ Hit C (point (positive z u)) → ¬ Hit C (point (positive z w)) → u = w) := by
  constructor
  · intro h
    constructor
    · intro i u w hu hw
      exact f.injective (h (.inl i) _ _ ⟨_,place_at f (zeroEdge i) u,hu⟩
        ⟨_,place_at f (zeroEdge i) w,hw⟩)
    · intro z u w hu hw
      exact g.injective (h (.inr z) _ _ ⟨_,place_at g (fun a => point (positive z a)) u,hu⟩
        ⟨_,place_at g (fun a => point (positive z a)) w,hw⟩)
  · rintro ⟨hz,hp⟩ (i|z) e d ⟨x,hx,hu⟩ ⟨y,hy,hw⟩
    · obtain ⟨a,rfl,rfl⟩ := placed f (zeroEdge i) hx
      obtain ⟨b,rfl,rfl⟩ := placed f (zeroEdge i) hy
      exact congrArg f (hz i a b hu hw)
    · obtain ⟨a,rfl,rfl⟩ := placed g (fun u => point (positive z u)) hx
      obtain ⟨b,rfl,rfl⟩ := placed g (fun u => point (positive z u)) hy
      exact congrArg g (hp z a b hu hw)

/-- Passing to charged tickets preserves all the level constraints. -/
lemma feasible (C : Finset (Fin r × Letter r v n L pad))
    (hm : (table f g L pad P).Meets C)
    (hh : ∀ z, Hit C ((table f g L pad P).plain z)) :
    (readSelection (C.image debit)).Feasible L P := by
  obtain ⟨hz,hp⟩ := (meets_iff f g C).mp hm
  let S := readSelection (C.image debit)
  constructor
  · intro x hx
    by_contra! h
    exact selected_of_hit C x h.le (hh (.inl ⟨x,h⟩)) hx
  · intro i
    have miss (u : Fin v) (hu : u ∈ (S.zero i)ᶜ) : ¬ Hit C (zeroEdge i u) := by
      rintro ⟨j,hj⟩
      exact (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ _,
        mem_image.mpr ⟨_,hj,zero_debit i j u⟩⟩)
    have h : #(S.zero i)ᶜ ≤ 1 :=
      card_le_one.mpr fun a ha b hb => hz i a b (miss a ha) (miss b hb)
    rw [card_compl,Fintype.card_fin] at h
    change v-1 ≤ #(S.zero i)
    omega
  · apply (requirement_iff (NeZero.pos L) P S).mp
    intro z hz'
    let d : ↥(requirements L P) := ⟨z,hz'⟩
    have miss (u : Fin n) (hu : u ∈ misses z.2 (fun i => S.pos (i,z.1 i))) :
        ¬ Hit C (point (positive d u)) := by
      rintro ⟨i,hi⟩
      exact (mem_filter.mp hu).2 i (mem_filter.mpr ⟨mem_univ _,
        mem_image.mpr ⟨_,hi,debit_cell i _ (positive_bound d u i)⟩⟩)
    exact card_le_one.mpr fun a ha b hb => hp d a b (miss a ha) (miss b hb)

lemma pay_meets (i₀ : Fin r) (S : Selection r v n) (hS : S.Feasible L P) :
    (table f g L pad P).Meets (pay i₀ S) := by
  apply (meets_iff f g _).mpr
  constructor
  · intro i u w hu hw
    have miss (a : Fin v) (ha : ¬ Hit (pay (L := L) (pad := pad) i₀ S) (zeroEdge i a)) :
        a ∈ (S.zero i)ᶜ := by
      apply mem_compl.mpr
      intro h
      apply ha
      exact ⟨i,mem_image.mpr ⟨.inl ⟨i,a⟩,inl_mem_disjSum.mpr (mem_sigma.mpr ⟨mem_univ _,h⟩),
        by simp [zeroEdge,realize,cell]⟩⟩
    have h : #(S.zero i)ᶜ ≤ 1 := by
      rw [card_compl,Fintype.card_fin]
      have := hS.base i
      omega
    exact card_le_one.mp h u (miss u hu) w (miss w hw)
  · intro z u w hu hw
    have miss (a : Fin n) (ha : ¬ Hit (pay (L := L) (pad := pad) i₀ S) (point (positive z a))) :
        a ∈ misses z.val.2 (fun i => S.pos (i,z.val.1 i)) := by
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ha ⟨i,mem_image.mpr ?_⟩⟩
      refine ⟨ticket i (positive z a i),?_,realize_ticket i₀ i _⟩
      exact (ticket_mem S i _ (positive_bound z a i)).mpr (fun h => h hi)
    exact card_le_one.mp ((requirement_iff (NeZero.pos L) P S).mpr hS.matching z.val z.property)
      u (miss u hu) w (miss w hw)

/-- A full cover must pay for the padding in addition to the level
budget and the final marked point. Each mark can realize that last point. -/
theorem priced (i₀ : Fin r)
    (lower : ∀ S : Selection r v n, S.Feasible L P → S.cost L ≤ budget r v n L →
      ∃ x ∈ marks r v n L, S.uncovered x)
    (expose : ∀ x ∈ marks r v n L, ∃ S : Selection r v n, S.Feasible L P ∧
      S.cost L = budget r v n L ∧ ∀ y ∈ marks r v n L, S.uncovered y ↔ y = x) :
    (table f g L pad P).Priced (budget r v n L + 1 + pad) := by
  constructor
  · intro C hm hh
    let T := C.image debit
    have hpad (z : Fin pad) : Sum.inr (.inr z) ∈ T := by
      obtain ⟨i,hi⟩ := hh (.inr (.inr z))
      exact mem_image.mpr ⟨_,hi,rfl⟩
    have hcost := (cost_le L T hpad).trans (card_image_le (s := C) (f := debit))
    by_contra! hc
    obtain ⟨x,hx,hu⟩ := lower (readSelection T) (feasible f g C hm hh) (by omega)
    exact selected_of_hit C x ((mem_marks (NeZero.pos L) x).mp hx).le
      (hh (markRow pad ⟨x,hx⟩)) hu
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨S,hf,hc,hu⟩ := expose x.val x.property
    refine ⟨pay i₀ S,?_,pay_meets f g i₀ S hf,?_⟩
    · have hp : #(pay (L := L) (pad := pad) i₀ S) ≤ #(tickets L pad S) := card_image_le
      rw [card_tickets,hc] at hp
      omega
    · rintro (y | y | w) hne
      · exact hit_of_selected i₀ S y.val y.property.le (fun h => y.property.not_ge (hf.low _ h))
      · exact hit_of_selected i₀ S y.val ((mem_marks (NeZero.pos L) _).mp y.property).le
          (fun h => hne (congrArg (markRow pad) (Subtype.ext ((hu y.val y.property).mp h))))
      · exact ⟨i₀,mem_image.mpr ⟨.inr (.inr w),inr_mem_disjSum.mpr
          (inr_mem_disjSum.mpr (mem_univ _)),rfl⟩⟩

end Level

open Level

/-- Turn the padded numerical instance into the effective design. The price
includes the last marked row, but not the private fees of the gadgets. -/
theorem padded_design {r L D v n t k : ℕ} (hr : 3 ≤ r) (hL : 0 < L)
    (h : PaddedLevel r L D v n t k) :
    ∃ (U G H : Type) (_ : Fintype U) (_ : Fintype G) (I : Fintype H)
      (b : ℕ) (P : Design r t U G H), P.Priced b ∧ P.marked.Nonempty ∧
      #P.marked = #(marks r v n L) ∧ b + @fee r t H I = k := by
  obtain ⟨hn,hv,_,hs,P,pad,_,hk,hcount,lower,expose⟩ := h
  let : NeZero L := ⟨hL.ne'⟩
  let : Fintype (Low r v n L) := lowFinite r v n
  have slot (m : ℕ) (hm : m ≤ t^r) : Nonempty (Fin m ↪ Tuple r t) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Tuple,Fintype.card_fun,Fintype.card_fin] using hm)
  obtain ⟨f⟩ := slot v ((le_max_right _ _).trans hs)
  obtain ⟨g⟩ := slot n ((le_max_left _ _).trans hs)
  have count : #(Level.table f g L pad P).marked = #(marks r v n L) := by
    change #(univ.image (markRow pad (r := r) (v := v) (n := n) (L := L))) = _
    have inj : Function.Injective (markRow pad (r := r) (v := v) (n := n) (L := L)) :=
      fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  refine ⟨Letter r v n L pad,Level.Row r v n L pad,Gadget L P,inferInstance,inferInstance,
    inferInstance,_,Level.table f g L pad P,priced f g ⟨0,by omega⟩ lower expose,?_,count,?_⟩
  · rw [← card_pos,count,hcount]
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨1,mem_Icc.mpr ⟨le_rfl,le_min (by omega) hL⟩,?_⟩
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega))
      (Nat.choose_pos (by omega))) (pow_pos hn _)) (pow_pos hv _)
  · rw [fee,show Fintype.card (Gadget L P) = r + #(requirements L P) by
        simp only [Gadget,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]]
    omega

#check padded_design
#print axioms padded_design
end SliceCore.Block.Rectangular.MonomialCover.Design
