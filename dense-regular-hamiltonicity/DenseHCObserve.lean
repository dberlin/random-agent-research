module

public import DenseHCProfile

@[expose] public section

namespace DenseHC.Factor.Profile
open Finset
open scoped Classical

variable {V I B : Type} {G H F : DGraph V} {p q : Labels V I} {Z Y : B → V → Prop}
  {L K b : ℕ}

/-- Exceptions have names in a constant finite alphabet. Slots may be vacant
or name the same vertex, but a slot cannot name two different vertices. -/
def Special (Z : B → V → Prop) (x : V) := ∃ t, Z t x

structure Packed (G : DGraph V) (p : Labels V I) (Z : B → V → Prop) (L : ℕ)
    [Fintype V] : Prop where
  unique : ∀ t i j, Z t i → Z t j → i = j
  rich : ∀ i j, G i j → ¬ Special Z i → ¬ Special Z j → Rich G p L (p.row i) (p.col j)

abbrev Color (I B : Type) := I × I × (B → Bool) × (B → Bool) × (B → Bool)

noncomputable def color (G : DGraph V) (p : Labels V I) (Z : B → V → Prop) (i : V) : Color I B :=
  (p.row i,p.col i,(fun t => decide (Z t i)),(fun t => decide (∃ j, Z t j ∧ G i j)),
    fun t => decide (∃ j, Z t j ∧ G j i))

def openType (G : DGraph V) (p : Labels V I) (Z : B → V → Prop) (t : I × I) :=
  ∃ i j, G i j ∧ ¬ Special Z i ∧ ¬ Special Z j ∧ p.row i = t.1 ∧ p.col j = t.2

theorem color_eq {i j : V} (h : color H q Y j = color G p Z i) :
    q.row j = p.row i ∧ q.col j = p.col i ∧ (∀ t, Y t j ↔ Z t i) ∧
      (∀ t, (∃ a, Y t a ∧ H j a) ↔ ∃ a, Z t a ∧ G i a) ∧
      (∀ t, (∃ a, Y t a ∧ H a j) ↔ ∃ a, Z t a ∧ G a i) := by
  simp only [color,Prod.mk.injEq] at h
  obtain ⟨r,c,s,out,inn⟩ := h
  exact ⟨r,c,fun t => by simpa using congrFun s t,fun t => by simpa using congrFun out t,
    fun t => by simpa using congrFun inn t⟩

theorem push_tour (e : Equiv.Perm V) (tour : Hamiltonian (fun i j => G (e i) (e j))) :
    Hamiltonian G := by
  obtain ⟨f,actual,one⟩ := tour
  refine ⟨fun i => e (f (e.symm i)),?_,?_⟩
  · intro i; simpa using actual (e.symm i)
  · intro P step i hi j
    have close : ∀ x, P (e x) → P (e (f x)) := by intro x hx; simpa using step _ hx
    simpa using one (fun x => P (e x)) close (e.symm i) (by simpa) (e.symm j)

variable [Fintype V]

theorem Packed.edge (pack : Packed H q Y L)
    (openEq : ∀ t, openType G p Z t → openType H q Y t) {i j x y : V}
    (hi : color H q Y x = color G p Z i) (hj : color H q Y y = color G p Z j) (e : G i j) :
    H x y ∨ Rich H q L (q.row x) (q.col y) := by
  obtain ⟨rx,_,sx,out,_⟩ := color_eq hi
  obtain ⟨_,cy,sy,_,inn⟩ := color_eq hj
  by_cases a : Special Z i
  · obtain ⟨t,ht⟩ := a
    obtain ⟨v,hv,edge⟩ := (inn t).mpr ⟨i,ht,e⟩
    exact Or.inl (pack.unique t v x hv ((sx t).mpr ht) ▸ edge)
  by_cases b : Special Z j
  · obtain ⟨t,ht⟩ := b
    obtain ⟨v,hv,edge⟩ := (out t).mpr ⟨j,ht,e⟩
    exact Or.inl (pack.unique t v y hv ((sy t).mpr ht) ▸ edge)
  obtain ⟨v,w,he,hv,hw,rv,cw⟩ := openEq (p.row i,p.col j) ⟨i,j,e,a,b,rfl,rfl⟩
  right
  rw [rx,cy,← show q.row v = p.row i from rv,← show q.col w = p.col j from cw]
  exact pack.rich v w he hv hw

/-- Use the same small forest on pullback vertices. Extra transitions are
materialized only after transporting wires. -/
theorem Packed.complete [Nontrivial V] [Fintype I] (pack : Packed H q Y L)
    (legal : Legal false H) (same : Same (color G p Z) (color H q Y) L)
    (delta : SameDefect p q) (openEq : ∀ t, openType G p Z t → openType H q Y t)
    (hk : Fintype.card I ≤ K) (imb : Imbalance p b) (le : budget K b ≤ L)
    (fit : L < Fintype.card V) (tour : Hamiltonian (virtual G p)) : Hamiltonian (virtual H q) := by
  obtain ⟨F,cert⟩ := thin hk imb le fit tour
  have small := support_card cert.small
  obtain ⟨e,onS⟩ := same.embed small
  let R : DGraph V := fun i j => H (e i) (e j)
  let r := pull q e
  have types : ∀ i j, (color H q Y ∘ e) j = color G p Z i →
      r.row j = p.row i ∧ r.col j = p.col i := by
    intro i j eq
    exact ⟨(color_eq eq).1,(color_eq eq).2.1⟩
  have balance := carry_balance (delta.pullback e) cert.forest.toPartial cert.balance
    (fun i hi => types i i (onS i hi))
  have wire := carry_wire cert.wired small (same.permute e) onS types
  let T := fun i j => R i j ∨ Rich R r L (r.row i) (r.col j)
  have lift : ∀ a b, Rich H q L a b → Rich R r L a b := by
    intro a b rich S sz
    obtain ⟨x,y,he,hx,hy,rx,cy,lx,ly⟩ := rich (S.image e) (card_image_le.trans sz)
    have cells : ∀ v, (cell q v).card ≤ (cell r (e.symm v)).card := by
      intro v
      have sub : (cell q v).image e.symm ⊆ cell r (e.symm v) := by
        intro w hw
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
        simpa [cell,r,pull] using hu
      have le' := card_le_card sub
      rw [card_image_of_injective _ e.symm.injective] at le'
      exact le'
    refine ⟨e.symm x,e.symm y,by simpa [R] using he,?_,?_,by simpa [r,pull] using rx,
      by simpa [r,pull] using cy,
      lx.trans_le (cells x),ly.trans_le (cells y)⟩
    · exact fun h => hx (mem_image.mpr ⟨_,h,e.apply_symm_apply x⟩)
    · exact fun h => hy (mem_image.mpr ⟨_,h,e.apply_symm_apply y⟩)
  have edge : ∀ i j, F i j → T i j ∧ r.row i ≠ r.col j := by
    intro i j h
    have si := onS i (mem_filter.mpr ⟨mem_univ _,fun iso => iso.1 _ h⟩)
    have sj := onS j (mem_filter.mpr ⟨mem_univ _,fun iso => iso.2 _ h⟩)
    have he := pack.edge openEq si sj (cert.actual _ _ h)
    exact ⟨he.imp_right (lift _ _),fun eq => cert.unequal i j h
      ((color_eq si).1.symm.trans (eq.trans (color_eq sj).2.1))⟩
  have new : CertificateForest T r L F := ⟨cert.forest,fun _ _ h => (edge _ _ h).1,
    fun _ _ h => (edge _ _ h).2,cert.small,balance,wire⟩
  have ok : Legal false R := ⟨fun i => legal.1 (e i),by simp⟩
  obtain ⟨U,hu⟩ := materialize ok (G := R) (H := T) (fun _ _ h => Or.inl h)
    (fun _ _ h _ miss => h.resolve_left miss) new
  have virtualR := virtual_of_wires hu.actual hu.forest.toPartial hu.balance hu.wired
  apply push_tour (G := virtual H q) e
  refine Contains.tour ?_ virtualR
  intro i j hij
  exact hij.imp_right fun h => ⟨e.injective.ne h.1,h.2⟩

end DenseHC.Factor.Profile
