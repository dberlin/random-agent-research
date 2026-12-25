module
public import LinkedNextCycle
public import LinkedNextAxes
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset
variable {k : ℕ} {J : Type}

abbrev Keys (k : ℕ) := Fresh k × Fresh k
structure Labels (k : ℕ) where
  third : Keys k → Fin (t k) → C k
  fourth : Keys k → Fin (t k) → D k
  fifth : Keys k → Fin (t k) → E k
  inj : ∀ p, Function.Injective (third p)
  allC : ∀ w, ∃ p r, third p r = w
  allD : ∀ w, ∃ p r, fourth p r = w
  allE : ∀ w, ∃ p r, fifth p r = w

theorem labels (hk : 2 ≤ k) : Nonempty (Labels k) := by
  obtain ⟨cl,cu,dl,du,el,eu⟩ := capacity hk (show t k = k*k from rfl)
  obtain ⟨sc,sd,se,_⟩ := sizes k
  have count : Fintype.card (Keys k) * t k = 4*(t k)^3 := by
    simp only [Keys,Fresh,Fintype.card_prod,Fintype.card_fin]; ring
  obtain ⟨f,fi,fa⟩ := cycle (B := Keys k) (V := C k) (n := t k) (by rwa [sc]) (by rwa [sc,count])
  obtain ⟨g,_,ga⟩ := cycle (B := Keys k) (V := D k) (n := t k) (by rwa [sd]) (by rwa [sd,count])
  obtain ⟨l,_,la⟩ := cycle (B := Keys k) (V := E k) (n := t k) (by rwa [se]) (by rwa [se,count])
  exact ⟨⟨f,g,l,fi,fa,ga,la⟩⟩

variable (L : Labels k)

def Labels.pick (r : Fin (t k)) : A k × B k → C k × D k × E k
  | (.inr x,.inr y) => (L.third (x,y) r,L.fourth (x,y) r,L.fifth (x,y) r)
  | _ => (.inr r,.inl 0,0)

def Labels.mark (base : Out k J) (p : Bad k) (r : Fin (t k)) : ∀ i, X k J i :=
  let z := L.pick r p.val
  tuple p.val.1 p.val.2 z.1 z.2.1 z.2.2 base

def double (p : Keys k) : Bad k := ⟨(.inr p.1,.inr p.2),by simp [good]⟩

/-- All `t` labels at any pair are distinct on C. The `4t³` doubly fresh
slots cover each of the three later axes; elsewhere the C letter is fresh. -/
def Labels.guard (base : Out k J) (pos : 0 < t k) : Guard (X k J) a b c o (t k) where
  ab := by decide
  ac := by decide
  bc := by decide
  ao := by decide
  bo := by decide
  co := by decide
  pos := pos
  good := good k
  mark := L.mark base
  pair := fun _ _ => rfl
  inj := by
    rintro ⟨⟨x,y⟩,_⟩ r s eq
    cases x with
    | inl x => exact Sum.inr.inj (show (Sum.inr r : C k) = .inr s from eq)
    | inr x =>
      cases y with
      | inl y => exact Sum.inr.inj (show (Sum.inr r : C k) = .inr s from eq)
      | inr y => exact L.inj (x,y) eq
  hit := by
    intro i ia ib io w
    have late : i = c ∨ i = d ∨ i = h := by
      rcases i with ⟨(_|_),(_|(_|_))⟩ <;> simp [a,b,c,d,h,o] at ia ib io ⊢
    rcases late with rfl|rfl|rfl
    · obtain ⟨p,r,hr⟩ := L.allC w
      exact ⟨double p,r,hr⟩
    · obtain ⟨p,r,hr⟩ := L.allD w
      exact ⟨double p,r,hr⟩
    · obtain ⟨p,r,hr⟩ := L.allE w
      exact ⟨double p,r,hr⟩

theorem Labels.fresh (base : Out k J) (pos : 0 < t k)
    (p : {p // ¬ (L.guard base pos).good p}) (r : Fin (t k)) :
    (∃ x : Fresh k, (L.guard base pos).mark p r a = .inr x) ∨
      (L.guard base pos).mark p r c = .inr r := by
  change (∃ x : Fresh k, p.val.1 = .inr x) ∨ (L.pick r p.val).1 = .inr r
  rcases p with ⟨⟨(_|x),y⟩,_⟩
  · exact .inr rfl
  · exact .inl ⟨x,rfl⟩

#check labels
#print axioms labels
#check Labels.guard
#print axioms Labels.guard
#check Labels.fresh
#print axioms Labels.fresh
end SliceCore.Block.Joint.TwoList.Linked.Next
