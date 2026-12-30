module

public import DenseHCPacking
public import DenseHCCircuit

@[expose] public section

namespace DenseHC
namespace Packing

variable {I B U : Type} (p : Packing I B U)

/-- The XOR switch is a permutation matrix in each occupied position. -/
def data (x : I × B → Bool) (u v : U × Bool) : Prop :=
  ∃ i h, p.left i h = u.1 ∧ p.right i h = v.1 ∧ (u.2 ^^ v.2) = x (i,h)

theorem data_support {x : I × B → Bool} {u v : U × Bool} (e : p.data x u v) :
    p.support u.1 v.1 := by
  obtain ⟨i, h, hl, hr, _⟩ := e
  exact ⟨i, h, hl, hr⟩

theorem at_pair (x : I × B → Bool) (i : I) (h : B) (d e : Bool) :
    p.data x (p.left i h, d) (p.right i h, e) ↔ (d ^^ e) = x (i,h) := by
  constructor
  · rintro ⟨j, k, hl, hr, he⟩
    rw [p.recover hl hr] at he
    exact he
  · exact fun he => ⟨i, h, rfl, rfl, he⟩

theorem data_literal [Nonempty (I × B)] (u v : U × Bool) :
    ∃ a : I × B, ∃ f : Bool → Prop, ∀ x, p.data x u v ↔ f (x a) := by
  obtain ⟨u,d⟩ := u
  obtain ⟨v,e⟩ := v
  by_cases hs : p.support u v
  · obtain ⟨i,h,rfl,rfl⟩ := hs
    exact ⟨(i,h), fun b => (d ^^ e) = b, fun x => p.at_pair x i h d e⟩
  · obtain ⟨a⟩ := ‹Nonempty (I × B)›
    exact ⟨a, fun _ => False, fun _ => iff_false_intro (fun h => hs (p.data_support h))⟩

/-- Both margins are fixed, pointwise in the opposite unlabelled port. -/
theorem row (x : I × B → Bool) (u : U × Bool) (v : U) :
    (∃! e, p.data x u (v,e)) ↔ p.support u.1 v := by
  obtain ⟨u,d⟩ := u
  constructor
  · rintro ⟨e,he,_⟩
    exact p.data_support he
  · rintro ⟨i,h,hu,hv⟩
    change p.left i h = u at hu
    subst u v
    simp only [at_pair]
    cases d <;> cases x (i,h) <;> simp

theorem column (x : I × B → Bool) (u : U) (v : U × Bool) :
    (∃! d, p.data x (u,d) v) ↔ p.support u v.1 := by
  obtain ⟨v,e⟩ := v
  constructor
  · rintro ⟨d,hd,_⟩
    exact p.data_support hd
  · rintro ⟨i,h,hu,hv⟩
    change p.right i h = v at hv
    subst u v
    simp only [at_pair]
    cases e <;> cases x (i,h) <;> simp

def A (i : I) (h : B) : U × Bool := (p.left i h, false)
def R (i : I) (z : B → Bool) (h : B) : U × Bool := (p.right i h, z h)

theorem active_data (x : I × B → Bool) (i : I) (z : B → Bool) (h k : B) :
    p.data x (p.A i h) (p.R i z k) ↔ h = k ∧ x (i,h) = z h := by
  have aux : p.data x (p.A i h) (p.R i z k) → h = k :=
    fun e => (p.cross i h k).mp (p.data_support e)
  by_cases heq : h = k
  · subst k
    simp [A, R, at_pair, eq_comm]
  · simp [heq, mt aux heq]

def Test (x : I × B → Bool) (i : I) (z : B → Bool) : Prop :=
  ∀ h, ∃ k, p.data x (p.A i h) (p.R i z k)

theorem test_iff (x : I × B → Bool) (i : I) (z : B → Bool) :
    p.Test x i z ↔ (fun h => x (i,h)) = z := by
  constructor
  · intro hx
    funext h
    obtain ⟨k, he⟩ := hx h
    exact ((p.active_data x i z h k).mp he).2
  · intro hx h
    exact ⟨h, (p.active_data x i z h h).mpr ⟨rfl, congrFun hx h⟩⟩

theorem two_searches [LinearOrder I] (x : I × B → Bool) :
    (∃ i j z, i < j ∧ p.Test x i z ∧ p.Test x j z) ↔ ¬Distinct x := by
  simp only [test_iff, Distinct, Function.Injective]
  constructor
  · rintro ⟨i,j,z,hij,hi,hj⟩ hinj
    exact hij.ne (hinj (hi.trans hj.symm))
  · intro hn
    by_contra hall
    apply hn
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hall ⟨i,j,_,h,he,rfl⟩)
    · exact h
    · exact False.elim (hall ⟨j,i,_,h,he.symm,rfl⟩)

end Packing
end DenseHC
