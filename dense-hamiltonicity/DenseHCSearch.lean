module

public import DenseHCLogic
public import DenseHCPorts
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace DenseHC.Packing
open Sum

abbrev Side (U : Type) := (U × Bool) ⊕ (U × Bool)
variable {I B U : Type} (p : Packing I B U)

def enter (x : I × B → Bool) : Side U → U × Bool → Prop
  | inl u,v => p.data x u v
  | inr u,v => u = v

def ret : Side U → U × Bool → Prop
  | inl u,v => p.support u.1 v.1
  | inr u,v => u = v

def select (i : I) (z : B → Bool) : Side U → Prop
  | inl u => ∃ h, p.A i h = u
  | inr v => ¬∃ h, p.R i z h = v

theorem enter_sub (x : I × B → Bool) : ∀ s b, p.enter x s b → p.ret s b := by
  rintro (u|v) b h
  · exact p.data_support h
  · exact h

theorem routing_test (x : I × B → Bool) (i : I) (z : B → Bool) :
    Routing (p.enter x) (p.select i z) ↔ p.Test x i z := by
  classical
  constructor
  · rintro ⟨r,_,hr,ha⟩ h
    obtain ⟨v,hv⟩ := (ha (inl (p.A i h))).mp ⟨h,rfl⟩
    have he := hr v
    rw [hv] at he
    by_cases ht : ∃ k, p.R i z k = v
    · obtain ⟨k,rfl⟩ := ht
      exact ⟨k,he⟩
    · obtain ⟨u,hu⟩ := (ha (inr v)).mp ht
      have hu' := hr u
      rw [hu] at hu'
      change v = u at hu'
      subst u
      rw [hv] at hu
      contradiction
  · intro ht
    have hx := (p.test_iff x i z).mp ht
    let r : U × Bool → Side U := fun v => if hv : ∃ h, p.R i z h = v then
      inl (p.A i (Classical.choose hv)) else inr v
    have left (h : B) : r (p.R i z h) = inl (p.A i h) := by
      have hv : ∃ k, p.R i z k = p.R i z h := ⟨h,rfl⟩
      have he := congrArg Prod.fst (Classical.choose_spec hv)
      have hk : Classical.choose hv = h := p.right_inj i he
      simp only [r, dite_eq_left hv, hk]
    have right (v : U × Bool) (hn : ¬∃ h, p.R i z h = v) : r v = inr v := by
      simp only [r, dite_eq_right hn]
    refine ⟨r, ?_, ?_, ?_⟩
    · intro u v he
      by_cases hu : ∃ h, p.R i z h = u
      · obtain ⟨h,rfl⟩ := hu
        rw [left] at he
        by_cases hv : ∃ k, p.R i z k = v
        · obtain ⟨k,rfl⟩ := hv
          rw [left] at he
          exact congrArg (p.R i z) (p.left_inj i (congrArg Prod.fst (inl.inj he)))
        · rw [right _ hv] at he
          contradiction
      · rw [right _ hu] at he
        by_cases hv : ∃ k, p.R i z k = v
        · obtain ⟨k,rfl⟩ := hv
          rw [left] at he
          contradiction
        · rw [right _ hv] at he
          exact inr.inj he
    · intro v
      by_cases hv : ∃ h, p.R i z h = v
      · obtain ⟨h,rfl⟩ := hv
        rw [left]
        exact (p.active_data x i z h h).mpr ⟨rfl,congrFun hx h⟩
      · rw [right _ hv]
        exact Eq.refl _
    · intro s
      constructor
      · cases s with
        | inl u =>
          rintro ⟨h,rfl⟩
          exact ⟨_,left h⟩
        | inr v => exact fun hn => ⟨v,right v hn⟩
      · rintro ⟨v,rfl⟩
        by_cases hv : ∃ h, p.R i z h = v
        · obtain ⟨h,rfl⟩ := hv
          rw [left]
          exact ⟨h,rfl⟩
        · rw [right _ hv]
          exact hv

abbrev Twin (U : Type) := (Side U ⊕ Side U) ⊕ ((U × Bool) ⊕ (U × Bool))

def searchGraph (next : Side U ⊕ Side U → Side U ⊕ Side U) (x : I × B → Bool) : DGraph (Twin U) :=
  slots next (beside (p.enter x) (p.enter x)) (beside p.ret p.ret)

theorem search_tour [Fintype U] [LinearOrder I] {next : Side U ⊕ Side U → Side U ⊕ Side U}
    (hc : OneCycle next) (x : I × B → Bool) :
    (∃ f i j z, Tour (p.searchGraph next x) f ∧ i < j ∧
        ∀ s, Uses f s ↔ Sum.elim (p.select i z) (p.select j z) s) ↔ ¬Distinct x := by
  have sub : ∀ s b, beside (p.enter x) (p.enter x) s b → beside p.ret p.ret s b := by
    rintro (s|s) (v|v) h
    · exact p.enter_sub x s v h
    · exact False.elim h
    · exact False.elim h
    · exact p.enter_sub x s v h
  rw [← p.two_searches x]
  constructor
  · rintro ⟨f,i,j,z,hf,hij,ha⟩
    have hr := (slots_iff hc sub (Sum.elim (p.select i z) (p.select j z))).mp ⟨f,hf,ha⟩
    rw [routing_beside, routing_test, routing_test] at hr
    exact ⟨i,j,z,hij,hr⟩
  · rintro ⟨i,j,z,hij,hi,hj⟩
    have hr := (routing_beside (p.enter x) (p.enter x) (p.select i z) (p.select j z)).mpr
      ⟨(p.routing_test x i z).mpr hi, (p.routing_test x j z).mpr hj⟩
    obtain ⟨f,hf,ha⟩ := (slots_iff hc sub _).mpr hr
    exact ⟨f,i,j,z,hf,hij,ha⟩

end DenseHC.Packing
