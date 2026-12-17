module
public import DepthProofMass

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Function Finset
open scoped Classical

abbrev Cell (κ : Type) := (κ → Bool) × Bool
abbrev Rest (ι κ : Type) := ι → Cell κ
variable {ι κ : Type}

def live (c : Cell κ) (j : κ) := c.2 = true ∧ c.1 j = true

def value (c : Cell κ) (b : Bool) (j : κ) := if c.2 && b then false else c.1 j

def expose (x : Rest ι κ) (z : ι → Bool) : ι × κ → Bool := fun u => value (x u.1) (z u.1) u.2

theorem expose_project (x : Rest ι κ) : Project (expose x) :=
  fun u => Or.inr ⟨u.1,fun _ _ h => by simp only [expose,h]⟩

theorem fixed_value {c : Cell κ} {j : κ} (h : ¬live c j) (b) : value c b j = c.1 j := by
  unfold live at h
  unfold value
  split
  · next e => exact (Bool.eq_false_iff.mpr (fun he => h ⟨(Bool.and_eq_true _ _).mp e |>.1,he⟩)).symm
  · rfl

structure Term (ι κ : Type) where
  sites : Finset (ι × κ)
  bits : ι × κ → Bool

def Term.matching (C : Term ι κ) (z : ι × κ → Bool) := ∀ u ∈ C.sites, z u = C.bits u

def Term.may (C : Term ι κ) (x : Rest ι κ) :=
  ∀ u ∈ C.sites, ¬live (x u.1) u.2 → (x u.1).1 u.2 = C.bits u

def Term.must (C : Term ι κ) (x : Rest ι κ) :=
  ∀ u ∈ C.sites, ¬live (x u.1) u.2 ∧ (x u.1).1 u.2 = C.bits u

theorem Term.may_of_match {C : Term ι κ} {x : Rest ι κ} {z : ι → Bool}
    (h : C.matching (expose x z)) : C.may x := by
  intro u hu hfix
  exact (fixed_value hfix (z u.1)).symm.trans (h u hu)

theorem Term.match_of_must {C : Term ι κ} {x : Rest ι κ} (h : C.must x) (z : ι → Bool) :
    C.matching (expose x z) := fun u hu => (fixed_value (h u hu).1 _).trans (h u hu).2

theorem Term.may_of_must {C : Term ι κ} {x : Rest ι κ} (h : C.must x) : C.may x :=
  fun u hu _ => (h u hu).2

def Term.ready (C : Term ι κ) (i : ι) (c : Cell κ) := c.2 = true ∧
    ∀ j, (i,j) ∈ C.sites → C.bits (i,j) = true → c.1 j = true

def Term.settle (C : Term ι κ) (i : ι) (c : Cell κ) : Cell κ :=
  (fun j => if (i,j) ∈ C.sites then C.bits (i,j) else c.1 j,false)

theorem Term.unsettled {C : Term ι κ} {x : Rest ι κ} (h : C.may x) (hn : ¬C.must x) :
    ∃ u ∈ C.sites, C.ready u.1 (x u.1) := by
  unfold must at hn; push Not at hn
  obtain ⟨u,hu,he⟩ := hn
  have hf : live (x u.1) u.2 := by by_contra hf; exact he hf (h u hu hf)
  refine ⟨u,hu,hf.1,fun j hj hv => ?_⟩
  by_contra hh
  exact hh ((h (u.1,j) hj (fun e => hh e.2)).trans hv)

def Refines (t s : Cell κ) := t.2 = false ∧ s.2 = true ∧ ∀ j, ¬live s j → t.1 j = s.1 j

variable [DecidableEq ι]

def Closed (D : Rest ι κ → Prop) := ∀ x, D x → ∀ i t, Refines t (x i) → D (Function.update x i t)

def Within (D : Rest ι κ → Prop) (U : Finset ι) := ∀ x, D x → ∀ i, (x i).2 = true → i ∈ U

theorem Closed.and {D E : Rest ι κ → Prop} (h : Closed D) (e : Closed E) :
    Closed (fun x => D x ∧ E x) := fun x hx i t ht => ⟨h x hx.1 i t ht,e x hx.2 i t ht⟩

theorem Closed.fix (i : ι) (s : Cell κ) (hs : s.2 = false) : Closed (fun x => x i = s) := by
  intro x hx j t ht
  have h : i ≠ j := by rintro rfl; have he := ht.2.1; rw [hx,hs] at he; contradiction
  rw [update_of_ne h]; exact hx

theorem Term.closed_must (C : Term ι κ) : Closed C.must := by
  intro x hx i t ht u hu
  by_cases h : u.1 = i
  · rw [h,update_self]
    have he := hx u hu; rw [h] at he
    exact ⟨fun hv => by have := hv.1; rw [ht.1] at this; contradiction,(ht.2.2 _ he.1).trans he.2⟩
  · rw [update_of_ne h]; exact hx _ hu

theorem Term.closed_nomay (C : Term ι κ) : Closed (fun x => ¬C.may x) := by
  intro x hx i t ht h
  apply hx
  intro u hu hh
  have he := h u hu
  by_cases e : u.1 = i
  · rw [e,update_self] at he
    rw [e] at hh ⊢
    rw [← ht.2.2 _ hh]
    exact he (fun hv => by have := hv.1; rw [ht.1] at this; contradiction)
  · rw [update_of_ne e] at he; exact he hh

theorem Term.settled_may {C : Term ι κ} {x : Rest ι κ} (i : ι) (hx : C.may x) :
    C.may (Function.update x i (C.settle i (x i))) := by
  intro u hu h
  by_cases e : u.1 = i
  · subst i; simp [settle,hu]
  · rw [update_of_ne e] at h ⊢; exact hx u hu h

omit [DecidableEq ι] in
theorem Term.settled_refines {C : Term ι κ} {x : Rest ι κ} {i : ι} (hx : C.may x)
    (h : C.ready i (x i)) : Refines (C.settle i (x i)) (x i) := by
  refine ⟨rfl,h.1,fun j hj => ?_⟩
  simp only [settle]
  split
  · next e => exact (hx (i,j) e hj).symm
  · rfl

def freeze (i : ι) (v : κ → Bool) (z : ι × κ → Bool) : ι × κ → Bool :=
  fun u => if u.1 = i then v u.2 else z u

theorem freeze_project (i : ι) (v : κ → Bool) : Project (freeze i v) := by
  intro u
  by_cases h : u.1 = i
  · exact Or.inl (fun _ _ => by simp [freeze,h])
  · exact Or.inr ⟨u,fun _ _ e => by simp [freeze,h,e]⟩

theorem freeze_update (x : Rest ι κ) (i : ι) (t : Cell κ) (z : ι → Bool) (b : Bool) :
    freeze i (value (x i) b) (expose (Function.update x i t) z) = expose x (Function.update z i b) := by
  funext u
  by_cases h : u.1 = i
  · simp [freeze,expose,h]
  · simp [freeze,expose,h]

/-- A bad restriction still needs at least s variables in an opposite certificate. -/
def Bad (b : Bool) (f : TestFn (ι × κ)) (s : ℕ) (x : Rest ι κ) :=
  match s with
  | 0 => True
  | n+1 => ¬ Cert n (!b) (fun z => f (expose x z))

theorem Bad.branch {b : Bool} {f : TestFn (ι × κ)} {s : ℕ} {x : Rest ι κ}
    (h : Bad b f s x) (i : ι) (t : Cell κ) :
    ∃ v : Bool, Bad b (fun y => f (freeze i (value (x i) v) y)) (s-1) (Function.update x i t) := by
  match s with
  | 0 | 1 => exact ⟨false,trivial⟩
  | n+2 =>
    by_contra! hn
    rw [show n+2-1=n+1 by omega] at hn
    simp only [Bad,not_not,freeze_update] at hn
    apply h
    intro z hz
    obtain ⟨u,hu,he⟩ := hn (z i) z (by simpa using hz)
    refine ⟨insert i u,card_insert_le .. |>.trans (Nat.succ_le_succ hu),fun y hy => ?_⟩
    have hh := he y (fun j hj => hy j (mem_insert_of_mem hj))
    simpa only [← hy i (mem_insert_self ..),update_eq_self] using hh

#print axioms Bad.branch
end Oracle.PH.Depth
end
