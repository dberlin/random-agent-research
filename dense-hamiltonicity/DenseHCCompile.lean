module

public import DenseHCMarks
public import DenseHCDegrees
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace DenseHC
open Sum
variable {A S V B : Type}

def Opposite (q : Bool ↪ S) (p : S → Prop) := ∃ d, ∀ e, p (q e) ↔ e = d

theorem opposite_iff (q : Bool ↪ S) (p : S → Prop) :
    Opposite q p ↔ (p (q false) ↔ ¬p (q true)) := by
  constructor
  · rintro ⟨d,h⟩
    rw [h,h]
    cases d <;> simp
  · intro h
    by_cases ht : p (q true)
    · have hf := mt h.mp (not_not.mpr ht)
      exact ⟨true,by intro e; cases e <;> simp [ht,hf]⟩
    · have hf := h.mpr ht
      exact ⟨false,by intro e; cases e <;> simp [ht,hf]⟩

theorem Marks.compile [Fintype V] (qs : List (Bool ↪ S)) (m : Marks S V)
    {G : (A → Bool) → DGraph V} (hg : Uniform G) (fixed : m.fixed G) :
    ∃ (W : Type) (_ : Fintype W) (J : (A → Bool) → DGraph W),
      Fintype.card W = Fintype.card V + 3 * qs.length ∧ Uniform J ∧
      ∀ x, Hamiltonian (J x) ↔ ∃ f, Tour (G x) f ∧ ∀ q ∈ qs, Opposite q (m.hit f) := by
  induction qs generalizing V with
  | nil =>
    refine ⟨V, inferInstance,G,by simp,hg,?_⟩
    intro x
    simp [Hamiltonian]
  | cons q qs ih =>
    have hu : Uniform (m.add q G) := Switch.uniform hg (fun x d => fixed x (q d))
    obtain ⟨W,fw,J,size,hJ,he⟩ := ih (m.proxy q) hu (m.proxy_fixed q fixed)
    refine ⟨W,fw,J,?_,hJ,?_⟩
    · rw [size]
      simp [Switch.Ext,Fintype.card_sum]
      omega
    · intro x
      rw [he,m.add_iff q fixed x (fun y => ∀ p ∈ qs, Opposite p y)]
      simp only [List.forall_mem_cons,Opposite]

def bypass (B : Type) (next : S → S) : Marks S (S ⊕ B) :=
  ⟨⟨inl,fun _ _ h => inl.inj h⟩,fun i => inl (next i)⟩

theorem bypass_hit {next : S → S} {go back : S → B → Prop} {f : S ⊕ B → S ⊕ B}
    (h : Tour (slots next go back) f) : (bypass B next).hit f = fun i => ¬Uses f i := by
  funext i
  apply propext
  have he := h.1 (inl i)
  change (f (inl i) = inl (next i)) ↔ ¬∃ b, f (inl i) = inr b
  cases hv : f (inl i) with
  | inl j =>
    rw [hv] at he
    change j = next i at he
    simp [he]
  | inr b => simp

def Satisfies (qs : List (Bool ↪ S)) (act : S → Prop) :=
  ∀ q ∈ qs, act (q false) ↔ ¬act (q true)

theorem compile_slots [Fintype S] [Fintype B] {next : S → S} (hc : OneCycle next)
    (hn : ∀ s, next s ≠ s) {go : (A → Bool) → S → B → Prop} (hg : Balanced go)
    (back : S → B → Prop) (sub : ∀ x s b, go x s b → back s b) (qs : List (Bool ↪ S)) :
    ∃ (W : Type) (_ : Fintype W) (J : (A → Bool) → DGraph W),
      Fintype.card W = Fintype.card S + Fintype.card B + 3 * qs.length ∧ Uniform J ∧
      ∀ x, Hamiltonian (J x) ↔ ∃ act, Routing (go x) act ∧ Satisfies qs act := by
  obtain ⟨W,fw,J,size,hJ,he⟩ := Marks.compile qs (bypass B next) (hg.uniform hn back)
    (fun _ _ => Eq.refl _)
  refine ⟨W,fw,J,by simpa [Fintype.card_sum] using size,hJ,?_⟩
  intro x
  rw [he]
  have aux : ∀ f, Tour (slots next (go x) back) f →
      ((∀ q ∈ qs, Opposite q ((bypass B next).hit f)) ↔ Satisfies qs (Uses f)) := by
    intro f hf
    rw [bypass_hit hf]
    simp only [opposite_iff,Satisfies,not_not]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro _
    constructor
    · intro h
      rw [← h,not_not]
    · intro h
      rw [h,not_not]
  constructor
  · rintro ⟨f,hf,hq⟩
    exact ⟨Uses f,slots_sound hf,(aux f hf).mp hq⟩
  · rintro ⟨act,hr,hq⟩
    obtain ⟨f,hf,ha⟩ := (slots_iff hc (sub x) act).mpr hr
    have ha' : Uses f = act := funext fun i => propext (ha i)
    exact ⟨f,hf,(aux f hf).mpr (ha'.symm ▸ hq)⟩

end DenseHC
