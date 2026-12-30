module

public import DenseHCGraph
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace DenseHC

open Sum
variable {S B : Type}

/-- Slots form a cyclic spine. A slot can insert one satellite, and the
    available returns depend on the support, not the current data bit. -/
def slots (next : S → S) (go back : S → B → Prop) : DGraph (S ⊕ B)
  | inl s, inl t => t = next s
  | inl s, inr b => go s b
  | inr b, inl t => ∃ s, back s b ∧ t = next s
  | inr _, inr _ => False

def Uses (f : S ⊕ B → S ⊕ B) (s : S) := ∃ b, f (inl s) = inr b

def Routing (go : S → B → Prop) (act : S → Prop) : Prop :=
  ∃ r : B → S, Function.Injective r ∧ (∀ b, go (r b) b) ∧ ∀ s, act s ↔ ∃ b, r b = s

theorem slots_sound [Fintype S] [Fintype B] {next : S → S} {go back : S → B → Prop}
    {f : S ⊕ B → S ⊕ B} (hf : Tour (slots next go back) f) : Routing go (Uses f) := by
  have hpre : ∀ b : B, ∃ s : S, f (inl s) = inr b := by
    intro b
    obtain ⟨s|c, he⟩ := hf.2.surj (inr b)
    · exact ⟨s,he⟩
    · have ht := hf.1 (inr c)
      rw [he] at ht
      exact False.elim ht
  let r := fun b => Classical.choose (hpre b)
  have hr : ∀ b, f (inl (r b)) = inr b := fun b => Classical.choose_spec (hpre b)
  refine ⟨r, ?_, ?_, ?_⟩
  · intro b c he
    have h := hr b
    rw [he, hr c] at h
    exact (inr.inj h).symm
  · intro b
    have h := hf.1 (inl (r b))
    rw [hr] at h
    exact h
  · intro s
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b, inl.inj (hf.2.inj ((hr b).trans hb.symm))⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b,hr b⟩

noncomputable def thread (next : S → S) (r : B → S) : S ⊕ B → S ⊕ B := by
  classical
  exact fun v => match v with
    | inl s => if h : ∃ b, r b = s then inr (Classical.choose h) else inl (next s)
    | inr b => inl (next (r b))

theorem thread_taken (next : S → S) {r : B → S} (inj : Function.Injective r) (b : B) :
    thread next r (inl (r b)) = inr b := by
  have he : ∃ c, r c = r b := ⟨b,rfl⟩
  simp only [thread, dite_eq_left he]
  exact congrArg inr (inj (Classical.choose_spec he))

theorem thread_free (next : S → S) {r : B → S} {s : S} (hn : ¬∃ b, r b = s) :
    thread next r (inl s) = inl (next s) := by
  simp only [thread, dite_eq_right hn]

theorem thread_cycle {next : S → S} (hc : OneCycle next) {r : B → S}
    (inj : Function.Injective r) : OneCycle (thread next r) := by
  intro P hs v hv
  have step : ∀ i, P (inl i) → P (inl (next i)) := by
    intro i hi
    by_cases h : ∃ b, r b = i
    · obtain ⟨b,rfl⟩ := h
      have hb := hs _ hi
      rw [thread_taken next inj] at hb
      exact hs _ hb
    · have h' := hs _ hi
      rw [thread_free next h] at h'
      exact h'
  have start : ∃ i, P (inl i) := by
    cases v with
    | inl s => exact ⟨s,hv⟩
    | inr b => exact ⟨next (r b), hs _ hv⟩
  obtain ⟨i,hi⟩ := start
  have all := hc (fun j => P (inl j)) step i hi
  rintro (s|b)
  · exact all s
  · rw [← thread_taken next inj b]
    exact hs _ (all _)

theorem slots_iff [Fintype S] [Fintype B] {next : S → S} (hc : OneCycle next)
    {go back : S → B → Prop} (sub : ∀ s b, go s b → back s b) (act : S → Prop) :
    (∃ f, Tour (slots next go back) f ∧ ∀ s, Uses f s ↔ act s) ↔ Routing go act := by
  constructor
  · rintro ⟨f,hf,he⟩
    rw [← show Uses f = act from funext fun s => propext (he s)]
    exact slots_sound hf
  · rintro ⟨r,inj,hr,ha⟩
    refine ⟨thread next r, ⟨?_, thread_cycle hc inj⟩, ?_⟩
    · rintro (s|b)
      · by_cases h : ∃ b, r b = s
        · obtain ⟨b,rfl⟩ := h
          rw [thread_taken next inj]
          exact hr b
        · rw [thread_free next h]
          exact Eq.refl _
      · exact ⟨r b, sub _ _ (hr b), rfl⟩
    · intro s
      rw [ha]
      by_cases h : ∃ b, r b = s
      · obtain ⟨b,rfl⟩ := h
        exact iff_of_true ⟨b,thread_taken next inj b⟩ ⟨b,rfl⟩
      · simp [Uses, thread_free next h, h]

end DenseHC
