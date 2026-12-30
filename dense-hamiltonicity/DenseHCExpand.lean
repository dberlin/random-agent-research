module

public import DenseHCXor

@[expose] public section

namespace DenseHC.Switch
open Sum
variable {V : Type} {G : DGraph V} {a b : Bool → V} {d : Bool} {f : V → V} {g : Ext V → Ext V}

noncomputable def expand (a b : Bool → V) (d : Bool) (f : V → V) : Ext V → Ext V := by
  classical
  exact fun v => match v with
    | inl i => if i = a d then inr (some d) else inl (f i)
    | inr none => inr (some (!d))
    | inr (some e) => if e = d then inr none else inl (b d)

theorem expand_trace (a b : Bool → V) (d : Bool) (f : V → V) : Trace a b d (expand a b d f) := by
  constructor <;> simp [expand]

theorem expand_cycle (hc : OneCycle f) (hd : f (a d) = b d) : OneCycle (expand a b d f) := by
  intro P hs i hi
  have ht := expand_trace a b d f
  have visit (h : P (inl (a d))) : P (inr (some d)) := ht.enter ▸ hs _ h
  have mid (h : P (inr (some d))) : P (inr none) := ht.near ▸ hs _ h
  have away (h : P (inr none)) : P (inr (some (!d))) := ht.middle ▸ hs _ h
  have exit (h : P (inr (some (!d)))) : P (inl (b d)) := ht.leave ▸ hs _ h
  have step : ∀ v, P (inl v) → P (inl (f v)) := by
    intro v hv
    by_cases e : v = a d
    · subst v
      rw [hd]
      exact exit (away (mid (visit hv)))
    · simpa [expand,e] using hs _ hv
  have start : ∃ v, P (inl v) := by
    rcases i with v|(_|e)
    · exact ⟨v,hi⟩
    · exact ⟨_,exit (away hi)⟩
    · rcases bool_cases d e with h|h <;> rw [h] at hi
      · exact ⟨_,exit (away (mid hi))⟩
      · exact ⟨_,exit hi⟩
  obtain ⟨v,hv⟩ := start
  have all := hc (fun u => P (inl u)) step v hv
  have hp := visit (all _)
  rintro (u|(_|e))
  · exact all u
  · exact mid hp
  · rcases bool_cases d e with h|h <;> rw [h]
    · exact hp
    · exact away (mid hp)

theorem expand_tour (hf : Tour G f) (chosen : ∀ e, f (a e) = b e ↔ e = d) :
    Tour (graph G a b) (expand a b d f) := by
  have ht := expand_trace a b d f
  refine ⟨?_,expand_cycle hf.2 ((chosen d).mpr rfl)⟩
  rintro (i|(_|e))
  · by_cases hi : i = a d
    · subst i
      rw [ht.enter]
      exact Eq.refl _
    · have he : expand a b d f (inl i) = inl (f i) := by simp [expand,hi]
      rw [he]
      refine ⟨hf.1 i, ?_⟩
      rintro e rfl h
      exact hi (congrArg a ((chosen e).mp h))
  · rw [ht.middle]
    exact True.intro
  · rcases bool_cases d e with h|h
    · rw [h,ht.near]
      exact True.intro
    · rw [h,ht.leave]
      simp [graph]

theorem contract_expand (hd : f (a d) = b d) : contract b d (expand a b d f) = f := by
  funext i
  by_cases hi : i = a d
  · subst i
    simp [contract,expand,hd]
  · simp [contract,expand,hi]

theorem expand_contract [Fintype V] (ht : Trace a b d g) (hg : OneCycle g) :
    expand a b d (contract b d g) = g := by
  have he := expand_trace a b d (contract b d g)
  funext v
  rcases v with i|(_|e)
  · by_cases hi : i = a d
    · subst i
      exact he.enter.trans ht.enter.symm
    · exact (show expand a b d (contract b d g) (inl i) = inl (contract b d g i) by
        simp [expand,hi]).trans (ht.old hg hi).symm
  · exact he.middle.trans ht.middle.symm
  · rcases bool_cases d e with h|h <;> rw [h]
    · exact he.near.trans ht.near.symm
    · exact he.leave.trans ht.leave.symm

theorem xor_iff [Fintype V] (fixed : ∀ d, G (a d) (b d)) (inj : Function.Injective a) :
    Hamiltonian (graph G a b) ↔ ∃ f, Tour G f ∧ ∃ d, ∀ e, f (a e) = b e ↔ e = d := by
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨d,ht⟩ := forced hg
    obtain ⟨hf,he⟩ := contract_tour fixed inj hg ht
    exact ⟨_,hf,d,he⟩
  · rintro ⟨f,hf,d,he⟩
    exact ⟨_,expand_tour hf he⟩

end DenseHC.Switch
