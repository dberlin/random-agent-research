module

public import DenseHCJoin
public import DenseHCUndirected
public import DenseHCOrder

@[expose] public section

namespace DenseHC.Join
open Sum Pad
variable {H A : Type} {R G : DGraph H}

theorem triple_support (hr : ∀ i, ¬R i i) (hg : ∀ i, ¬G i i) : Compatible (triple R) (triple G) := by
  rintro (i|(i|i)) (j|(j|j)) (k|(k|k)) h₁ h₂ h₃ <;>
    simp only [triple] at h₁ h₂ h₃
  all_goals subst_vars; first | exact hr _ h₁ | exact hr _ h₂ | exact hg _ h₃

private theorem forbidden {a b i j : H} (h : ∀ k, ¬G k k) (hi : i = a ∨ i = b)
    (hj : j = a ∨ j = b) (he : subdivide G a b (inl i) (inl j)) : False := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact h _ he.1
  · exact he.2 (.inl ⟨rfl,rfl⟩)
  · exact he.2 (.inr ⟨rfl,rfl⟩)
  · exact h _ he.1

theorem subdivide_support (hr : ∀ i, ¬R i i) (hg : ∀ i, ¬G i i) (h : Compatible R G)
    (a b : H) : Compatible (subdivide R a b) (subdivide G a b) := by
  rintro (i|⟨⟩) (j|⟨⟩) (k|⟨⟩) h₁ h₂ h₃
  · exact h i j k h₁.1 h₂.1 h₃.1
  · exact forbidden hg h₁ h₂ h₃
  · exact forbidden hr h₃ h₂ h₁
  · exact h₂
  · exact forbidden hr h₃ h₁ h₂
  · exact h₁
  · exact h₃
  · exact h₃

/-- An edge available in one orientation and a third vertex suffice for
    iterating subdivision; its endpoint can be followed through the padding. -/
structure Ready (F : (A → Bool) → DGraph H) (a b c : H) : Prop where
  uniform : Uniform F
  sym : ∀ x, Sym (F x)
  support : ∀ x, Compatible (F (fun _ => false)) (F x)
  edge : ∀ x, F x a b
  available : ∀ x, Available (F x) a b
  ca : c ≠ a
  cb : c ≠ b

variable {F : (A → Bool) → DGraph H} {a b c : H}

theorem Ready.more [Fintype H] (h : Ready F a b c) :
    Ready (fun x => subdivide (F x) a b) (inl a) tip (inl c) := by
  refine ⟨Pad.uniform h.uniform a b h.edge (fun x => h.sym x _ _ (h.edge x)),
    fun x => Pad.symm (h.sym x),fun x => subdivide_support (h.uniform.simple _)
      (h.uniform.simple x) (h.support x) a b,fun _ => .inl rfl,?_,?_,?_⟩
  · intro x hc
    have ab : a ≠ b := by
      intro eq
      exact h.uniform.simple x b (eq ▸ h.edge x)
    exact Pad.insert (h.available x) c h.ca h.cb
      (Pad.contract (h.edge x) (h.sym x _ _ (h.edge x)) ab hc)
  · exact fun eq => h.ca (inl.inj eq)
  · simp

theorem Ready.equiv [Fintype H] (h : Ready F a b c) (x : A → Bool) :
    Hamiltonian (subdivide (F x) a b) ↔ Hamiltonian (F x) := by
  have ab : a ≠ b := fun eq => h.uniform.simple x b (eq ▸ h.edge x)
  refine ⟨Pad.contract (h.edge x) (h.sym x _ _ (h.edge x)) ab,?_⟩
  intro hc
  obtain ⟨g,hg,_⟩ := Pad.insert (h.available x) c h.ca h.cb hc
  exact ⟨g,hg⟩

end DenseHC.Join
