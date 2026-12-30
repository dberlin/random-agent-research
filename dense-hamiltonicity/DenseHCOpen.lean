module

public import DenseHCJoinTriangle

@[expose] public section

namespace DenseHC.Join
open Sum Pad
variable {H A : Type}

def cut (G : DGraph H) (a b : H) : DGraph H := fun i j => G i j ∧ ¬link a b i j

def Leaf (G : DGraph H) (a : H) := ∀ i j, G a i → G a j → i = j

private theorem incident [Fintype H] {G : DGraph H} (hs : Sym G) {a : H}
    (ha : Leaf G a) {f : Added H → Added H} (hf : Tour (hub G) f) :
    f (inl a) = tip ∨ f tip = inl a := by
  obtain ⟨v,hv⟩ := hf.2.surj (inl a)
  rcases v with i|⟨⟩
  · rcases he : f (inl a) with j|⟨⟩
    · have hi := hf.1 (inl i)
      have hj := hf.1 (inl a)
      rw [hv] at hi
      rw [he] at hj
      have eq := ha i j (hs _ _ hi) hj
      subst j
      exact False.elim (hf.2.noPair hv he (k := tip) (by simp) (by simp))
    · exact .inl rfl
  · exact .inr hv

/-- The two leaves use both incidences of the extra connector, so a tour of
    the universal-hub graph already respects the two allowed hub links. -/
theorem hub_iff [Fintype H] {G : DGraph H} {a b : H} (hs : Sym (cut G a b))
    (hne : a ≠ b) (ha : Leaf (cut G a b) a) (hb : Leaf (cut G a b) b) :
    HasPath (cut G a b) ↔ Hamiltonian (subdivide G a b) := by
  constructor
  · rintro ⟨f,hf⟩
    have ia := incident hs ha hf
    have ib := incident hs hb hf
    have ends : (f (inl a) = tip ∧ f tip = inl b) ∨ (f (inl b) = tip ∧ f tip = inl a) := by
      rcases ia with x|x <;> rcases ib with y|y
      · exact False.elim (hne (inl.inj (hf.2.inj (x.trans y.symm))))
      · exact .inl ⟨x,y⟩
      · exact .inr ⟨y,x⟩
      · exact False.elim (hne (inl.inj (x.symm.trans y)))
    refine ⟨f,?_,hf.2⟩
    rintro (i|⟨⟩)
    · have e := hf.1 (inl i)
      rcases he : f (inl i) with j|⟨⟩
      · rw [he] at e; exact e
      · rcases ends with ⟨h,_⟩|⟨h,_⟩
        · exact .inl (inl.inj (hf.2.inj (he.trans h.symm)))
        · exact .inr (inl.inj (hf.2.inj (he.trans h.symm)))
    · change subdivide G a b tip (f tip)
      rcases ends with ⟨_,h⟩|⟨_,h⟩
      · rw [h]; exact .inr rfl
      · rw [h]; exact .inl rfl
  · rintro ⟨f,hf⟩
    refine ⟨f,?_,hf.2⟩
    intro i
    have e := hf.1 i
    generalize f i = j at e ⊢
    rcases i with i|i <;> rcases j with j|j <;> first | exact e | exact trivial

variable {F : (A → Bool) → DGraph H} {a b c : H}

theorem Ready.flip [Fintype H] (h : Ready F a b c) : Ready F b a c := by
  refine ⟨h.uniform,h.sym,h.support,fun x => h.sym x _ _ (h.edge x),?_,h.cb,h.ca⟩
  intro x hc
  obtain ⟨f,hf,e⟩ := h.available x hc
  obtain ⟨g,hg,inv⟩ := reverse_tour (h.sym x) hf
  exact ⟨g,hg,by rw [← e]; exact inv a⟩

theorem Ready.open_iff [Fintype H] (h : Ready F a b c) (ha : ∀ x, Leaf (cut (F x) a b) a)
    (hb : ∀ x, Leaf (cut (F x) a b) b) (x : A → Bool) :
    HasPath (cut (F x) a b) ↔ Hamiltonian (F x) := by
  have hs : Sym (cut (F x) a b) := fun i j =>
    Pad.symm (a := a) (b := b) (h.sym x) (inl i) (inl j)
  have ne : a ≠ b := fun eq => h.uniform.simple x b (eq ▸ h.edge x)
  exact (hub_iff hs ne (ha x) (hb x)).trans (h.equiv x)

end DenseHC.Join
