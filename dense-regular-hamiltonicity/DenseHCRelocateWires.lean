module

public import DenseHCRelocate

@[expose] public section

namespace DenseHC.Factor

variable {V I : Type} {F : DGraph V} {p : Labels V I}

def SupportedCell (p : Labels V I) (F : DGraph V) (a : V) : Prop :=
  ∃ v, Isolate F v ∧ p.row v = p.row a ∧ p.col v = p.col a

/-- In a consistent two-coloring, each available singleton forces equality
on its entire intrinsic cell. This implements contraction without enumerating
fragments, including when consecutive moved edges share an old endpoint. -/
theorem SupportedCell.agree {a : V} (h : SupportedCell p F a)
    {P : V → Prop} {L : I → Prop}
    (ends : ∀ i, EndRow F i → (P i ↔ L (p.row i)))
    (starts : ∀ j, StartCol F j → (P j ↔ L (p.col j))) : L (p.row a) ↔ L (p.col a) := by
  obtain ⟨v,⟨hr,hc⟩,er,ec⟩ := h
  rw [← er, ← ec]
  exact (ends v hr).symm.trans (starts v hc)

theorem Relocation.wired {i j x y : V} (h : Relocation p F i j x y) (hw : Wired p F)
    (hx : SupportedCell p (move F i j x y) x) (hy : SupportedCell p (move F i j x y) y) :
    Wired p (move F i j x y) := by
  intro P L fixed ends starts
  have sx := starts x ((h.start_change x).mpr (Or.inr ⟨h.ne,h.src.2⟩))
  have ey := ends y ((h.end_change y).mpr (Or.inr ⟨h.ne.symm,h.dst.1⟩))
  have ex := sx.trans (hx.agree ends starts).symm
  have sy := ey.trans (hy.agree ends starts)
  have ei := ends i ((h.end_change i).mpr (Or.inl rfl))
  have sj := starts j ((h.start_change j).mpr (Or.inl rfl))
  rw [h.sameRow] at ei
  rw [h.sameCol] at sj
  have link := fixed x y (Or.inr rfl)
  have old : P i ↔ P j :=
    (ei.trans ex.symm).trans (link.trans (sy.trans sj.symm))
  apply hw P L
  · intro a b hab
    by_cases he : (a,b) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact old
    exact fixed _ _ (Or.inl ⟨hab,he⟩)
  · intro a ha
    by_cases ax : a = x
    · subst a; exact ex
    exact ends _ ((h.end_change _).mpr (Or.inr ⟨ax,ha⟩))
  · intro a ha
    by_cases ay : a = y
    · subst a; exact sy
    exact starts _ ((h.start_change _).mpr (Or.inr ⟨ay,ha⟩))

/-- The replacement is chosen in G. Old arcs need only be in the larger
graph; they need not have positive factor weight. -/
theorem CertificateForest.relocate {G : DGraph V} {L : ℕ} (h : CertificateForest G p L F)
    {i j x y : V} (e : Relocation p F i j x y) (edge : G x y)
    (hx : SupportedCell p (move F i j x y) x) (hy : SupportedCell p (move F i j x y) y) :
    CertificateForest G p L (move F i j x y) := by
  refine ⟨e.newForest, ?_, ?_, e.arc_count.trans_le h.small, e.balanced h.balance,
    e.wired h.wired hx hy⟩
  · rintro a b (⟨he,_⟩|he)
    · exact h.actual _ _ he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he; exact edge
  · rintro a b (⟨he,_⟩|he)
    · exact h.unequal _ _ he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [← e.sameRow, ← e.sameCol]
      exact h.unequal _ _ e.old

end DenseHC.Factor
