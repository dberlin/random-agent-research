module

public import DenseHCJoinConnected
public import DenseHCJoinTour

@[expose] public section

namespace DenseHC.Join
open Sum
variable {W H U : Type}

def pull (e : W ≃ H) (G : DGraph H) : DGraph W := fun i j => G (e i) (e j)

theorem count_pull (e : W ≃ H) (p : H → Prop) : count (fun i => p (e i)) = count p :=
  Nat.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))

theorem connected_pull {t : ℕ} (e : W ≃ H) {G : DGraph H} (hc : Connected t G) :
    Connected t (pull e G) := by
  intro D hd P step i hi h j hj
  let d := fun v => D (e.symm v)
  let p := fun v => P (e.symm v)
  have lt : count d < t := (count_pull e.symm D).trans_lt hd
  have mv (v w) (hv : ¬d v) (hw : ¬d w) (he : G v w) : p v → p w := by
    apply step _ _ hv hw
    simpa only [pull,e.apply_symm_apply] using he
  simpa only [p,e.symm_apply_apply] using hc d lt p mv (e i) (by simpa [d] using hi)
    (by simpa [p] using h) (e j) (by simpa [d] using hj)

private theorem transfer (e : W ≃ H) {G : DGraph H} (hc : Hamiltonian G) : Hamiltonian (pull e G) := by
  obtain ⟨f,hf⟩ := hc
  refine ⟨fun i => e.symm (f (e i)),fun i => ?_,?_⟩
  · unfold pull
    rw [e.apply_symm_apply]
    exact hf.1 _
  · intro P step i hi j
    have mv (v) (hv : P (e.symm v)) : P (e.symm (f v)) := by simpa using step _ hv
    simpa using hf.2 (fun v => P (e.symm v)) mv (e i) (by simpa using hi) (e j)

theorem ham_pull (e : W ≃ H) (G : DGraph H) : Hamiltonian (pull e G) ↔ Hamiltonian G := by
  refine ⟨fun h => ?_,transfer e⟩
  have eq : pull e.symm (pull e G) = G := by funext i j; simp [pull]
  exact eq ▸ transfer e.symm h

variable [Fintype H] [Fintype U]

theorem counts_pull (e : W ≃ V H U) {R G : DGraph H} (h : SameDegrees G R)
    (hr : Sym R) (hg : Sym G) (i : W) :
    count (pull e (complete R G) i) = degree H U (e i) ∧
    count (fun j => pull e (complete R G) j i) = degree H U (e i) := by
  have h₁ := count_pull e (complete R G (e i))
  have h₂ := count_pull e (fun j => complete R G j (e i))
  have eq := both_counts h hr hg (e i)
  exact ⟨h₁.trans eq.1,h₂.trans eq.2⟩

theorem profile_pull [Fintype W] (e : W ≃ V H U) {R G : DGraph H} (h : SameDegrees G R)
    (hr : Sym R) (hg : Sym G) : Profile (Fintype.card (Big H U)) (pull e (complete R G)) := by
  let large := fun v : V H U => ∃ t, v = high t
  have card : count large = Fintype.card (Big H U) := by
    let f : Big H U → {v // large v} := fun t => ⟨high t,t,rfl⟩
    have bij : Function.Bijective f := by
      constructor
      · intro t u he
        exact inr.inj (inr.inj (congrArg Subtype.val he))
      · rintro ⟨_,t,rfl⟩
        exact ⟨t,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans Nat.card_eq_fintype_card
  refine ⟨fun i => large (e i),(count_pull e large).trans card,fun i => degree H U (e i),
    ?_,?_,counts_pull e h hr hg⟩
  · rintro i ⟨t,he⟩
    change degree H U (e i) = _
    rw [he,Fintype.card_congr e]
    change Fintype.card H + Fintype.card (Small H U) =
      Fintype.card (H ⊕ Small H U ⊕ Big H U) - Fintype.card (Big H U)
    simp only [Fintype.card_sum]
    omega
  · intro i hi
    change degree H U (e i) = _
    rcases he : e i with j|(s|t)
    · rfl
    · rfl
    · exact False.elim (hi ⟨t,he⟩)

end DenseHC.Join
