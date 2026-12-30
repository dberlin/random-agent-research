module

public import DenseHCJoinLabels
public import DenseHCJoinFamily

@[expose] public section

namespace DenseHC.Join
variable {W H U I B : Type} [Fintype H] [Fintype U] [Fintype W]

/-- A fixed labeled pair of degrees, preserving strong connectivity under
    fewer than t deletions, for a signed family of spanning-path instances. -/
theorem complete_path [Nonempty H] [Nonempty U] [Nonempty (I × B)]
    {G : (I × B → Bool) → DGraph H} (p : PathData G)
    (ok : ∀ x, HasPath (G x) ↔ ¬Distinct x) (e : W ≃ V H U) (u : Bool) :
    ∃ F : DGraph W, Legal u F ∧ Profile (Fintype.card (Big H U)) F ∧
      Connected (Fintype.card (Big H U)) F ∧ ∀ s : ℕ, HardClass u (Fintype.card (Big H U)) F s →
      HasCircuit (Distinct (I := I) (B := B)) (s+1) := by
  let z : I × B → Bool := fun _ => false
  let R := G z
  let J := fun x => pull e (complete R (G x))
  have symR : Sym R := p.sym z
  have legal (x) : Legal u (J x) :=
    ⟨fun i => simple (p.uniform.simple z) (p.uniform.simple x) (e i),
      fun _ i j => symm symR (p.sym x) (e i) (e j)⟩
  have con (x) : Connected (Fintype.card (Big H U)) (J x) :=
    connected_pull e (connected symR (p.sym x) (p.uniform.simple z) (p.compatible x) (p.uniform.fixed x))
  have fixed (x) : SameDegrees (J x) (J z) := by
    intro i
    have hx := counts_pull e (p.uniform.fixed x) symR (p.sym x) i
    have hz := counts_pull e (p.uniform.fixed z) symR symR i
    exact ⟨hx.1.trans hz.1.symm,hx.2.trans hz.2.symm⟩
  have uniform : Uniform J :=
    ⟨fun x => (legal x).1,fun i j => literal R p.uniform.literal (e i) (e j),
      fun i => stable_of_card fun x => (fixed x i).1,fun i => stable_of_card fun x => (fixed x i).2⟩
  refine ⟨J z,legal z,profile_pull e (p.uniform.fixed z) symR symR,con z,?_⟩
  intro s hc
  refine ed_of_hc (F := fun x => Hamiltonian (graphOf x))
    (Good := fun x => Legal u (graphOf x) ∧ SameDegrees (graphOf x) (J z) ∧
      Connected (Fintype.card (Big H U)) (graphOf x)) uniform.signed ?_ ?_ hc
  · intro x
    simp only [graph_matrix]
    exact ⟨legal x,fixed x,con x⟩
  · intro x
    simp only [graph_matrix]
    exact (ham_pull e _).trans ((tour_iff symR (p.sym x)).trans (ok x))

theorem hard_at_order {h t w : ℕ} (hh : 8 ≤ h) (ht : h+2 ≤ t) (hw : 1 ≤ w)
    (fits : areaFactor * bits w ≤ ((h-2)/3)^2) (u : Bool) :
    ∃ G : DGraph (Fin (h+2*t-1)), Legal u G ∧ Profile t G ∧ Connected t G ∧
      ∀ s : ℕ, HardClass u t G s →
        HasCircuit (Distinct (I := Fin (2^w)) (B := Fin (2*w))) (s+1) := by
  obtain ⟨H,fh,nh,G,card,p,ok⟩ := path_at_order hh hw fits
  let U := Fin (t-h-1)
  have : Nonempty U := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin (2^w) × Fin (2*w)) :=
    ⟨⟨⟨0,by positivity⟩,⟨0,by positivity⟩⟩⟩
  have sz : Fintype.card (Big H U) = t := by
    simp only [Big,Small,Pad.Added,U,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  have eq : Fintype.card (Fin (h+2*t-1)) = Fintype.card (V H U) := by
    simp only [V,Big,Small,Pad.Added,U,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  simpa only [sz] using complete_path p ok (Fintype.equivOfCardEq eq) u

end DenseHC.Join
