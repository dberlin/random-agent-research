module

public import DenseHCJoinPromise
public import DenseHCEdges

@[expose] public section

namespace DenseHC.Join
variable {W : Type} [Fintype W]

/-- In every legal graph of this degree profile, deleting the out-neighbors
    of a low-degree vertex prevents it from reaching another survivor. -/
theorem Profile.upper {t : ℕ} {G : DGraph W} {u : Bool} (p : Profile t G)
    (legal : Legal u G) (room : t + 2 ≤ Fintype.card W) : ¬Connected (t+1) G := by
  classical
  obtain ⟨large,hl,d,_,lo,eq⟩ := p
  have ex : ∃ v, ¬large v := by
    by_contra! all
    let e : {v // large v} ≃ W := ⟨Subtype.val,fun v => ⟨v,all v⟩,fun _ => rfl,fun _ => rfl⟩
    have hc : count large = Fintype.card W := (Nat.card_congr e).trans Nat.card_eq_fintype_card
    omega
  obtain ⟨v,hv⟩ := ex
  have hc : count (G v) = t := (eq v).1.trans (lo v hv)
  intro con
  have step (i j) (_ : ¬G v i) (hj : ¬G v j) (he : G i j) (hi : i = v) : j = v :=
    False.elim (hj (hi ▸ he))
  have only := con (G v) (by omega) (fun i => i = v) step v (legal.1 v) rfl
  let e : {j // ¬G v j} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨v,legal.1 v⟩,fun i => Subtype.ext (only i.val i.property).symm,fun _ => rfl⟩
  have one : Fintype.card {j // ¬G v j} = 1 := (Fintype.card_congr e).trans Fintype.card_unit
  have tot := Fintype.card_congr (Equiv.sumCompl (G v))
  rw [Fintype.card_sum,one] at tot
  rw [count,Nat.card_eq_fintype_card] at hc
  omega

/-- The graph promise is preserved exactly when restricting the circuit
    inputs to nonloops or to the strict upper triangle. -/
def HardEdges {n : ℕ} (u : Bool) (t : ℕ) (G : DGraph (Fin n)) (s : ℕ) :=
  PromiseCircuit (fun x : Position n u → Bool => SameDegrees (readEdges x) G ∧ Connected t (readEdges x))
    (fun x => Hamiltonian (readEdges x)) s

theorem HardEdges.matrix {n t s : ℕ} {u : Bool} {G : DGraph (Fin n)} (hc : HardEdges u t G s) :
    HardClass u t G s := by
  obtain ⟨m,hm,f,d,hf⟩ := hc
  refine ⟨m,hm,_,d.rename (compress u) ?_,?_⟩
  · rintro g ⟨p,rfl⟩
    exact ⟨p.val,rfl⟩
  · rintro x ⟨hl,hd,ht⟩
    have eq := compress_legal hl
    have good : SameDegrees (readEdges (compress u x)) G ∧ Connected t (readEdges (compress u x)) := by
      rw [eq]; exact ⟨hd,ht⟩
    change f (compress u x) = true ↔ Hamiltonian (graphOf x)
    rw [← eq]
    exact hf (compress u x) good

end DenseHC.Join
