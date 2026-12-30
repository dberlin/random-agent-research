module

public import DenseHCPath
public import DenseHCJoinStable
public import DenseHCFamily

@[expose] public section

namespace DenseHC.Join
variable {I B W : Type}

theorem triple_ready [Fintype W] (r : SignedReduction I B W true) (i : W) :
    Ready (fun x => triple (graphOf (r.p x))) (tin i) (mid i) (tout i) := by
  refine ⟨(uniform_of_reduction r).triples,fun x => triple_symm _,
    fun x => triple_support (r.legal _).1 (r.legal x).1,fun _ => rfl,?_,by simp,by simp⟩
  intro x hc
  obtain ⟨g,hg⟩ := (triple_iff _).mp hc
  exact ⟨along g,along_iff.mpr hg,rfl⟩

theorem path_at_order {h w : ℕ} (hh : 8 ≤ h) (hw : 1 ≤ w)
    (fits : areaFactor * bits w ≤ ((h-2)/3)^2) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W)
      (G : (Fin (2^w) × Fin (2*w) → Bool) → DGraph W),
      Fintype.card W = h ∧ PathData G ∧ ∀ x, HasPath (G x) ↔ ¬Distinct x := by
  obtain ⟨r⟩ := square_root true w ((h-2)/3) hw fits
  let i : Fin ((h-2)/3) := ⟨0,by omega⟩
  have sz : Fintype.card (Triple (Fin ((h-2)/3))) + 2 ≤ h := by
    simp only [Triple,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨W,fw,nw,G,card,p,ok⟩ := (triple_ready r i).path_order h sz
  exact ⟨W,fw,nw,G,card,p,fun x => (ok x).trans ((triple_iff _).trans (r.correct x))⟩

end DenseHC.Join
