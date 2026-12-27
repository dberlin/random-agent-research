module

public import RankReturn

@[expose] public section
noncomputable section
namespace PartitionRank.Center
open Classical Finset Probe Contract GraphWitness

variable {X F : Type*} [Field F] [Fintype X] {k r : ℕ}

/-- Use a preassigned number of probe columns even when fewer than `r`
products in the presentation keep the endpoints together. -/
theorem prepare (o : X) {T : (Slot (Fin k) → X) → F} (h : Cost T r) :
    ∃ v : Fin k → Fin r → RatFamily (Vars k (Fin r) X) F,
      Outer (matrix (embed k (Fin r) X F) (probe v) T) r := by
  obtain ⟨J,instJ,s,a,hJ,hs,sol⟩ := equations o h
  cases isEmpty_or_nonempty J with
  | inl hJ => exact ⟨0,sol _ _ _ (fun j => isEmptyElim j)⟩
  | inr hne =>
    let e : J → Fin r := fun j => ⟨(Fintype.equivFin J j).val,
      lt_of_lt_of_le (Fintype.equivFin J j).isLt hJ⟩
    have inj : Function.Injective e := by
      intro i j h
      apply (Fintype.equivFin J).injective
      exact Fin.ext (congrArg (fun l : Fin r => l.val) h)
    let f := Function.invFun e
    have left : Function.LeftInverse f e := Function.leftInverse_invFun inj
    obtain ⟨z,v,he,hz⟩ := affine_probes (fun j => s (f j)) (fun j => hs (f j))
      (fun j => a (f j)) (fun _ y => y)
    have eq : z = probe v := funext fun i => funext (he i)
    refine ⟨v,sol _ _ _ ?_⟩
    intro j
    have hj := hz (e j)
    rw [left j,eq] at hj
    refine Eq.trans ?_ hj
    exact sum_congr univ_eq (fun _ _ => rfl)

def sides (U V : Set X) : Slot (Fin k) → Set X
  | none => U
  | some none => V
  | some (some _) => Set.univ

/-- A rank bound on a cut determines a probe value *after* the cut is
chosen. No factorization of the cut outside its specified entries is used. -/
theorem cut_probe (o : X) {T : (Slot (Fin k) → X) → F} {U V : Set X}
    (h : Fits T (sides U V) r) :
    ∃ v : Fin k → Fin r → RatFamily (Vars k (Fin r) X) F,
      Rectangle (matrix (embed k (Fin r) X F) (probe v) T) U V r := by
  obtain ⟨B,hb,e⟩ := h
  obtain ⟨v,hv⟩ := prepare o hb
  refine ⟨v,_,hv,?_⟩
  intro i hi j hj
  apply sum_congr univ_eq
  intro y _
  have h : Accepts (sides U V) (put i j y) := by
    rintro (_|_|l)
    · exact hi
    · exact hj
    · exact Set.mem_univ _
  rw [e _ h]

end PartitionRank.Center
end
