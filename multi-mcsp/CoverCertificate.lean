module

public import CoverPayload

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Finset Classical OrderReversal
attribute [local instance high] columnEq
variable {n : ℕ} (E : Finset (Finset (Fin n)))

/-- Only the number of gates, not their values, occurs in the header
    and supplied reduction data. Both orders of target columns are free. -/
def graphPrefix (g : ℕ) (a : Equiv.Perm (Fin (aux n).card)) (b : Equiv.Perm (Fin E.card)) :=
  let z := (matrix (code n) (aux n) E []).reorder a b (Equiv.refl _)
    (verifierRows (witness E 0 []))
  fields n (aux n).card E.card g z.h ++
    (block z.incidence ++ (block z.edgeAt ++ block z.auxAt))

lemma certificate_tape (s : ℕ) (l : List (Bits (CodeBit n)))
    (a : Equiv.Perm (Fin (aux n).card)) (b : Equiv.Perm (Fin E.card)) :
    let z := matrix (code n) (aux n) E (l.map readBits)
    (z.reorder a b (Equiv.refl _) (verifierRows (witness E s l))).tape =
      graphPrefix E l.length a b ++ (witness E s l).pack := by
  intro z
  let q := z.reorder a b (Equiv.refl _) (verifierRows (witness E s l))
  let f := fun (g : ℕ) (payload : List Bool) =>
    fields n (aux n).card E.card g q.h ++
      (block q.incidence ++ (block q.edgeAt ++ (block q.auxAt ++ payload)))
  have he : q.g = l.length := List.length_map _
  have hp : block q.gateAt = (witness E s l).pack :=
    gate_payload (witness E s l) (code n) (aux n) E a b
  refine (show f q.g (block q.gateAt) = f l.length (witness E s l).pack from
    congr (congrArg f he) hp).trans ?_
  unfold f graphPrefix
  simp only [List.append_assoc]
  rfl

/-- One polynomial-clock machine works on every accepted *particular*
    witness. Its final field is the very list of bits packed by the
    verifier; no gate parents, optimality proof or auxiliary marks are read. -/
theorem verified_extraction : ∃ w : Writer, TM.Prints (TM.emitted w) ∧ Charged w ∧
    ∀ {n : ℕ} (E : Finset (Finset (Fin n))) (he : Graph E), 2 ≤ n →
      (∀ v, #{e ∈ E | v ∈ e} = 3) → ∀ s (l : List (Bits (CodeBit n))),
      verify (columns E) s l = true →
      let J := base E + coverPrice E he
      ∃ C : Finset (Fin n), Cover E C ∧ base E + C.card ≤ l.length ∧ l.length ≤ s ∧
        J ≤ 1030 * coverPrice E he ∧ C.card - coverPrice E he ≤ l.length - J ∧
        ∀ a b, TM.emitted w (graphPrefix E l.length a b ++ (witness E s l).pack) =
          List.ofFn (fun i : Fin n => decide (i ∈ C)) := by
  obtain ⟨w,clock,cost,hw⟩ := extraction_loss
  refine ⟨w,clock,cost,?_⟩
  intro n E he hn cubic s l accept J
  obtain ⟨len,prog,read⟩ := witness_program accept
  obtain ⟨_,factor,h⟩ := hw E he hn cubic
  obtain ⟨C,cover,_,lower,loss,out⟩ := h _ prog read
  rw [List.length_map] at lower loss
  refine ⟨C,cover,?_,len,factor,loss,?_⟩
  · omega
  intro a b
  rw [← certificate_tape E s l a b]
  exact out a b (Equiv.refl _) (verifierRows (witness E s l))

end Multi.CoverScan
