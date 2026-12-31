module

public import LogRecurrence
public import LadderConsequences

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Multi.ParityEdges Multi.LadderConsequences Finset

def candidate (b d seed : ℕ) : Cube b := fun i => (stream d seed b)[i.val]?.getD false

/-- Enumerate a superset of the field hitting list. The field is used only
    to prove a seed exists, and a seed is just an integer below 2^(2d). -/
theorem hit {b k d : ℕ} (hk : k < b) (hd : 0 < d) (enough : b*2^(k+1) < 2^d)
    (S : Finset (Fin b)) (small : S.card ≤ k) (target : Cube b) :
    ∃ seed < 2^(d+d), parity (candidate b d seed) = true ∧
      ∀ i ∈ S, candidate b d seed i = target i := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 d
  let : Fintype F := Fintype.ofFinite _
  have card : b*2^(k+1) < Fintype.card F := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 d hd.ne']
    exact enough
  obtain ⟨z,lam,pins,total⟩ := gf2_hitting_list hk card S small (fun i => (target i).toNat) 1
  obtain ⟨taps,recurs⟩ := field_recurrence (GaloisField.finrank 2 hd.ne') z lam
  obtain ⟨seed,lt,eq⟩ := covers (d := d) (fun i => lam (z^i)) taps recurs
  let x := candidate b d seed
  have one (i : Fin b) : x i = decide (lam (z^i.val) = 1) := by simp [x,candidate,eq]
  have binary : ∀ t : ZMod 2, ((decide (t = 1)).toNat : ZMod 2) = t := by decide
  have sum : ((∑ i, (x i).toNat : ℕ) : ZMod 2) = 1 := by
    rw [Nat.cast_sum]
    simpa only [one,binary] using total
  refine ⟨seed,lt,?_,?_⟩
  · have e := congrArg ZMod.val sum
    rw [ZMod.val_natCast] at e
    exact decide_eq_true e
  · intro i hi
    change x i = target i
    rw [one,pins i hi]
    cases target i <;> decide

end Multi.Hard.LogRows
