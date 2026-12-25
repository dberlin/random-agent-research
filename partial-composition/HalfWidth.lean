module
public import HalfOrient
public import HalfPack
public import HalfParity

@[expose] public section
namespace PartialComposition.Secret.Linear
open Unbounded ParityPrice
open scoped Classical
noncomputable section
variable {N : ℕ} {l : List ℕ}

/-- Keep half the seed groups as independent parity inputs. Across all
    later expansions the opposite rails have exactly half the final width. -/
theorem half_width (large : 16 ≤ depth N) (v : Valid N) (ne : l ≠ [])
    (fit : Fits N l) (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∃ (A : Type) (_ : Fintype A) (g : Promise (Cube A)) (r : Rails v l g),
      (∀ ε : ℝ, 0 ≤ ε → ε * 2 ^ (groups N ^ l.length / 2) < 1 →
        groups N ^ l.length ≤ 2 * udeg (ordinary A) g ε) ∧ ∀ i, InRows N 2 l (r.wire i) := by
  obtain ⟨L,t,rfl⟩ : ∃ (L : List ℕ) (t : ℕ), l = L ++ [t] := by
    cases e : l.reverse with
    | nil => exact False.elim (ne (by simpa using congrArg List.reverse e))
    | cons t L => exact ⟨L.reverse,t,by simpa using congrArg List.reverse e⟩
  obtain ⟨D,J,c,f,sub,size,⟨start⟩,flip,legal⟩ := parity_seed large v t
  obtain ⟨A,B,ia,ib,g,r,pack,_,block,wire,value,packed⟩ :=
    packed_rails large v t L fit chain f start
  have kp : 0 < groups N := by unfold groups; positivity
  let _ : Nonempty B := Fintype.card_pos_iff.mp (block.symm ▸ Nat.pow_pos kp)
  have count : groups N ^ (L ++ [t]).length = 2 * (J.card * Fintype.card B) := by
    rw [List.length_append,List.length_singleton,pow_succ',block,← Nat.mul_assoc,size]
  refine ⟨A,ia,g,r,?_,packed⟩
  intro ε lo hi
  rw [count,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hi
  rw [count]
  exact Nat.mul_le_mul_left 2 (orient_degree sub c flip f legal g pack wire value lo hi)

#check half_width
#print axioms half_width
end
end PartialComposition.Secret.Linear
