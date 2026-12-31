module

public import WorstProduct

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset LocalRead ParityPrice
open scoped Classical
variable {N : ℕ} {X : Board N}

/-- Both positions and mixed-radix indices are in their original order. -/
def record (h : Separated X) (i : Index N) (p : Position N) : ℕ :=
  key h (plan N) (unpack N (plan N) i) (position N (plan N) p)

def Determines (h : Separated X) (S : Finset (Position N)) : Prop :=
  ∀ i j, (∀ p ∈ S, record h i p = record h j p) →
    colorAt N (plan N) (unpack N (plan N) i) = colorAt N (plan N) (unpack N (plan N) j)

private def leafMove (selected : Prop) : Moves := fun b c a =>
  selected → b = false ∧ c = false ∧ a = 0

private lemma leaves (l : List ℕ) (p : Prop) [Decidable p] :
    Profile l false 1 (if p then 1 else 0) (leafMove p) := by
  by_cases hp : p
  · rw [ite_eq_left hp]
    exact ⟨by norm_num,fun _ => ⟨rfl,rfl,rfl⟩,fun u => by norm_num at u,
      fun u => by norm_num at u,fun no => by contradiction⟩
  rw [ite_eq_right hp]
  exact ⟨le_rfl,fun _ => ⟨rfl,rfl,rfl⟩,fun _ _ _ => ⟨0,fun u => (hp u).elim⟩,
    fun _ => ⟨0,fun u => (hp u).elim⟩,fun no => by contradiction⟩

theorem projection (large : 16 ≤ depth N) (h : Separated X)
    (S : Finset (Position N)) (det : Determines h S) :
    gain N ^ ((plan N).length-2) * product X (plan N) ≤ (S.card:ℝ) := by
  let e := position N (plan N)
  let T := S.map e.toEmbedding
  let P := fun p => leafMove (p ∈ T)
  have force : Forces h (plan N) P := by
    intro x y pairs
    obtain ⟨i,rfl⟩ := (unpack N (plan N)).surjective x
    obtain ⟨j,rfl⟩ := (unpack N (plan N)).surjective y
    apply det i j
    intro p hp
    obtain ⟨b,c,a,u,ok⟩ := pairs (e p)
    obtain ⟨rfl,rfl,rfl⟩ := ok (mem_map.mpr ⟨p,hp,rfl⟩)
    rw [diff_zero] at u
    change record h i p ^^^ record h j p = 0 at u
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using
      congrArg (fun v => v ^^^ record h j p) u
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  have bound := lower large h (plan N) total.le chain P (fun p => if p ∈ T then 1 else 0)
    false 1 zero_lt_one (fun p => leaves _ _) force
  have sub : T ⊆ sites N (plan N) := by
    rw [← sites_map]
    exact map_subset_map.mpr (subset_univ _)
  rw [sum_ite_mem,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,mul_one,mul_one] at bound
  exact bound.trans_eq (congrArg Nat.cast (card_map _))

end PartialComposition.Secret.Linear.Worst
