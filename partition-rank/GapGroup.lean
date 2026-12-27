module

public import GapTriples
public import GapLayer

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

variable {K : Type*} [Field K] {I G : Type}

def hits (a : I → G) (i j : I) : ZMod 3 := if a i = a j then 1 else 0

def swap (a b : I → G) (i j : I) : K := if paired a b i j then 0 else 1

private theorem paired_sum (a b c : I → G) (i j : I) (h : three a b c i j) :
    hits a i j + hits b i j + hits c i j = 0 := by
  unfold hits
  rw [show a i = a j ↔ c i = c j from h.1,show b i = b j ↔ c i = c j from h.2]
  split <;> decide

private def block (a b c d e f : I → G) (i j : I) : K :=
  (if three a c e i j then 1 else 0) * (if three b d f i j then 1 else 0)

set_option maxHeartbeats 1200000 in
private theorem grouping (hz : (2:K) = 0) (a b c d e f : I → G) (i j : I) :
    block a b c d e f i j + block a b c d f e i j +
      (block a b d c e f i j + block a b d c f e i j) =
    swap (K := K) a b i j * swap c d i j * swap e f i j := by
  unfold block swap three paired
  have h2 : (1:K)+1 = 0 := by rw [one_add_one_eq_two,hz]
  by_cases ha : a i = a j <;> by_cases hb : b i = b j <;>
    by_cases hc : c i = c j <;> by_cases hd : d i = d j <;>
    by_cases he : e i = e j <;> by_cases hf : f i = f j <;>
    simp only [ha,hb,hc,hd,he,hf,iff_true,iff_false,not_true,and_true,and_false,
      ↓reduceIte,mul_one,mul_zero,zero_add,add_zero,h2]

variable {D : Type} [Fintype D] [DecidableEq D]

theorem group_cost (ψ : AddChar (ZMod 3) K) (hp : ψ.IsPrimitive) (hz : (2:K) = 0)
    (hn : (Fintype.card (Tri D) : K) = 1) (a b c d e f : I → Tri D) :
    Rect (fun i j => hits a i j + hits b i j + (hits c i j + hits d i j) +
      (hits e i j + hits f i j) = 0)
      (fun i j => swap (K := K) a b i j * swap c d i j * swap e f i j)
      (841 * (Fintype.card (Tri D):ℝ)^4) := by
  let P (i j : I) := hits a i j + hits b i j + (hits c i j + hits d i j) +
      (hits e i j + hits f i j) = 0
  let N := (29/2 * (Fintype.card (Tri D):ℝ)^2)^2
  have aux (r s t u : I → Tri D) (h : ∀ i j,
      hits r i j + hits s i j + (hits t i j + hits u i j) =
      hits c i j + hits d i j + (hits e i j + hits f i j)) :
      Rect P (block (K := K) a b r s t u) N := by
    unfold N block
    rw [sq]
    refine (three_rect ψ hp hn a r t).mul (three_rect ψ hp hn b s u) ?_
    intro i j ha hb
    unfold P
    rw [add_assoc _ _ (hits e i j + hits f i j),← h i j]
    calc
      _ = (hits a i j + hits r i j + hits t i j) + (hits b i j + hits s i j + hits u i j) := by abel
      _ = 0 := by rw [paired_sum _ _ _ _ _ ha,paired_sum _ _ _ _ _ hb,add_zero]
  have h₁ := (aux c d e f (by intros; rfl)).add (aux c d f e (by intros; abel))
  have h₂ := (aux d c e f (by intros; abel)).add (aux d c f e (by intros; abel))
  exact ((h₁.add h₂).mono (by unfold N; linarith)).cong (grouping hz a b c d e f)

end PureWords.Gap
end
