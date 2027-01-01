module

public import PromiseCodeParity

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Majority
open scoped Classical
namespace Inner

variable {m k H N D : ℕ} {η : ℝ}

variable {d : ℕ}

def slotPair (b : Bool) (u v : Strip m H N) : Bank m H N := fun a => if a=b then u else v

def loss (P : Conditioned m H N D d η) (b : Bool) (z y : Cube (Fin m)) (v : Strip m H N) :=
  ∑ j : Fin N, (P.eval y (slotPair b (mark z j ∅) v)-P.eval y (slotPair b blank v))

private lemma markov {F : Cube (Fin N) → ℝ} (deg : Deg bit D F) (bound : ∀ x, |F x| ≤ 2) :
    |∑ i, (F (Interpolate.singleFlip i)-F (fun _ => true))| ≤ 4*(D:ℝ)^2 := by
  have unit (x) : |F x/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [bound x]
  have a := singleton_drop_sum_le (deg.div 2) unit
  have b := singleton_drop_sum_le (deg.div 2).neg (fun x => by rw [abs_neg]; exact unit x)
  simp only [neg_sub_neg,← sub_div,← sum_div,sum_sub_distrib] at a b
  rw [sum_sub_distrib,abs_le]
  constructor <;> linarith

lemma loss_one (P : Conditioned m H N D d η) (b : Bool) (z y : Cube (Fin m)) (v : Strip m H N)
    (opp : 1 ≤ sgn (!b)*weight y) (acc : |readout v - mean y| ≤ η) :
    |loss P b z y v| ≤ 4*(D:ℝ)^2 := by
  let f := fun u : Cube (Fin N) => slotPair b (fill z ∅ u) v
  have l : Deg bit D (fun u => P.eval y (f u)) := by
    apply P.hint y f
    intro a i
    by_cases e : a=b
    · simp only [f,slotPair,ite_eq_left e]
      exact fill_degree ..
    simp only [f,slotPair,ite_eq_right e]
    exact Deg.constant _
  have cap (u) : |P.eval y (f u)| ≤ 2 := by
    have ok : Accept η y (f u) (!b) := ⟨opp,by simpa [f,slotPair] using acc⟩
    have a := abs_le.mp (P.approx _ _ _ ok)
    have t := abs_le.mp (abs_sgn (!b)).le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [f,clear,loss,mark] using markov l cap

lemma loss_degree (P : Conditioned m H N D d η) (b : Bool) (z y : Cube (Fin m)) (j : Fin N) :
    Deg GapFace.coord D (fun s => loss P b z y (mark y j s)) := by
  have e (v : Strip m H N) : Deg GapFace.coord D
      (fun s => P.eval y (slotPair b v (mark y j s))) := by
    apply P.hint y (fun s => slotPair b v (mark y j s))
    intro a i
    by_cases h : a=b
    · simp only [slotPair,ite_eq_left h]
      exact Deg.constant _
    simp only [slotPair,ite_eq_right h]
    exact mark_degree ..
  exact Deg.sum univ (fun i s => P.eval y (slotPair b (mark z i ∅) (mark y j s))-
    P.eval y (slotPair b blank (mark y j s))) fun i _ => (e _).sub (e _)

/-- Extrapolation erases the *other* bank with a loss depending on H, not N. -/
lemma loss_opposite (P : Conditioned m H N D d η) (b : Bool) (z y : Cube (Fin m))
    (opp : 1 ≤ sgn (!b)*weight y) (hm : 0 < m) (hp : 0 < H) (np : 0 < N)
    (room : (D:ℝ) ≤ η*H) :
    |loss P b z y blank| ≤ 3^H * (4*(D:ℝ)^2) := by
  let j : Fin N := ⟨0,np⟩
  have h := GapFace.extrapolate univ (loss_degree P b z y j) (ε:=4*(D:ℝ)^2)
    (fun s _ small => loss_one P b z y _ opp (calibrated y j s hm hp small room))
  simpa only [erase,card_univ,Fintype.card_fin] using h

end Inner

end PartialComposition.Unbounded.PromiseCode
