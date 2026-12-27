module

public import RankApproximate
public import RankFiniteLift

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Chart Release

universe u
variable {E I X : Type*} {F : Type u} [Field F] [Fintype I] [Nontrivial I] [Fintype X]

def accuracy (A : ℕ → ℕ) (d K : ℕ) := 4 * A d * K + 1

theorem half_budget (A : ℕ → ℕ) (d K n : ℕ) (hk : 0 < K) :
    A d * (2*(K*n/accuracy A d K)) ≤ n/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  apply Nat.le_of_mul_le_mul_left _ hk
  let m := K*n/accuracy A d K
  calc
    _ = (4*A d*K)*m := by unfold m; ring
    _ ≤ accuracy A d K * m := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ _ := Nat.mul_div_le _ _

theorem finite_undo [Fintype F] {A : ℕ → ℕ} (cy : Analytic.{u} A X)
    {l r : E → I} (e : E) (ne : l e ≠ r e) {T : (I → X) → F} {K n : ℕ}
    (hk : 0 < K) (hn : 0 < n)
    (size : fieldSize (Fintype.card I - 1) (accuracy A (Fintype.card I) K) ≤ Fintype.card F)
    (h : Completes (reduced l e) (reduced r e) (selector (l e) (r e) T) (K*n)) :
    ∃ W, Cost W (diagonalLoss (Fintype.card I - 1) * K * n) ∧ BoxBound l r (T-W) (n/2) := by
  cases isEmpty_or_nonempty X with
  | inl emp =>
    exact ⟨0,Cost.zero.mono (Nat.zero_le _),fun _ _ =>
      ⟨0,Cost.zero.mono (Nat.zero_le _),fun x _ => isEmptyElim (x (l e))⟩⟩
  | inr hx =>
    let k := Fintype.card I - 1
    have big := Fintype.one_lt_card (α := I)
    have eqk : k + 1 = Fintype.card I := by unfold k; omega
    let j : Fin k := ⟨0,by omega⟩
    let : Nontrivial (Axis k) := ⟨none,some j,by simp⟩
    have card : Fintype.card I = Fintype.card (Axis k) := by simp [Axis,eqk]
    obtain ⟨f,hi,_⟩ := label_pair card ne (show (none : Axis k) ≠ some j by simp)
    obtain ⟨D,hd,eq⟩ := h
    let V := fun y => D (y ∘ f.optionCongr)
    have ins (x : Axis k → X) (a : X) :
        V (insertSelector x a) = D (insertSelector (x ∘ f) a) := by
      apply congrArg D; funext i; cases i <;> rfl
    have zero (B : Box k X) (ha : Admissible (f ∘ l) (f ∘ r) B)
        (x : Axis k → X) (hx : Accepts B x) (a : X) (ha' : a ∈ B none) (hne : a ≠ x none) :
        V (insertSelector x a) = 0 := by
      have hadm : Admissible l r (B ∘ f) := ha
      have acc : Accepts (B ∘ f) (x ∘ f) := fun i => hx (f i)
      have mem : a ∈ (B ∘ f) (l e) := by simpa only [Function.comp_apply,hi] using ha'
      rw [ins,selector_box eq hadm acc mem]; simp [hi,hne]
    obtain ⟨W,hw,bound⟩ := approximate cy hx.some (show 1 ≤ k by omega)
      (show 0 < accuracy A (Fintype.card I) K by unfold accuracy; omega) size (Nat.mul_pos hk hn)
      (hd.relabel f.optionCongr) zero
    rw [← mul_assoc] at hw
    rw [eqk] at bound
    refine ⟨_,hw.relabel f.symm,?_⟩
    intro B hb
    have adm : Admissible (f ∘ l) (f ∘ r) (B ∘ f.symm) := fun a => by simpa using hb a
    obtain ⟨U,hu,agree⟩ := bound _ adm
    refine ⟨_,(hu.mono (half_budget _ _ _ _ hk)).relabel f.symm,fun x hx => ?_⟩
    have acc : Accepts (B ∘ f.symm) (x ∘ f.symm) := fun i => hx _
    rw [agree _ acc,Pi.sub_apply,Pi.sub_apply]
    change V (insertSelector (x ∘ f.symm) ((x ∘ f.symm) none)) - _ = _
    rw [ins,← selector_diagonal eq (hb.valid hx)]
    simp [Function.comp_def,← hi]

end PartitionRank
end
