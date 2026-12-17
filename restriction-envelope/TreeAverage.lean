import TreeModel

noncomputable section
namespace RestrictionEnvelope.Tree
open Finset
variable {ι β : Type} [DecidableEq ι]

theorem sample_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (l : List ι)
    {f g : Finset ι → ℝ} (h : ∀ F, f F ≤ g F) : sample p l f ≤ sample p l g := by
  induction l generalizing f g with
  | nil => exact h ∅
  | cons j l ih =>
    rw [sample,sample]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (by linarith))
      (mul_le_mul_of_nonneg_left (ih fun _ => h _) hp)

theorem sample_add (l : List ι) (p : ℝ) (f g : Finset ι → ℝ) :
    sample p l (fun F => f F + g F) = sample p l f + sample p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons j l ih => simp only [sample,ih]; ring

theorem sample_sub (l : List ι) (p : ℝ) (f g : Finset ι → ℝ) :
    sample p l (fun F => f F - g F) = sample p l f - sample p l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons j l ih => simp only [sample,ih]; ring

theorem sample_mul (l : List ι) (p c : ℝ) (f : Finset ι → ℝ) :
    sample p l (fun F => c * f F) = c * sample p l f := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih => simp only [sample,ih]; ring

theorem sample_const (l : List ι) (p c : ℝ) : sample p l (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [sample,ih]; ring

theorem sample_sum (l : List ι) (p : ℝ) (S : Finset β) (f : β → Finset ι → ℝ) :
    sample p l (fun F => ∑ i ∈ S, f i F) = ∑ i ∈ S, sample p l (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sample_const]
  | @insert i S hi ih => simp only [sum_insert hi,sample_add,ih]

theorem sample_eq (l : List ι) (p : ℝ) {f g : Finset ι → ℝ}
    (h : ∀ F, (∀ j ∈ F, j ∈ l) → f F = g F) : sample p l f = sample p l g := by
  induction l generalizing f g with
  | nil => exact h ∅ (by simp)
  | cons i l ih =>
    rw [sample,sample,ih (f := f) (g := g) (fun F he => h F fun j hj => List.mem_cons_of_mem i (he j hj))]
    congr 2
    apply ih
    intro F he
    apply h
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem i (he j hj)

theorem sample_card_list (l : List ι) (p : ℝ) (hl : l.Nodup) :
    sample p l (fun F => (F.card:ℝ)) = p*l.length := by
  induction l with
  | nil => simp [sample]
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    have eq : sample p l (fun F => ((insert i F).card:ℝ)) =
        sample p l (fun F => (F.card:ℝ)+1) := by
      apply sample_eq
      intro F he
      rw [card_insert_of_notMem (fun h => hi (he i h)),Nat.cast_add,Nat.cast_one]
    rw [sample,eq,sample_add,sample_const,ih hd,List.length_cons,Nat.cast_succ]
    ring

theorem sample_card [Fintype ι] (p : ℝ) :
    sample p univ.toList (fun F : Finset ι => (F.card:ℝ)) = p*Fintype.card ι := by
  rw [sample_card_list _ _ univ.nodup_toList,length_toList,card_univ]
end RestrictionEnvelope.Tree
