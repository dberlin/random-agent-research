module
public import SlotCloud

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset
open scoped Classical
noncomputable section

private theorem image_law {T X : Type} [Fintype T] [Fintype X]
    (u : T → X) (w : T → ℝ) (mass : ∑ t, w t = 1) (pos : ∀ t, 0 ≤ w t) :
    ∃ μ : X → ℝ, (∑ x, μ x) = 1 ∧ (∀ x, 0 ≤ μ x) ∧
      (∀ x, μ x ≠ 0 → ∃ t, w t ≠ 0 ∧ x = u t) ∧
      ∀ f : X → ℝ, ∑ x, μ x * f x = ∑ t, w t * f (u t) := by
  let μ (x : X) := ∑ t, if x = u t then w t else 0
  have eq (f : X → ℝ) : ∑ x, μ x * f x = ∑ t, w t * f (u t) := by
    simp only [μ,sum_mul,ite_mul,zero_mul]; rw [sum_comm]; simp
  refine ⟨μ,by simpa [mass] using eq (fun _ => 1),?_,?_,eq⟩
  · intro x; exact sum_nonneg fun i _ => by split <;> simp [pos]
  · intro x h
    by_contra! bad
    apply h; apply sum_eq_zero; intro i _
    by_cases z : w i = 0
    · simp [z]
    simp [bad i z]

variable {G A : Type} [Fintype G] [Fintype A] [Nonempty G] [Nonempty A]

/-- Zero is the uniform single word; everywhere in the interval we use
    the positive measure with its top group interaction removed. -/
theorem cloud_exists {a : ℝ} (ha : 0 < a) (room : 2 ≤ (Fintype.card A : ℝ)*a) :
    Nonempty (Cloud G A a) := by
  let u (_ : G → A) := ∏ _ : G, uni A
  have total : ∑ z : G → A, u z = 1 := by
    unfold u; rw [← Fintype.prod_sum (κ:=fun _ : G => A) (fun _ _ => uni A)]
    exact prod_eq_one fun _ _ => uniform
  obtain ⟨δ,dm,dp,ds,de⟩ := image_law single u total
    (fun _ => prod_nonneg fun _ _ => by unfold uni; positivity)
  have step (t : ℝ) : ∃ μ : Row G A → ℝ, (∑ x, μ x) = 1 ∧ (∀ x, 0 ≤ μ x) ∧
      (t = 0 → μ = δ) ∧ (a ≤ t → t ≤ 1 → (∀ x, μ x ≠ 0 → dead x) ∧
      ∀ {d : ℕ} {f : Row G A → ℝ}, d < Fintype.card G → Deg (ordinary _).coord d f →
        mean (fun _ : G => law t) (fun x => f (joint x)) = ∑ x, μ x * f x) := by
    by_cases box : a ≤ t ∧ t ≤ 1
    · have ht := ha.trans_le box.1
      obtain ⟨nn,half⟩ := atom ht box.2 (room.trans (mul_le_mul_of_nonneg_left box.1 (by positivity)))
      obtain ⟨w,m,n,s,e⟩ := filter_law (G:=G) _ (law_mass ht) nn half
      obtain ⟨μ,mm,mp,ms,me⟩ := image_law joint w m n
      refine ⟨μ,mm,mp,fun h => (ht.ne' h).elim,fun _ _ => ⟨?_,?_⟩⟩
      · intro x hx; obtain ⟨y,hy,rfl⟩ := ms x hx; exact s y hy
      · intro d f low deg; rw [me,e low deg]
    exact ⟨δ,dm,dp,fun _ => rfl,fun l h => (box ⟨l,h⟩).elim⟩
  choose μ mass nn zero box using step
  refine ⟨⟨μ,fun t _ => mass t,fun t _ => nn t,fun t l h => (box t l h).1,?_,?_⟩⟩
  · intro x hx; rw [zero 0 rfl] at hx
    obtain ⟨z,_,hz⟩ := ds x hx; exact ⟨z,hz⟩
  · intro d f low deg
    obtain ⟨h,b,origin,line⟩ := row_line deg
    refine ⟨h,b,?_⟩
    rintro t (rfl | ⟨l,r⟩)
    · rw [origin,zero 0 rfl,de]; apply sum_congr rfl; intro z _; exact mul_comm _ _
    rw [line t (ha.trans_le l),(box t l r).2 low deg]

#check cloud_exists
#print axioms cloud_exists
end
end PartialComposition.Secret.Linear.Slot
