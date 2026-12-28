module

public import Parameters

@[expose] public section

/-! Restrictions are functions on the original cube with their pinned coordinates
silently overwritten. History is the list of whole certificates charged so far;
there is no requirement that all of their bits have been queried. -/

namespace LeakyCovers
open Finset
open scoped Classical
noncomputable section

variable {I T G : Type*} [DecidableEq I] [Fintype T]
variable {a : T → Term I G} {w v : T → ℝ} {f : Input I → G} {ρ A : ℝ}
variable {F : Finset I} {y : Input I} {j : ℕ}

private def trim (a : T → Term I G) (F : Finset I) (t : T) : Term I G :=
  { a t with bits := (a t).bits \ F }

private def restrictWeight (a : T → Term I G) (w : T → ℝ) (y : Input I)
    (F : Finset I) (t : T) := if (a t).Fits y F then w t else 0

private theorem trim_sum (a : T → Term I G) (w : T → ℝ) (y : Input I) (F : Finset I)
    (x : Input I) (d : G) :
    (∑ t ∈ hits (trim a F) x d, restrictWeight a w y F t) =
      ∑ t ∈ hits a (project x y F) d, w t := by
  unfold restrictWeight
  rw [← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext t
  simp only [mem_filter, mem_hits, trim]
  constructor
  · rintro ⟨⟨hit, lab⟩, fit⟩
    refine ⟨?_, lab⟩
    intro i hi
    by_cases e : i ∈ F
    · simpa [project, e] using (fit i e hi).symm
    · simpa [project, e] using hit i (mem_sdiff.mpr ⟨hi, e⟩)
  · rintro ⟨hit, lab⟩
    refine ⟨⟨?_, lab⟩, ?_⟩
    · intro i hi
      obtain ⟨hi, he⟩ := mem_sdiff.mp hi
      simpa [project, he] using hit i hi
    · intro i he hi
      simpa [project, he] using (hit i hi).symm

theorem restrictedTest [Fintype I] (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) (hp : 0 < A)
    (F : Finset I) (y : Input I) (p : I → Bool → ℝ) {D : ℝ} (hd : 0 < D)
    (scale : D * Real.log 2 = 16 * (draws A ρ : ℝ) * Real.log (4*A))
    (hn : ∀ i b, 0 ≤ p i b) (noSplit : ∀ i, 1 < ∑ b, price D (p i b)) :
    ∃ (z : Input I) (s : Finset I) (c : G), Disjoint s F ∧
      (∑ i ∈ s, p i (z i)) ≤ 1/16 ∧ ∀ u, Agrees y u F → f (project u z s) = c := by
  have res : Cover (trim a F) (restrictWeight a w y F) (fun x => f (project x y F)) ρ := by
    refine ⟨?_, h.leakage, ?_, ?_⟩
    · intro t; unfold restrictWeight; split <;> simp [h.nonneg]
    · intro x; rw [trim_sum]; exact h.correct _
    · intro x d ne; rw [trim_sum]; exact h.wrong _ _ ne
  have total : ∑ t, restrictWeight a w y F t ≤ A := by
    apply le_trans _ hA
    exact sum_le_sum fun t _ => by unfold restrictWeight; split <;> simp [h.nonneg]
  obtain ⟨z, s, cost, pure⟩ := cheapTest res total hp p hd scale noSplit
  refine ⟨z, s \ F, f (project z y F), sdiff_disjoint,
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => hn i _)).trans cost, ?_⟩
  intro u hu
  have eq : project u z (s \ F) = project (project u z s) y F := by
    funext i
    by_cases hi : i ∈ F
    · simp [project, hi, hu i hi]
    · simp [project, hi]
  rw [eq]
  exact pure _ fun i hi => by simp [project, hi]

def charge (a : T → Term I G) (z : Input I) (s : Finset I) (c : G) (t : T) : Prop :=
  c ≠ (a t).label ∧ ¬ (a t).Fits z s

def doubled (a : T → Term I G) (v : T → ℝ) (z : Input I) (s : Finset I) (c : G) (t : T) :=
  v t + if charge a z s c t then v t else 0

/-- At a boundary all earlier tests still project every extension to their
own colour. The correct hits retain at least their fully charged score. -/
def History (a : T → Term I G) (w : T → ℝ) (f : Input I → G)
    (F : Finset I) (y : Input I) (v : T → ℝ) (j : ℕ) : Prop :=
  ∃ (z : Fin j → Input I) (s : Fin j → Finset I) (c : Fin j → G),
    ∀ u, Agrees y u F → (∀ k, f (project u (z k) (s k)) = c k) ∧
      ∀ t ∈ hits a u (f u), w t * 2 ^ (univ.filter (fun k => charge a (z k) (s k) (c k) t)).card ≤ v t

theorem History.start (a : T → Term I G) (w : T → ℝ) (f : Input I → G) (y : Input I) :
    History a w f ∅ y w 0 := by
  refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ => ⟨fun k => Fin.elim0 k, ?_⟩⟩
  simp

theorem History.mass (h : Cover a w f ρ) (hist : History a w f F y v j)
    (hv : ∀ t, 0 ≤ v t) : 1 ≤ ∑ t, v t := by
  obtain ⟨z, s, c, good⟩ := hist
  have score := (good y fun _ _ => rfl).2
  apply (h.correct y).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (hits a y (f y)))
    (fun t _ _ => hv t))
  exact sum_le_sum fun t ht => le_trans
    (le_mul_of_one_le_right (h.nonneg t) (one_le_pow₀ (by norm_num))) (score t ht)

theorem History.budget (h : Cover a w f ρ) (hist : History a w f F y v j)
    (hv : ∀ t, 0 ≤ v t) (ha : 0 < A) (growth : (∑ t, v t) ≤ A * (17/16 : ℝ)^j)
    {x : Input I} (hx : Agrees y x F) (diff : f x ≠ f y) : j + 1 ≤ budgetB A := by
  obtain ⟨z, s, c, good⟩ := hist
  apply Nat.succ_le_succ
  apply testBudget h z s c ha growth x y diff
  intro u hu
  have agree : Agrees y u F := by rcases hu with rfl | rfl; exact hx; exact fun _ _ => rfl
  obtain ⟨proj, score⟩ := good u agree
  refine ⟨proj, (fun t => (univ.filter fun k => charge a (z k) (s k) (c k) t).card), ?_, ?_⟩
  · exact (sum_le_sum score).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun t _ _ => hv t)
  · intro t ht
    simp [charge, (mem_hits.mp ht).2]

theorem History.test (hist : History a w f F y v j) {z : Input I} {s : Finset I} {d : G}
    (proj : ∀ u, Agrees y u F → f (project u z s) = d) :
    History a w f F y (doubled a v z s d) (j+1) := by
  obtain ⟨zs, ss, cs, good⟩ := hist
  refine ⟨Fin.cons z zs, Fin.cons s ss, Fin.cons d cs, ?_⟩
  intro u hu
  obtain ⟨old, score⟩ := good u hu
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using proj u hu
    | succ i => simpa using old i
  · intro t ht
    have bound := score t ht
    rw [card_filter] at bound ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, doubled]
    split_ifs with conflict
    · rw [pow_add, pow_one]
      linarith
    · simpa using bound

def delete (a : T → Term I G) (v : T → ℝ) (i : I) (b : Bool) (t : T) :=
  if i ∈ (a t).bits ∧ (a t).value i ≠ b then 0 else v t

theorem History.pin (hist : History a w f F y v j) {i : I} (hi : i ∉ F) (b : Bool) :
    History a w f (insert i F) (Function.update y i b) (delete a v i b) j := by
  obtain ⟨z, s, c, good⟩ := hist
  refine ⟨z, s, c, ?_⟩
  intro u hu
  have agree : Agrees y u F := by
    intro k hk
    have e : k ≠ i := by rintro rfl; exact hi hk
    simpa [e] using hu k (mem_insert_of_mem hk)
  have bit : u i = b := by simpa using hu i (mem_insert_self _ _)
  obtain ⟨proj, score⟩ := good u agree
  refine ⟨proj, ?_⟩
  intro t ht
  have ok : ¬ (i ∈ (a t).bits ∧ (a t).value i ≠ b) := fun bad =>
    bad.2 (((mem_hits.mp ht).1 i bad.1).symm.trans bit)
  simpa only [delete, ite_eq_right ok] using score t ht

end
end LeakyCovers
