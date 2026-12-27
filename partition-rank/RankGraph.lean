module

public import RankPivot

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Finset

variable {I X E F : Type*} [Field F] {l r : E → I}

/-- Restricting factors, or extending them arbitrarily off the product, gives
this same notion of rank on a box, including boxes with an empty side. -/
def Fits (T : (I → X) → F) (A : I → Set X) (n : ℕ) : Prop :=
  ∃ U, Cost U n ∧ ∀ x, Accepts A x → U x = T x

def BoxBound (l r : E → I) (T : (I → X) → F) (n : ℕ) : Prop :=
  ∀ A, Admissible l r A → Fits T A n

def Completes (l r : E → I) (T : (I → X) → F) (n : ℕ) : Prop :=
  ∃ U, Cost U n ∧ ∀ x, Valid l r x → U x = T x

variable {T U : (I → X) → F} {m n : ℕ}

theorem GraphWitness.Admissible.valid {A : I → Set X} {x : I → X}
    (ha : Admissible l r A) (hx : Accepts A x) : Valid l r x := by
  intro e h
  exact Set.disjoint_left.mp (ha e) (hx (l e)) (h.symm ▸ hx (r e) : x (l e) ∈ A (r e))

theorem Completes.boxBound (h : Completes l r T n) : BoxBound l r T n := by
  obtain ⟨V,hv,e⟩ := h
  exact fun _ ha => ⟨V,hv, fun _ hx => e _ (ha.valid hx)⟩

theorem Completes.mono (h : Completes l r T m) (hle : m ≤ n) : Completes l r T n := by
  obtain ⟨V,hv,e⟩ := h
  exact ⟨V, hv.mono hle, e⟩

theorem Fits.restrict {A B : I → Set X} (h : Fits T A m) (hba : ∀ i, B i ⊆ A i) : Fits T B m := by
  obtain ⟨V,hv,e⟩ := h
  exact ⟨V,hv,fun x hx => e x fun i => hba i (hx i)⟩

theorem Cost.eq_zero (h : Cost T m) (hm : m = 0) : T = 0 := by
  induction h with
  | zero => rfl
  | term => contradiction
  | add _ _ ih ig => rw [ih (by omega), ig (by omega), zero_add]
  | mono _ _ ih => exact ih (by omega)

theorem BoxBound.zero (h : BoxBound l r T 0) : Completes l r T 0 := by
  refine ⟨0,Cost.zero,?_⟩
  intro x hx
  obtain ⟨V,hv,e⟩ := h (fun i => {x i}) (fun z => Set.disjoint_singleton.mpr (hx z))
  rw [← e x (fun _ => rfl), hv.eq_zero rfl]

theorem BoxBound.noEdges [IsEmpty E] (h : BoxBound l r T m) : Completes l r T m := by
  obtain ⟨V,hv,e⟩ := h (fun _ => Set.univ) (fun z => isEmptyElim z)
  exact ⟨V,hv,fun x _ => e x (fun _ => Set.mem_univ _)⟩

theorem Cost.neg (h : Cost T m) : Cost (-T) m := by
  induction h with
  | zero => rw [neg_zero]; exact Cost.zero
  | @term S f g hl hr hf hg =>
    have h' : On S (-f) := fun x y e => congrArg Neg.neg (hf x y e)
    simpa only [Pi.neg_def,neg_mul] using (Cost.term hl hr h' hg)
  | add _ _ ih ig => rw [neg_add]; exact ih.add ig
  | mono _ le ih => exact ih.mono le

theorem Cost.map {K : Type*} [Field K] (h : Cost T m) (φ : F →+* K) :
    Cost (fun x => φ (T x)) m := by
  induction h with
  | zero => simp; exact Cost.zero
  | @term S f g hl hr hf hg =>
    simp only [map_mul]
    exact Cost.term (f := fun x => φ (f x)) (g := fun x => φ (g x)) hl hr
      (fun x y e => congrArg φ (hf x y e)) (fun x y e => congrArg φ (hg x y e))
  | add _ _ ih ig => simp only [Pi.add_apply,map_add]; exact ih.add ig
  | mono _ le ih => exact ih.mono le

theorem BoxBound.map {K : Type*} [Field K] (h : BoxBound l r T m) (φ : F →+* K) :
    BoxBound l r (fun x => φ (T x)) m := by
  intro A ha
  obtain ⟨V,hv,e⟩ := h A ha
  exact ⟨_,hv.map φ,fun x hx => congrArg φ (e x hx)⟩

/-- Count one singleton slice per value on any chosen axis. -/
theorem universal [Nontrivial I] [Fintype X] (i : I) (T : (I → X) → F) :
    Cost T (Fintype.card X) := by
  let s := univ.image fun a : X => (i,a)
  obtain ⟨V,hv,eq⟩ := restore (l := fun e : Empty => e.elim) (r := fun e : Empty => e.elim)
    T s (fun x _ _ => ⟨(i,x i),mem_image.mpr ⟨_,mem_univ _,rfl⟩,rfl⟩)
  have e : V = T := funext fun x => eq x (fun e => e.elim)
  rw [← e]
  exact hv.mono (card_image_le.trans (card_univ.le))

section Minima
variable [Nontrivial I] [Fintype X]

theorem feasible (l r : E → I) (T : (I → X) → F) : ∃ m, Completes l r T m :=
  ⟨_,T,universal (Classical.arbitrary I) T,fun _ _ => rfl⟩

theorem feasibleBoxes (l r : E → I) (T : (I → X) → F) : ∃ m, BoxBound l r T m := by
  obtain ⟨m,h⟩ := feasible l r T
  exact ⟨m,h.boxBound⟩

def essential (l r : E → I) (T : (I → X) → F) := Nat.find (feasible l r T)

def disjoint (l r : E → I) (T : (I → X) → F) := Nat.find (feasibleBoxes l r T)

theorem essential_spec (l r : E → I) (T : (I → X) → F) : Completes l r T (essential l r T) :=
  Nat.find_spec (feasible l r T)

theorem disjoint_spec (l r : E → I) (T : (I → X) → F) : BoxBound l r T (disjoint l r T) :=
  Nat.find_spec (feasibleBoxes l r T)

theorem Completes.bound (h : Completes l r T m) : essential l r T ≤ m :=
  Nat.find_min' (feasible l r T) h

theorem BoxBound.bound (h : BoxBound l r T m) : disjoint l r T ≤ m :=
  Nat.find_min' (feasibleBoxes l r T) h

theorem disjoint_le_essential (l r : E → I) (T : (I → X) → F) :
    disjoint l r T ≤ essential l r T := (essential_spec l r T).boxBound.bound

end Minima

/-- Attach the isolated selector to the factor containing a specified role. -/
def mark (i : I) (T : (I → X) → F) (x : Option I → X) : F :=
  (if x none = x (some i) then 1 else 0) * T (x ∘ some)

def selector (i j : I) (T : (I → X) → F) := mark i T - mark j T

private theorem markTerm {S : Set I} {f g : (I → X) → F}
    (hr : Sᶜ.Nonempty) (hf : On S f) (hg : On Sᶜ g) {i : I} (hi : i ∈ S) :
    Cost (mark i (fun x => f x * g x)) 1 := by
  let D : Set (Option I) := {o | ∀ j, o = some j → j ∈ S}
  obtain ⟨j,hj⟩ := hr
  have hn : (some j : Option I) ∈ Dᶜ := fun h => hj (h j rfl)
  have hd (k : I) (hk : k ∈ S) : some k ∈ D := by
    rintro t e
    exact Option.some.inj e ▸ hk
  have h1 : On D (mark i f) := by
    intro x y h
    have eq := hf (x ∘ some) (y ∘ some) (fun k hk => h _ (hd k hk))
    simp only [mark,eq,h none (by simp [D]), h (some i) (hd i hi)]
  have h2 : On Dᶜ (fun x : Option I → X => g (x ∘ some)) := by
    intro x y h
    exact hg _ _ fun k hk => h _ (fun e => hk (e k rfl))
  have h := Cost.term (S := D) ⟨some i,hd i hi⟩ ⟨some j,hn⟩ h1 h2
  unfold mark
  simpa only [mark,mul_assoc] using h

theorem Cost.mark (h : Cost T m) (i : I) : Cost (PartitionRank.mark i T) m := by
  induction h with
  | zero =>
    have e : PartitionRank.mark i (0 : (I → X) → F) = 0 := by ext; simp [PartitionRank.mark]
    rw [e]; exact Cost.zero
  | @term S f g hl hr hf hg =>
    by_cases hi : i ∈ S
    · exact markTerm hr hf hg hi
    · have hff : On (Sᶜ)ᶜ f := by simpa using hf
      simpa only [mul_comm] using markTerm (by simpa using hl) hg hff hi
  | @add A B m n _ _ ih ig =>
    have e : PartitionRank.mark i (A+B) = PartitionRank.mark i A + PartitionRank.mark i B := by
      ext; simp [PartitionRank.mark,mul_add]
    rw [e]; exact ih.add ig
  | mono _ le ih => exact ih.mono le

theorem Cost.selector (h : Cost T m) (i j : I) : Cost (PartitionRank.selector i j T) (2*m) := by
  rw [two_mul,PartitionRank.selector,sub_eq_add_neg]
  exact (h.mark i).add (h.mark j).neg

/-- The selector dimension is kept in full. The input need only agree on
unequal endpoint labels, including when its two sides overlap. -/
theorem selectorFits {A : I → Set X} {i j : I} (h : Cost U m)
    (e : ∀ x, Accepts A x → x i ≠ x j → U x = T x) :
    Fits (selector i j T) (Option.elim · Set.univ A) (2*m) := by
  refine ⟨_, h.selector i j, ?_⟩
  intro x hx
  have hx' : Accepts A (x ∘ some) := fun k => hx (some k)
  by_cases hij : x (some i) = x (some j)
  · simp [selector,mark,hij]
  · simp only [selector,Pi.sub_apply,mark,e _ hx' hij]

/-- The inner induction in the finite-field return: all boxes must shrink
for one and the same subtraction. No additivity of minimal rank is needed. -/
theorem absorb (l r : E → I) (K : ℕ)
    (step : ∀ (V : (I → X) → F) (s : ℕ), 0 < s → BoxBound l r V s →
      ∃ W, Cost W (K*s) ∧ BoxBound l r (V-W) (s/2))
    (h : BoxBound l r T m) : Completes l r T (2*K*m) := by
  induction m using Nat.strong_induction_on generalizing T with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m; rw [Nat.mul_zero]; exact h.zero
    obtain ⟨W,hw,small⟩ := step T m (by omega) h
    obtain ⟨V,hv,e⟩ := ih (m/2) (by omega) small
    have le : 2*K*(m/2) ≤ K*m := by
      rw [Nat.mul_comm 2, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨W+V,(hw.add hv).mono ?_,fun x hx => ?_⟩
    · rw [Nat.mul_assoc 2 K m,two_mul (K*m)]; exact Nat.add_le_add_left le _
    · rw [Pi.add_apply,e x hx,Pi.sub_apply,add_sub_cancel]

end PartitionRank
end
