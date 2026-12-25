module

public import TwoListGuardMark
public import JointAdmits

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset Rectangular

variable {I J V F : Type} {X : I → Type} [Field F] {l : ℕ}
  {p : Fin l → Pattern I} {a b c o : I}

/-- The special nonkey is a full cylinder on the later axes. -/
def special (K : Finset I) (α β : F) (x : I → Option V) : F :=
  (if ∃ v, ∀ i, x i = some v then α else 0) + (if ∀ i ∈ K, x i = none then β else 0)

/-- Subtract the extra row from each ordinary row on one later axis. This
transforms each incident factor once and preserves all prescribed cuts. -/
private theorem straighten {K : Finset I} {α β : F} (s : I)
    (h : Rectangular.Realizes (X := fun _ => Option V) (special K α β) p) :
    Rectangular.Realizes (X := fun _ => Option V) (special (insert s K) α β) p := by
  by_cases hs : s ∈ K
  · rwa [insert_eq_of_mem hs]
  obtain ⟨f,d,e⟩ := h
  let g (j : Fin l) (B : Finset I) (x : I → Option V) :=
    if s ∈ B ∧ x s ≠ none then f j B x - f j B (Function.update x s none) else f j B x
  refine ⟨g,?_,fun x => ?_⟩
  · intro j B hb x y same
    have eq := d j B hb x y same
    by_cases mem : s ∈ B
    · have eq' : f j B (Function.update x s none) = f j B (Function.update y s none) := by
        apply d _ _ hb
        intro i hi
        by_cases is : i = s
        · subst i; simp
        · simp [is,same i hi]
      simp only [g,eq,eq',same s mem]
    · simp [g,mem,eq]
  by_cases none : x s = Option.none
  · simpa [special,g,none] using e x
  let y := Function.update x s Option.none
  have diff : special (insert s K) α β x = special K α β x - special K α β y := by
    have off : ¬ ∃ v, ∀ i, y i = some v := by rintro ⟨v,hv⟩; simpa [y] using hv s
    have same : (∀ i ∈ K, y i = Option.none) ↔ ∀ i ∈ K, x i = Option.none :=
      forall_congr' fun i => forall_congr' fun hi => by
        simp [y,show i ≠ s from fun he => hs (he ▸ hi)]
    simp [special,off,same,none]
  rw [diff,e,e,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  obtain ⟨B,⟨hb,mem⟩,_⟩ := (p j).unique s
  have outside (C) (hc : C ∈ (p j).parts.erase B) : s ∉ C := fun hC =>
    (mem_erase.mp hc).1 (((p j).unique s).unique ⟨(mem_erase.mp hc).2,hC⟩ ⟨hb,mem⟩)
  have fy : (∏ C ∈ (p j).parts.erase B, f j C y) = ∏ C ∈ (p j).parts.erase B, f j C x := by
    refine prod_congr rfl fun C hc => d j C (mem_erase.mp hc).2 y x fun i hi => ?_
    exact Function.update_of_ne (show i ≠ s from fun h => outside C hc (h ▸ hi)) _ _
  have gx : (∏ C ∈ (p j).parts.erase B, g j C x) = ∏ C ∈ (p j).parts.erase B, f j C x :=
    prod_congr rfl fun C hc => ite_eq_right fun h => outside C hc h.1
  rw [← mul_prod_erase _ (fun C => f j C x) hb,← mul_prod_erase _ (fun C => f j C y) hb,
    ← mul_prod_erase _ (fun C => g j C x) hb,fy,gx,← sub_mul]
  exact congrArg (· * _) (ite_eq_left (show s ∈ B ∧ x s ≠ Option.none from ⟨mem,none⟩)).symm

variable [Fintype I] [Nonempty I] [Fintype V]

/-- An ordinary diagonal plus an optional constant cylinder forces the
additional rank even if the cylinder is free on many axes. -/
theorem special_lower {K : Finset I} {α β : F} (nz : α ≠ 0)
    (hp : ∀ k, 1 < (p k).parts.card)
    (h : Rectangular.Realizes (X := fun _ => Option V) (special K α β) p) :
    Fintype.card V + (if β = 0 then 0 else 1) ≤ l := by
  have step (A : Finset I) : Rectangular.Realizes (X := fun _ => Option V)
      (special (A ∪ K) α β) p := by
    induction A using Finset.induction_on with
    | empty => simpa using h
    | insert s A _ ih => rw [insert_union]; exact straighten s ih
  have full := step univ
  rw [show univ ∪ K = univ from union_eq_left.mpr (subset_univ K)] at full
  have off (x : I → Option V) (i j) (ne : x i ≠ x j) : special univ α β x = 0 := by
    have h1 : ¬ ∃ v, ∀ k, x k = some v := by rintro ⟨v,hv⟩; exact ne ((hv i).trans (hv j).symm)
    have h2 : ¬ ∀ k, x k = none := fun h => ne ((h i).trans (h j).symm)
    simp [special,h1,h2]
  by_cases z : β = 0
  · rw [ite_eq_left z,Nat.add_zero]
    apply diagonal_partition_lower (fun _ v => some v) _ _ hp full
    · intro v; simp [special,nz]
    · exact fun x i j ne => off _ i j (fun e => ne (Option.some.inj e))
  · rw [ite_eq_right z,← Fintype.card_option]
    apply diagonal_partition_lower (fun _ v => v) _ off hp full
    rintro (_|v)
    · simpa [special] using z
    · simpa [special] using nz

variable {R : Set (Pattern I)}

def Slice (R : Set (Pattern I)) (b : I) := ∃ P ∈ R, P.parts = {{b}, univ.erase b}

omit [Nonempty I] in
private theorem slice_rows (hb : Slice R b) (Y : V ↪ X b) (T : (∀ i, X i) → F)
    (supp : ∀ x, x b ∉ Set.range Y → T x = 0) : Admits R T (Fintype.card V) := by
  let W (v : V) (x : ∀ i, X i) := (if x b = Y v then (1 : F) else 0) * T (Function.update x b (Y v))
  have h : Admits R (fun x => ∑ v, W v x) (Fintype.card V) := by
    apply admits_sum
    intro v
    apply admits_slice b hb (fun z => if z = Y v then 1 else 0) (fun x => T (Function.update x b (Y v)))
    intro x y same
    apply congrArg T
    funext i
    by_cases e : i = b
    · subst i; simp
    · simp [e,same i e]
  have eq : (fun x => ∑ v, W v x) = T := by
    funext x
    by_cases hit : x b ∈ Set.range Y
    · obtain ⟨v,hv⟩ := hit
      rw [sum_eq_single v]
      · simp [W,hv]
      · intro w _ ne
        simp [W,show x b ≠ Y w from fun e => ne (Y.injective (e.symm.trans hv.symm))]
      · simp
    · rw [supp x hit]
      exact sum_eq_zero fun v _ => by simp [W,show x b ≠ Y v from fun e => hit ⟨v,e.symm⟩]
  rwa [eq] at h

omit [Nonempty I] in
private theorem cross_rows (hb : Slice R b) (hc : Slice R c) (Y : V ↪ X b) (star : X c)
    (T : (∀ i, X i) → F) (β : F)
    (supp : ∀ x, x b ∉ Set.range Y → (x c ≠ star ∨ β = 0) → T x = 0) :
    Admits R T (Fintype.card V + if β = 0 then 0 else 1) := by
  by_cases z : β = 0
  · rw [ite_eq_left z,Nat.add_zero]
    exact slice_rows hb Y T fun x h => supp x h (.inr z)
  rw [ite_eq_right z]
  let W (x : ∀ i, X i) := if x c = star then (0:F) else T x
  let U (x : ∀ i, X i) := (if x c = star then (1:F) else 0) * T (Function.update x c star)
  have hu : Admits R U 1 := by
    apply admits_slice c hc (fun z => if z = star then 1 else 0) (fun x => T (Function.update x c star))
    intro x y same
    apply congrArg T
    funext i
    by_cases e : i = c
    · subst i; simp
    · simp [e,same i e]
  have hw := slice_rows hb Y W (fun x h => by
    by_cases e : x c = star
    · simp [W,e]
    · simp [W,e,supp x h (.inl e)])
  have eq : (fun x => W x + U x) = T := by
    funext x
    by_cases e : x c = star
    · simp [W,U,← e]
    · simp [W,U,e]
  exact eq ▸ hw.add hu

variable [∀ i, Fintype (X i)] [Fintype J]

/-- Joint upper and lower bounds with the same physical box for every
coefficient vector. The two support tests are independent of the field. -/
theorem exact_on_box (hr : R.Nonempty) (hp : ∀ P ∈ R, 1 < P.parts.card)
    (hb : Slice R b) (hc : Slice R c) (Y : V ↪ X b) (star : X c)
    (A : J → (∀ i, X i) → Prop) (S : ∀ i, Finset (X i)) (K : Finset I) (anchor : K.Nonempty)
    (φ : J → ∀ i, Option V → X i) (inside : ∀ j i v, φ j i v ∈ S i)
    (supp : ∀ x, x b ∉ Set.range Y → (∀ j, ¬ A j x) ∨ (x c = star ∧ ∀ j, A j x))
    (shape : ∀ j k (x : I → Option V), A k (fun i => φ j i (x i)) ↔
      (k = j ∧ ∃ v, ∀ i, x i = some v) ∨ ∀ i ∈ K, x i = none)
    (α : J → F) (nz : ∃ j, α j ≠ 0) :
    let T := fun x => ∑ j, α j * (if A j x then 1 else 0)
    let r := Fintype.card V + (if (∑ j, α j) = 0 then 0 else 1)
    rank hr T = r ∧ rank hr (Rect.keep S T) = r := by
  intro T r
  obtain ⟨j,hj⟩ := nz
  have hi : rank hr T ≤ r := by
    apply rank_le hr
    apply cross_rows hb hc Y star T (∑ j, α j)
    intro x hx h
    rcases supp x hx with all | ⟨eq,all⟩
    · simp [T,all]
    · simpa [T,all] using h.resolve_left (not_not.mpr eq)
  have le : rank hr (Rect.keep S T) ≤ rank hr T := by
    obtain ⟨q,good,rep⟩ := ranked hr T
    exact rank_le hr ⟨q,good,rep.masked S⟩
  have lo : r ≤ rank hr (Rect.keep S T) := by
    obtain ⟨q,good,rep⟩ := ranked hr (Rect.keep S T)
    have eq : (fun x : I → Option V => Rect.keep S T (fun i => φ j i (x i))) =
        special K (α j) (∑ k, α k) := by
      funext x
      rw [Rect.keep,ite_eq_left (fun i => inside j i (x i))]
      by_cases all : ∀ i ∈ K, x i = none
      · obtain ⟨i,hi⟩ := anchor
        have no : ¬ ∃ v, ∀ i, x i = some v := by
          rintro ⟨v,hv⟩
          exact (by simp : (none : Option V) ≠ some v) ((all i hi).symm.trans (hv i))
        simp [T,shape,special,no]
      · by_cases d : ∃ v, ∀ i, x i = some v
        · simp [T,shape,special,all,d,mul_ite]
        · simp [T,shape,special,all,d]
    have h := rep.pull (Y := fun _ => Option V) (φ j)
    rw [eq] at h
    exact special_lower hj (fun k => hp (q k) (good k)) h
  exact ⟨le_antisymm hi (lo.trans le),le_antisymm (le.trans hi) lo⟩

#check special_lower
#print axioms special_lower
#check exact_on_box
#print axioms exact_on_box
end SliceCore.Block.Joint.TwoList
