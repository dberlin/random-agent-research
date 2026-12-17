module
public import FrequencyIsolation

@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset
open scoped Classical
variable {Q : Finset ℕ} {t h P : ℕ}

abbrev assign (x : Loc t h → Freq Q) (i : Loc t h) := primeOf (x i)

structure Rep {I : Type} (q : I → ℕ) (r : I → I) : Prop where
  same : ∀ i, q (r i) = q i
  congr : ∀ i j, q i = q j → r i = r j

section Pivots
variable {I : Type} [Fintype I] {q : I → ℕ} {r : I → I}

theorem rep_avoiding (q : I → ℕ) (avoid : I → Prop)
    (h : ∀ i, ∃ j, q j = q i ∧ ¬avoid j) : ∃ r, Rep q r ∧ ∀ i, ¬avoid (r i) := by
  let vals := univ.image q
  have h' (v : ↥vals) : ∃ j, q j = v.val ∧ ¬avoid j := by
    obtain ⟨i,_,e⟩ := mem_image.mp v.property
    exact e ▸ h i
  choose f hf using h'
  let tag : I → ↥vals := fun i => ⟨q i,mem_image_of_mem q (mem_univ _)⟩
  exact ⟨f ∘ tag,⟨fun i => (hf (tag i)).1,fun _ _ h => congrArg f (Subtype.ext h)⟩,
    fun i => (hf (tag i)).2⟩

theorem rep_exists (q : I → ℕ) : ∃ r, Rep q r := by
  obtain ⟨r,hr,_⟩ := rep_avoiding q (fun _ => False) (fun i => ⟨i,rfl,by simp⟩)
  exact ⟨r,hr⟩

def representative (q : I → ℕ) : I → I := (rep_exists q).choose

theorem representative_spec (q : I → ℕ) : Rep q (representative q) := (rep_exists q).choose_spec

def piv (r : I → I) : Finset I := univ.image r

theorem mem_piv (r : I → I) (i : I) : r i ∈ piv r := mem_image_of_mem _ (mem_univ _)

theorem Rep.fix (hr : Rep q r) {i} (hi : i ∈ piv r) : r i = i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact hr.congr _ _ (hr.same j)

theorem Rep.same_head (hr : Rep q r) {i j} (hi : i ∈ piv r) (hj : j ∈ piv r) (e : q i = q j) : i = j :=
  (hr.fix hi).symm.trans ((hr.congr i j e).trans (hr.fix hj))

theorem Rep.inj (hr : Rep q r) : Set.InjOn q (piv r) := fun _ hi _ hj => hr.same_head hi hj

theorem Rep.head_count (hr : Rep q r) : (piv r).card = (univ.image q).card := by
  rw [← card_image_of_injOn hr.inj]; congr 1
  exact le_antisymm (image_mono q (subset_univ _)) (by
    intro v hv; obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨r i,mem_image_of_mem _ (mem_univ _),hr.same i⟩)

/-- `g` determines every value once the values at its pivot
coordinates are known. -/
theorem Rep.recover {q' : I → ℕ} (h : Rep q r) (h' : Rep q' r)
    (he : ∀ i ∈ piv r, q i = q' i) : q = q' := by
  funext i; rw [← h.same i,← h'.same i]; exact he _ (mem_image_of_mem _ (mem_univ _))

end Pivots

theorem recover_num (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) {x y : Loc t h → Freq Q}
    {r : Loc t h → Loc t h} (hr : Rep (assign x) r) (hd : delta x = delta y)
    (he : assign x = assign y) (hn : ∀ i ∉ piv r, numOf (x i) = numOf (y i)) : x = y := by
  have hu (i) (hi : i ∉ piv r) : x i = y i := freq_ext (congrFun he i) (hn i hi)
  funext i; by_cases hi : i ∈ piv r
  · exact solve_pivot hp hd (congrFun he) i fun j hj e => hu j fun h => hj (hr.same_head h hi e)
  · exact hu i hi

private theorem fixed_prime_count (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) (v : ℚ) (b : ℕ) :
    (univ.filter fun x : Loc t h → Freq Q => delta x = v ∧ ∃ i, assign x i = b).card ≤
      (4*t*h)^(4*t*h)*(4*t*h)*P^(4*t*h-1) := by
  let S := univ.filter fun x : Loc t h → Freq Q => delta x = v ∧ ∃ i, assign x i = b
  let R := fun x : Loc t h → Freq Q => representative (assign x)
  rw [show (univ.filter fun x : Loc t h → Freq Q => delta x = v ∧ ∃ i, assign x i = b) = S from rfl]
  rw [card_eq_sum_card_fiberwise (f := R) (t := univ) (fun _ _ => mem_univ _)]
  rw [mul_assoc]
  refine (sum_le_card_nsmul _ _ (4*t*h*P^(4*t*h-1)) ?_).trans_eq ?_
  · intro r _
    let T := S.filter fun x => R x = r
    have hr (x) (hx : x ∈ T) : Rep (assign x) r := (mem_filter.mp hx).2 ▸ representative_spec (assign x)
    have hs (x) (hx : x ∈ T) := (mem_filter.mp (mem_filter.mp hx).1).2
    let U := fun u => T.filter fun x => u ∈ piv r ∧ assign x u = b
    have hsub : T ⊆ univ.biUnion U := by
      intro x hx; obtain ⟨i,hi⟩ := (hs x hx).2
      exact mem_biUnion.mpr ⟨r i,mem_univ _,mem_filter.mpr ⟨hx,mem_piv r i,
        ((hr x hx).same i).trans hi⟩⟩
    refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
    refine (sum_le_card_nsmul _ _ (P^(4*t*h-1)) ?_).trans_eq ?_
    · intro u _
      let I := univ.erase u
      let code := fun x : Loc t h → Freq Q => fun i : ↥I => if i.val ∈ piv r then assign x i.val - 1 else numOf (x i.val)
      let W := Fintype.piFinset fun _ : ↥I => range P
      have ht (x) (hx : x ∈ U u) := (mem_filter.mp hx).1
      have hc : Set.MapsTo code (U u) W := by
        intro x _; apply Fintype.mem_piFinset.mpr; intro i
        apply mem_range.mpr
        obtain ⟨h₁,h₂⟩ := hp _ (x i.val).1.property
        change Nat.Prime (assign x i.val) at h₁
        change assign x i.val ≤ P at h₂
        unfold code; split
        · have := h₁.pos; omega
        · exact (x i.val).2.property.2.trans_le h₂
      have hi : Set.InjOn code (U u) := by
        intro x hx y hy he
        have hh (i) (h : i ≠ u) := congrFun he ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩⟩
        have eq : assign x = assign y := by
          apply (hr _ (ht x hx)).recover (hr _ (ht y hy))
          intro i h
          by_cases e : i = u
          · subst i; exact (mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm
          · have hxy : assign x i - 1 = assign y i - 1 := by simpa [code,h] using hh i e
            have hxp : 0 < assign x i := (hp _ (x i).1.property).1.pos
            have hyp : 0 < assign y i := (hp _ (y i).1.property).1.pos
            omega
        apply recover_num hp (hr _ (ht x hx)) ((hs _ (ht x hx)).1.trans (hs _ (ht y hy)).1.symm) eq
        intro i hi; simpa [code,hi] using hh i (by rintro rfl; exact hi (mem_filter.mp hx).2.1)
      refine (card_le_card_of_injOn code hc hi).trans_eq ?_
      simp [W,I,show h*(2*t)*2 = 4*t*h by ring]
    · simp [show h*(2*t)*2 = 4*t*h by ring]
  · simp [show h*(2*t)*2 = 4*t*h by ring]

theorem delta_count (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) {v : ℚ} (hv : v ≠ 0) :
    (univ.filter fun x : Loc t h → Freq Q => delta x = v).card ≤
      (4*t*h)^(4*t*h)*(4*t*h)*P^(4*t*h-1) := by
  by_cases h : ∃ x : Loc t h → Freq Q, delta x = v
  · obtain ⟨x,hx⟩ := h
    obtain ⟨b,hb⟩ := prescribed_prime hp hv x hx
    refine (card_le_card ?_).trans (fixed_prime_count (t := t) (h := h) hp v b)
    intro y hy; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2,hb _ (mem_filter.mp hy).2⟩
  · push Not at h; simp [h]

theorem bad_count (hp : ∀ q ∈ Q, Nat.Prime q ∧ q ≤ P) (B : Finset ℕ) :
    (univ.filter fun x : Loc t h → Freq Q => delta x = 0 ∧ ∃ i, (x i).1.val ∈ B).card ≤
      B.card*((4*t*h)^(4*t*h)*(4*t*h)*P^(4*t*h-1)) := by
  let U := fun b => univ.filter fun x : Loc t h → Freq Q => delta x = 0 ∧ ∃ i, assign x i = b
  refine ((card_le_card (t := B.biUnion U) ?_).trans card_biUnion_le).trans ?_
  · intro x hx; obtain ⟨_,hd,i,hi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨mem_univ _,hd,i,rfl⟩⟩
  · simpa using sum_le_card_nsmul B (fun b => (U b).card) _
      (fun b _ => fixed_prime_count (t := t) (h := h) hp 0 b)

#print axioms delta_count
#print axioms bad_count
end GrowingBudget.FreqModel
