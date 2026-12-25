module
public import CornerPairGeneric
public import JointCells

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Locate
open Classical Finset Block Block.Joint
variable {K : Type} [Field K] {n t q : ℕ} {f : Table (Fin 4) (Fin n) K}

/-- The two integer bounds of Theorem 21, including short fibres. -/
def third (q : ℕ) := max q ((range (q+1)).sup fun d => (q-d)*Nat.sqrt (d+1))
def fourth (q : ℕ) := max q (q^2/4)

private theorem quarter (q d : ℕ) (le : d ≤ q) : (q-d)*d ≤ q^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  have h (a b : ℕ) : a*b*4 ≤ (a+b)^2 := by
    rcases le_total a b with hab|hab
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
      nlinarith
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
      nlinarith
  simpa only [Nat.sub_add_cancel le] using h (q-d) d

theorem third_le_fourth (q : ℕ) : third q ≤ fourth q := by
  refine max_le (le_max_left ..) (Finset.sup_le fun d hd => ?_)
  have le := Nat.le_of_lt_succ (mem_range.mp hd)
  by_cases h : d = 0
  · subst d; simp [fourth]
  have sq : Nat.sqrt (d+1) ≤ d := by
    have := Nat.sqrt_le (d+1)
    by_contra! gt
    have hsq := Nat.mul_le_mul (show d+1 ≤ Nat.sqrt (d+1) from gt)
      (show d+1 ≤ Nat.sqrt (d+1) from gt)
    have pos := Nat.pos_of_ne_zero h
    nlinarith
  apply (Nat.mul_le_mul_left (q-d) sq).trans
  apply le_trans _ (le_max_right q (q^2/4))
  exact quarter q d le

theorem remote_prices (G : System (univ : Finset (Fin 4)) (Fin n) K t)
    (I : Finset (Fin 4)) (budget : t ≤ q) :
    let d := Fintype.card {j // Local I (G.D j)}
    Fintype.card (Remote G I) * Nat.sqrt (d+1) ≤ third q ∧
      Fintype.card (Remote G I) * max 1 d ≤ fourth q := by
  intro d
  have le : d ≤ t := (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  have eq : Fintype.card (Remote G I) = t-d := by
    rw [Fintype.card_subtype_compl (fun j => Local I (G.D j)),Fintype.card_fin]
  rw [eq]
  constructor
  · exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right budget d)).trans
      ((le_sup (f := fun r => (q-r)*Nat.sqrt (r+1)) (mem_range.mpr (show d < q+1 by omega))).trans
        (le_max_right _ _))
  · rcases eq_zero_or_pos d with h | h
    · rw [h]; simp [fourth]; omega
    rw [max_eq_right h]
    apply le_trans _ (le_max_right q (q^2/4))
    exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right budget d)).trans
      (quarter q d (le.trans budget))

def letters (x : Fin 4 → Fin n) (i : Fin 4) := (x i).val+1

def Bounded (f : Table (Fin 4) (Fin n) K) (i : Fin 4) (u : ℕ) :=
  ∀ x, f x ≠ 0 → letters x (Tuple.sort (letters x) i) ≤ u

theorem Certified.second {G : System (univ : Finset (Fin 4)) (Fin n) K t}
    (cert : Certified G f) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G (sorted 4 n))) (budget : t ≤ q) :
    Bounded f 1 q := by
  intro x hx
  let σ := Tuple.sort (letters x)
  have mono : Monotone (letters x ∘ σ) := Tuple.monotone_sort _
  have pair := cert.pair_bound fixed down x hx (σ 0) (σ 1)
    (σ.injective.ne (by decide)) (by
      intro k h0 h1
      obtain ⟨r,rfl⟩ := σ.surjective k
      have nz : r ≠ 0 := fun h => h0 (congrArg σ h)
      have ge : (1 : Fin 4) ≤ r := by omega
      have a := mono (show (0 : Fin 4) ≤ 1 by decide)
      have b := mono ge
      simp only [Function.comp_apply,letters,Nat.add_le_add_iff_right] at a b
      exact max_le (a.trans b : (x (σ 0)).val ≤ _) b)
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (pair.trans budget)

/-- Exactly `i` axes are low in a fibre whose next index exceeds the
preceding bound. The axis set cannot change when the high letters are fixed. -/
theorem advance {u v : ℕ} {i j : Fin 4} (step : j.val+1 = i.val) (le : u ≤ v)
    (prev : Bounded f j u)
    (charge : ∀ (I : Finset (Fin 4)), I.card = i.val → (∃ a, a ∉ I) →
      ∀ (z : Col I (Fin n)) (b : ℕ), (∀ a, b ≤ (z a).val+1) →
      (∃ r, f (combine I r z) ≠ 0) →
      (∀ r, f (combine I r z) ≠ 0 → ∀ a : ↥I, (r a).val+1 < b) → b ≤ v) :
    Bounded f i v := by
  intro x hx
  let b := letters x (Tuple.sort (letters x) i)
  by_cases short : b ≤ u
  · exact short.trans le
  let I := univ.filter fun a => letters x a < b
  have enough (y) (hy : f y ≠ 0) : i.val ≤ #{a | letters y a ≤ u} := by
    rw [← step]; exact (order_count_iff _ _ _).mpr (prev y hy)
  have card : I.card = i.val := by
    apply le_antisymm
    · by_contra! gt
      have h := (order_count_iff (letters x) i (b-1)).mp
        (gt.trans_le (card_le_card (show I ⊆ _ from fun a ha => mem_filter.mpr
          ⟨mem_univ _,Nat.le_sub_one_of_lt (mem_filter.mp ha).2⟩)))
      change b ≤ b-1 at h
      omega
    · exact (enough x hx).trans (card_le_card fun a ha => mem_filter.mpr
        ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp ha).2 (not_le.mp short)⟩)
  let z : Col I (Fin n) := fun a => x a.val
  have size (a : {a // a ∉ I}) : b ≤ (z a).val+1 :=
    le_of_not_gt fun h => a.property (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply charge I card ⟨Tuple.sort (letters x) i,fun h => (lt_irrefl b) (mem_filter.mp h).2⟩ z b size
  · have eq : combine I (fun a => x a.val) z = x := by
      funext a; by_cases h : a ∈ I <;> simp [combine,stitch,h,z]
    exact ⟨fun a => x a.val,by rwa [eq]⟩
  · intro r hr a
    let y := combine I r z
    have sub : (univ.filter fun a => letters y a ≤ u) ⊆ I := by
      intro s hs
      by_contra bad
      have big := size ⟨s,bad⟩
      have small := (mem_filter.mp hs).2
      exact short (big.trans (by simpa [letters,y,combine,stitch,bad] using small))
    have eq := eq_of_subset_of_card_le sub (card.le.trans (enough y hr))
    have ha := (mem_filter.mp (show a.val ∈ univ.filter fun s => letters y s ≤ u by
      rw [eq]; exact a.property)).2
    have h := lt_of_le_of_lt ha (not_le.mp short)
    simpa [letters,y,combine,stitch,a.property] using h

#check third_le_fourth
#print axioms third_le_fourth
#check remote_prices
#print axioms remote_prices
#check Certified.second
#print axioms Certified.second
#check advance
#print axioms advance
end SliceCore.Corner.Locate
