module

public import AnchorLower

@[expose] public section
noncomputable section
namespace Anchor
open Classical Matrix Finset PureWords

variable {n : ℕ} {F : Type*} [Field F]

def half (i : Fin n) := (univ : Finset (SiteWord n)).filter fun l => (l i).val < 2

theorem half_card (i : Fin n) : 2 * (half i).card = 4 ^ n := by
  let e : Fin 4 → Fin 4 := ![2,3,0,1]
  have invol (x : Fin 4) : e (e x) = x := by fin_cases x <;> rfl
  have flip (x : Fin 4) : (e x).val < 2 ↔ ¬ x.val < 2 := by fin_cases x <;> decide
  let p : Equiv.Perm (SiteWord n) :=
    ⟨fun l j => e (l j),fun l j => e (l j),fun l => funext fun j => invol _,fun l => funext fun j => invol _⟩
  have eq : (half i).map p.toEmbedding = univ.filter (fun l : SiteWord n => ¬ (l i).val < 2) := by
    ext l
    rw [mem_map_equiv,half,mem_filter,mem_filter]
    simp only [mem_univ,true_and]
    exact flip _
  have h := card_filter_add_card_filter_not (s := (univ : Finset (SiteWord n))) (fun l => (l i).val < 2)
  rw [← eq,card_map,card_univ,show Fintype.card (SiteWord n) = 4^n by simp [SiteWord]] at h
  rw [two_mul]; exact h

def selected (x : Option (Fin n)) : Finset (SiteWord n) := x.elim univ half

theorem selected_cost : 2 * (∑ x : Option (Fin n), (selected x).card) = 4 ^ n * (n+2) := by
  rw [Fintype.sum_option,mul_add,mul_sum]
  simp only [selected,Option.elim_none,Option.elim_some,card_univ,half_card,sum_const,nsmul_eq_mul,
    Fintype.card_fin,show Fintype.card (SiteWord n) = 4^n by simp [SiteWord]]
  norm_cast
  ring

/-- An explicit anchored tensor, matching both the alternating lower
bound and the row-by-row upper presentation over the original field. -/
theorem examples (F : Type*) [Field F] (n : ℕ) :
    ∃ T : Array (Fin n) (SiteWord n) F, Anchored T ∧
      (∃ (U : Array (Fin n) (SiteWord n) F) (t : ℕ), Price U t ∧
        (∀ x y, Spec x y → U x y = T x y) ∧ 2*t = 4^n * (n+2)) ∧
      ∀ U t, Price U t → (∀ x y, Spec x y → U x y = T x y) → 4^n * (n+2) ≤ 2*t := by
  obtain ⟨A,B,a,comm,sqC,zero,cut⟩ := Sites.exists_private_sites (F := F) (n := n)
  have ext (M : Fin n → Matrix (SiteWord n) (SiteWord n) F) (x) : extend M x = x.elim 1 M := by
    cases x <;> rfl
  refine ⟨pair A B,⟨by simp [pair,extend],?_⟩,?_,?_⟩
  · intro z
    obtain ⟨C,D,h⟩ := cut {s | z s = true}
    refine ⟨a,a,fun l u => C u l,fun l => D l,?_⟩
    intro x y hx hy u v
    rw [pair,ext A,ext B]
    apply h
    · rintro s rfl; exact hx
    · rintro s rfl; simp [show z s = false from hy]
  · let row (x : Option (Fin n)) : Array (Fin n) (SiteWord n) F :=
      fun i j => if i = x ∧ Spec x j then pair A B x j else 0
    have price (x) : Price (row x) (selected x).card := by
      obtain ⟨C,D,h⟩ := cut {s | x = some s}
      rw [← Fintype.card_coe]
      apply Price.of_index (fun l : ↥(selected x) => fun i => if i = x then a l.val x else 0)
        (fun l j => if Spec x j then a l.val j else 0) (fun l u => C u l.val) (fun l => D l.val)
      intro i j u v
      by_cases e : i = x
      · subst i
        by_cases ok : Spec x j
        · have good (s) (eq : j = some s) : s ∉ {s | x = some s} := by
            intro hx; change x = some s at hx; subst x; subst j; exact ok rfl
          simp only [row,ok,and_self,↓reduceIte,pair,ext,h _ _ (fun s e => e) good]
          refine Eq.trans ?_ (sum_attach (selected x) (fun l => a l x * a l j * C u l * D l v)).symm
          apply Eq.symm; apply sum_subset (subset_univ _)
          intro l _ hl
          cases x with
          | none => simp [selected] at hl
          | some i =>
            have le : 2 ≤ (l i).val := Nat.le_of_not_gt (fun lt =>
              hl (mem_filter.mpr ⟨mem_univ _,lt⟩))
            simp [zero l i le]
        · simp [row,ok]
      · simp [row,e]
    refine ⟨_,_,Price.sum row _ price,?_,selected_cost⟩
    intro x y ok
    simp [row,ok,ite_and]
  · intro U t hp ha
    simpa [SiteWord] using lower A B comm sqC U hp ha

end Anchor
end
