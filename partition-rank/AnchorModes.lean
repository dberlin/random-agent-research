module

public import RankChain

@[expose] public section
noncomputable section
namespace Anchor
open Classical Finset Real

variable {I W Y : Type*} [Fintype I] [Fintype W]

def errors (f : W → I → Y) (i : I) (guess : (I → Y) → Y) : Finset W :=
  univ.filter fun l => f l i ≠ guess (f l)

def Blind (i : I) (guess : (I → Y) → Y) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → guess x = guess y

/-- Count nonmodal basis columns, not just distinct spectral patterns. -/
theorem column_bound [Nonempty Y] (f : W → I → Y) :
    ∃ g : I → (I → Y) → Y, (∀ i, Blind i (g i)) ∧
    2 * log 2 * (∑ i, ((errors f i (g i)).card:ℝ)) ≤
      (Fintype.card W:ℝ) * log (Fintype.card W) := by
  let X := Set.range f
  let a : W → X := Set.rangeFactorization f
  let b : X → I → Y := Subtype.val
  let d (x : X) : ℝ := ((univ.filter fun l => a l = x).card:ℝ)
  have hd (x) : 0 < d x := by
    obtain ⟨l,e⟩ := (show Function.Surjective a from Set.rangeFactorization_surjective) x
    unfold d
    exact_mod_cast card_pos.mpr (show (univ.filter fun l => a l = x).Nonempty from
      ⟨l,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have sum : ∑ x, d x = Fintype.card W := by
    simpa [d] using (sum_fiberwise (s := univ) a (fun _ => (1:ℝ)))
  have pick (s : Finset X) (h : s.Nonempty) := s.exists_max_image d h
  let m (i : I) (x : X) := (pick (fiber b (univ.erase i) x) ⟨x,inside _ _ _⟩).choose
  have mode : Mode b d m := by
    intro i x y hy
    have eq : fiber b (univ.erase i) y = fiber b (univ.erase i) x := by
      have e := (mem_filter.mp hy).2
      unfold fiber; rw [e]
    obtain ⟨hm,le⟩ := (pick (fiber b (univ.erase i) x) ⟨x,inside _ _ _⟩).choose_spec
    refine ⟨?_,hm,le _ hy⟩
    unfold m; congr 2; rw [eq]
  let g (i : I) (z : I → Y) := if h : ∃ x, pattern b (univ.erase i) x = (fun j => z j.val) then
      b (m i h.choose) i else Classical.arbitrary Y
  have blind (i) : Blind i (g i) := by
    intro x y eq
    have e : (fun j : ↥(univ.erase i) => x j.val) = (fun j => y j.val) :=
      funext fun j => eq _ (mem_erase.mp j.property).1
    unfold g; simp only [e]
  have guess (i) (x : X) : g i (b x) = b (m i x) i := by
    have hx : ∃ y, pattern b (univ.erase i) y = fun j => b x j.val := ⟨x,rfl⟩
    rw [show g i (b x) = b (m i hx.choose) i from dite_eq_left hx]
    rw [(mode i x hx.choose (mem_filter.mpr ⟨mem_univ _,hx.choose_spec⟩)).1]
  have count (i) : ((errors f i (g i)).card:ℝ) = ∑ x, charge m d i x := by
    let cost (x : X) : ℝ := if b x i ≠ g i (b x) then 1 else 0
    have eq : ((errors f i (g i)).card:ℝ) = ∑ l, cost (a l) := by
      change ((univ.filter fun l => f l i ≠ g i (f l)).card:ℝ) =
        ∑ l, if f l i ≠ g i (f l) then (1:ℝ) else 0
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [eq,← sum_fiberwise (s := univ) a]
    apply sum_congr rfl; intro x _
    rw [sum_congr rfl (fun l hl => congrArg cost (mem_filter.mp hl).2),sum_const,nsmul_eq_mul]
    have same : b x i = b (m i x) i ↔ m i x = x := by
      refine ⟨fun e => Subtype.ext (funext fun j => ?_),fun h => by rw [h]⟩
      by_cases hj : j = i
      · exact hj.symm ▸ e.symm
      · exact (mem _ _ _ _).mp (mode i x x (inside _ _ _)).2.1 j (by simp [hj])
    simp [cost,guess,same,charge,d,ite_not]
  refine ⟨g,blind,?_⟩
  simp only [count]
  apply (entropy b Subtype.val_injective d hd d (fun x => (hd x).le) m mode).trans
  rw [sum]
  conv => rhs; lhs; rw [← sum]
  rw [sum_mul]
  apply sum_le_sum; intro x _
  apply mul_le_mul_of_nonneg_left _ (hd x).le
  have pos := hd x
  unfold d at pos ⊢
  have hn : 0 < (univ.filter fun l => a l = x).card := by exact_mod_cast pos
  exact sub_le_self _ (log_nonneg (by exact_mod_cast (show 1 ≤ (univ.filter fun l => a l = x).card from hn)))

def flip (i : I) : Equiv.Perm (I → Bool) where
  toFun z j := if j = i then !(z j) else z j
  invFun z j := if j = i then !(z j) else z j
  left_inv z := funext fun j => by by_cases e : j = i <;> simp [e]
  right_inv z := funext fun j => by by_cases e : j = i <;> simp [e]

/-- Flipping each site separately transfers the entropy bound to the cost
of the complementary operators needed in the completion. -/
theorem orientation [Nonempty Y] (f : (I → Bool) → W → I → Y) :
    ∃ (z : I → Bool) (g : I → (I → Y) → Y), (∀ i, Blind i (g i)) ∧
    2 * log 2 * ((∑ i, (errors (f (flip i z)) i (g i)).card:ℕ):ℝ) ≤
      (Fintype.card W:ℝ) * log (Fintype.card W) := by
  choose g hg h using fun z => column_bound (f z)
  let c i z : ℝ := (errors (f z) i (g z i)).card
  have le : ∑ z, 2 * log 2 * (∑ i, c i (flip i z)) ≤
      ∑ _z : I → Bool, (Fintype.card W:ℝ) * log (Fintype.card W) := by
    apply le_trans _ (sum_le_sum (fun z _ => h z))
    rw [← mul_sum,sum_comm]
    simp only [Equiv.sum_comp]
    rw [sum_comm,mul_sum]
  by_contra! bad
  apply not_lt_of_ge le
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro z _
  simpa [c] using bad z (fun i => g (flip i z) i) (fun i => hg _ i)

end Anchor
end
