module

public import FourPattern

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- The restriction of a stable box detects every essential singleton, even
when the remaining list is not a minimum decomposition. -/
theorem Rectangular.Stable.detects {I J F : Type} [Fintype I] [Fintype J] [Field F]
    {X : I → Type} {T : J → (∀ i, X i) → F} {q : ℕ} {S : ∀ i, Finset (X i)}
    (stable : Rectangular.Stable T q S) {s : I} {f : X s → F}
    (essential : Rectangular.Essential T s q f) : ∃ a ∈ S s, f a ≠ 0 := by
  obtain ⟨c,l,len,p,H,_,rest,fail⟩ := essential
  by_contra! zero
  apply fail
  have back := (stable F (RingHom.id F) c l len p).mpr
  apply back
  have eq : Rect.keep S (fun x => (∑ j, c j * T j x) - f (x s) * H x) =
      Rect.keep S (fun x => ∑ j, c j * T j x) := by
    funext x
    unfold Rect.keep
    split
    · rename_i h
      simp only [zero _ (h s), zero_mul, sub_zero]
    · rfl
  simpa only [eq, RingHom.id_apply] using rest.masked S

namespace FullPair
variable {J X Y Z F : Type} [Field F] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty X] [Nonempty Y] [Nonempty Z] {t k q : ℕ}

/-- For every output position there is a single member of the family on which
removing just that position changes feasibility of the same ordered list. -/
theorem all_indicators (F : Type) [Field F] (J : Type) [Fintype J] [Nonempty J]
    (ht : 0 < t) (hk : 0 < k) (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k)
    (hz : Fintype.card Z = t*k+1) (len : Fintype.card (Slots t k) < q) :
    ∃ T : J → Point (J × X × Y × Z) X Y Z → F,
      (∀ j, ¬ Rectangular.Realizes (T j) (cuts t k)) ∧
      ∀ o : J × X × Y × Z, Rectangular.Essential T out q (fun a => if a = o then 1 else 0) ∧
        ∀ S : ∀ a, Finset (axes (J × X × Y × Z) X Y Z a), o ∉ S out →
          Rectangular.Realizes (Rect.keep S (T o.1)) (cuts t k) := by
  obtain ⟨R,P,z,iso⟩ := isolated_rows (F := F) (X := X) (Y := Y) (Z := Z) hk
    (by omega) (by omega)
  let U (j : J) (p : J × X × Y × Z) := if p.1 = j then R p.2 else 0
  let T := fun j => table (U j)
  have fail (j : J) : ¬ Rectangular.Realizes (T j) (cuts t k) := by
    intro h
    obtain ⟨H,hH⟩ := (realizes_iff (U j)).mp h
    apply H.misses_basis hk hx.ge hy.ge (by omega) R
    intro i
    simpa [U] using hH (j,i)
  refine ⟨T, fail, ?_⟩
  rintro ⟨j,i⟩
  let c : J → F := fun a => if a = j then 1 else 0
  have eq : (fun p => ∑ a, c a * T a p) = T j := by funext p; simp [c, ite_mul]
  let V (a : J × X × Y × Z) := U j a - (if a = (j,i) then (1 : F) else 0) • R i
  have rep : Rectangular.Realizes (table V) (cuts t k) := by
    apply (realizes_iff V).mpr
    obtain ⟨H,hH⟩ := (P i).hyperplane (z i) hk hx hy hz
    refine ⟨H, ?_⟩
    rintro ⟨a,b⟩
    by_cases h : a = j
    · subst a
      by_cases same : i = b
      · subst b; simpa [V,U] using H.zero
      · simpa [V,U,Ne.symm same] using hH (R b) ((iso i b).trans (ite_eq_right same))
    · simpa [V,U,h] using H.zero
  constructor
  · refine ⟨c,_,len,cuts t k,fun p => R i (p fst,p snd,p last), ?_,?_,?_⟩
    · intro p r same
      simp only [same fst (by decide), same snd (by decide), same last (by decide)]
    · unfold table at rep
      simpa only [T, table, V, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using rep
    · rw [eq]; exact fail j
  · intro S missing
    have equal : Rect.keep S (T j) = Rect.keep S (table V) := by
      funext p
      unfold Rect.keep
      split
      · rename_i keep
        have ne : p out ≠ (j,i) := fun e => missing (e ▸ keep out)
        simp [T,table,V,ne]
      · rfl
    rw [equal]
    exact rep.masked S

/-- The same family forces the full output axis and the full common factor
space in the rectangular statements of Theorems 7 and 10. -/
theorem sharp_family (F : Type) [Field F] (J : Type) [Fintype J] [Nonempty J]
    (ht : 0 < t) (hk : 0 < k) (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k)
    (hz : Fintype.card Z = t*k+1) (len : Fintype.card (Slots t k) < q) :
    ∃ T : J → Point (J × X × Y × Z) X Y Z → F,
      (∀ j, ¬ Rectangular.Realizes (T j) (cuts t k)) ∧
      (∀ S, (∀ j, ¬ Rectangular.Realizes (Rect.keep S (T j)) (cuts t k)) →
        (S out).card = Fintype.card J * ((t+k)^2 * (t*k+1))) ∧
      Module.finrank F (Submodule.span F {f | Rectangular.Essential T out q f}) =
        Fintype.card J * ((t+k)^2 * (t*k+1)) := by
  obtain ⟨T,fail,essential⟩ := all_indicators F J ht hk hx hy hz len
  have size : Fintype.card (J × X × Y × Z) = Fintype.card J * ((t+k)^2 * (t*k+1)) := by
    simp only [Fintype.card_prod,hx,hy,hz,sq,mul_assoc]
  refine ⟨T,fail,?_,?_⟩
  · intro S retained
    have full : (S out : Finset (J × X × Y × Z)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro o
      by_contra missing
      exact retained o.1 ((essential o).2 S missing)
    exact (congrArg Finset.card full).trans (Finset.card_univ.trans size)
  · have top : Submodule.span F {f | Rectangular.Essential T out q f} =
        (⊤ : Submodule F (J × X × Y × Z → F)) := by
      apply top_unique
      rw [← (Pi.basisFun F (J × X × Y × Z)).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨o,rfl⟩
      apply Submodule.subset_span
      have e : Pi.basisFun F (J × X × Y × Z) o =
          (fun a => if a = o then (1 : F) else 0) := by
        funext a
        simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
      rw [e]
      exact (essential o).1
    rw [top, finrank_top, Module.finrank_pi]
    exact size

/-- Theorem 13, both lower bounds for every threshold and every field.
The tensors witnessing both assertions are the same. -/
theorem four_sharp_lower (F : Type) [Field F] (s q : ℕ) (hs : 0 < s) (hq : 4 ≤ q) :
    ∃ k : ℕ, 0 < k ∧ Fintype.card (Slots (k*k) k) < q ∧
      ∃ T : Fin s → Point (Fin s × Inputs k) (Fin (k*k+k)) (Fin (k*k+k)) (Fin (k*k*k+1)) → F,
        (∀ j, ¬ Rectangular.Realizes (T j) (cuts (k*k) k)) ∧
        (∀ S, (∀ j, ¬ Rectangular.Realizes (Rect.keep S (T j)) (cuts (k*k) k)) →
          s * q^3 * Nat.sqrt q ≤ 16384 * (S out).card) ∧
        s * q^3 * Nat.sqrt q ≤ 16384 *
          Module.finrank F (Submodule.span F {f | Rectangular.Essential T out q f}) := by
  obtain ⟨k,hk,len,bound⟩ := four_parameters s q hq
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero (k*k+k) := ⟨by omega⟩
  have length : Fintype.card (Slots (k*k) k) < q := by
    simp only [Slots, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨T,fail,box,span⟩ := sharp_family (X := Fin (k*k+k)) (Y := Fin (k*k+k))
    (Z := Fin (k*k*k+1)) F (Fin s) (Nat.mul_pos hk hk) hk (Fintype.card_fin _)
      (Fintype.card_fin _) (Fintype.card_fin _) length
  refine ⟨k,hk,length,T,fail,?_,?_⟩
  · intro S retained
    rw [box S retained, Fintype.card_fin]
    exact bound
  · rw [span, Fintype.card_fin]
    exact bound

#check four_sharp_lower
#print axioms four_sharp_lower
#check Rectangular.Stable.detects
#print axioms Rectangular.Stable.detects
#check all_indicators
#print axioms all_indicators
#check sharp_family
#print axioms sharp_family
end FullPair
end SliceCore.Block
