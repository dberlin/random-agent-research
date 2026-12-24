module
public import WeightedReflect
public import WeightedErase

@[expose] public section
namespace PartialComposition.Weighted
open Finset Spectral Round
open scoped Classical
noncomputable section

variable {n h N a c D : ℕ}

/-- The original index of a block retained after deleting the first `h` blocks. -/
def offset (e : n = h + N) (j : Fin N) : Fin n := ⟨h + j.val, by omega⟩

private theorem layer_exists (le : a ≤ n) : ∃ s : Cube (Fin n), (sites s).card = a := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using le)
  refine ⟨(sitesEquiv n).symm S, ?_⟩
  change ((sitesEquiv n) ((sitesEquiv n).symm S)).card = a
  rw [Equiv.apply_symm_apply, hs]

private theorem sites_append (s : Cube (Fin h)) (t : Cube (Fin N)) :
    (sites (Fin.append s t)).card = (sites s).card + (sites t).card := by
  simp only [sites, card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- One polynomial witnesses all labels obtainable by filling the prefix, including
those obtained from different prefix strings at the same retained input. -/
private theorem prefix_margin {J : Fin (h + N) → Type} [∀ i, Fintype (J i)]
    {f : Promise (Cube (Fin (h + N)))} {g : (i : Fin (h + N)) → Promise (Cube (J i))}
    (heavy : ∀ i : Fin (h + N), i.val < h → 3^12*32768*D < bdeg (g i))
    (hd : degree (blocks J) (composition f g) ≤ D) :
    ∃ q, Deg (blocks (fun j => J (Fin.natAdd h j))).coord D q ∧ (∀ y, |q y| ≤ 1) ∧
      ∀ y t, complete (fun j => g (Fin.natAdd h j)) y t →
        ∀ s : Cube (Fin h), ∀ b, f (Fin.append s t) = some b → 1/4 ≤ sgn b * q y := by
  let L := fun i : Fin h => J (Fin.castAdd N i)
  let R := fun j : Fin N => J (Fin.natAdd h j)
  let join := fun (x : Blocks L) (y : Blocks R) =>
    Fin.addCases (motive := fun i => Cube (J i)) x y
  obtain ⟨p,dp,bp,mp⟩ := optimal (blocks J) (composition f g)
  have dx (y : Blocks R) : Deg (blocks L).coord D (fun x => p (join x y)) := by
    have d := (dp.mono hd).subst (y := (blocks L).coord) (a := 1) (fun x => join x y) (by
      rintro ⟨i,j⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [Bits.coord, bit, blocks, join, Fin.addCases_left]
        exact Deg.var (x := (blocks L).coord) ⟨i,j⟩
      | right i =>
        simp only [Bits.coord, bit, blocks, join, Fin.addCases_right]
        exact Deg.constant _)
    rwa [mul_one] at d
  have dy (x : Blocks L) : Deg (blocks R).coord D (fun y => p (join x y)) := by
    have d := (dp.mono hd).subst (y := (blocks R).coord) (a := 1) (join x) (by
      rintro ⟨i,j⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [Bits.coord, bit, blocks, join, Fin.addCases_left]
        exact Deg.constant _
      | right i =>
        simp only [Bits.coord, bit, blocks, join, Fin.addCases_right]
        exact Deg.var (x := (blocks R).coord) ⟨i,j⟩)
    rwa [mul_one] at d
  obtain ⟨q,dq,bq,mq⟩ := eraseHeavy (blocks R) (fun i => g (Fin.castAdd N i))
    (fun z => p (join z.1 z.2)) (fun i => heavy _ i.isLt) dx dy (fun _ => bp _)
  refine ⟨q,dq,bq,?_⟩
  intro y t ht s b hb
  apply mq y b
  refine ⟨s, fun x hx => mp (join x y) b ?_⟩
  refine (complete_value f (z := Fin.append s t) ?_).trans hb
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [join, Fin.addCases_left, Fin.append_left] using hx i
  | right i => simpa only [join, Fin.addCases_right, Fin.append_right] using ht i

/-- Oppositely labelled full layers remain separated after erasing a heavy prefix.
The residual two-layer promise costs at most a single cubic amplification. -/
theorem erasePrefix {J : Fin n → Type} [∀ i, Fintype (J i)]
    {f : Promise (Cube (Fin n))} {g : (i : Fin n) → Promise (Cube (J i))} {b : Bool}
    (e : n = h + N) (hac : a < c) (hc : c ≤ n) (pos : ∀ i, 0 < bdeg (g i))
    (ha : ∀ s, (sites s).card = a → f s = some b)
    (hz : ∀ s, (sites s).card = c → f s = some (!b))
    (heavy : ∀ i : Fin n, i.val < h → 3^12*32768*D < bdeg (g i))
    (hd : degree (blocks J) (composition f g) ≤ D)
    {x₀ y₀ : ℕ} (lx : x₀ ≤ a) (ux : a ≤ x₀+h) (ly : y₀ ≤ c) (uy : c ≤ y₀+h) :
    h < c - a ∧ ∃ f' : Promise (Cube (Fin N)),
      (∀ s, (sites s).card = x₀ → f' s = some b) ∧
      (∀ s, (sites s).card = y₀ → f' s = some (!b)) ∧
      degree (blocks (fun j => J (offset e j))) (composition f' (fun j => g (offset e j))) ≤ 3*D := by
  subst n
  let R := fun j : Fin N => J (Fin.natAdd h j)
  let G := fun j : Fin N => g (Fin.natAdd h j)
  obtain ⟨q,dq,bq,mq⟩ := prefix_margin heavy hd
  have margin (y : Blocks R) (t : Cube (Fin N)) (ht : complete G y t) (k : ℕ) (w : Bool)
      (layer : ∀ s, (sites s).card = k → f s = some w)
      (lo : (sites t).card ≤ k) (hi : k ≤ (sites t).card + h) : 1/4 ≤ sgn w * q y := by
    obtain ⟨s,hs⟩ := layer_exists (a := k - (sites t).card) (n := h) (by omega)
    exact mq y t ht s w (layer _ (by rw [sites_append, hs]; omega))
  have gap : h < c - a := by
    by_contra! bad
    obtain ⟨t,ht⟩ := layer_exists (n := N) (a := c-h) (by omega)
    choose y hy using fun j : Fin N => attain_of_bdeg_pos (pos (Fin.natAdd h j)) (t j)
    have l := margin y t hy a b ha (by omega) (by omega)
    have u := margin y t hy c (!b) hz (by omega) (by omega)
    cases b <;> simp [sgn] at l u <;> linarith
  let f' : Promise (Cube (Fin N)) := fun t =>
    if (sites t).card = x₀ then some b else if (sites t).card = y₀ then some (!b) else none
  refine ⟨gap, f', fun t ht => ite_eq_left ht, ?_, ?_⟩
  · intro t ht
    exact (ite_eq_right (by omega : (sites t).card ≠ x₀)).trans (ite_eq_left ht)
  change degree (blocks R) (composition f' G) ≤ 3*D
  apply minimum (p := fun y => cubic (q y))
  refine ⟨(iter_deg dq 1).mono (by rw [pow_one]), fun y => preserves (bq y) 1, ?_⟩
  intro y w hw
  have l : 1/4 ≤ sgn w * q y := by
    unfold composition at hw
    split at hw
    · rename_i ht
      unfold f' at hw
      split at hw
      · cases hw
        exact margin y _ ht.choose_spec a b ha (by omega) (by omega)
      · split at hw
        · cases hw
          exact margin y _ ht.choose_spec c (!b) hz (by omega) (by omega)
        · contradiction
    · contradiction
  have u := abs_le.mp (bq y)
  cases w <;> simp only [sgn, Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul] at l ⊢
  · rw [← show cubic (-q y) = -cubic (q y) from odd 1 _]
    exact amplify_quarter l (by linarith)
  · exact amplify_quarter l u.2

#check offset
#print axioms offset
#check erasePrefix
#print axioms erasePrefix
end
end PartialComposition.Weighted
