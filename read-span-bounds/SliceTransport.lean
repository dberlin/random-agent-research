import SpanModel

noncomputable section
namespace Discovery
open GrowingBudget Finset
open scoped Classical

private def coord {m n : ℕ} (e : Fin n ↪ Fin m) (A : Finset (Fin n)) : A ≃ ↥(A.map e) :=
  Equiv.ofBijective (fun j => ⟨e j, mem_map.mpr ⟨j,j.property,rfl⟩⟩) (by
    constructor
    · exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro i
      obtain ⟨j,hj,he⟩ := mem_map.mp i.property
      exact ⟨⟨j,hj⟩, Subtype.ext he⟩)

private def liftBits {m n : ℕ} (e : Fin n ↪ Fin m) (A : Finset (Fin n)) :
    Bits A ↪ Bits (A.map e) where
  toFun u i := u ((coord e A).symm i)
  inj' := by
    intro u v h
    funext j
    simpa using congrFun h (coord e A j)

private theorem liftBits_apply {m n : ℕ} (e : Fin n ↪ Fin m) (A : Finset (Fin n))
    (u : Bits A) {j : Fin n} (hj : j ∈ A) (hi : e j ∈ A.map e) :
    liftBits e A u ⟨e j,hi⟩ = u ⟨j,hj⟩ :=
  congrArg u ((coord e A).symm_apply_apply ⟨j,hj⟩)

theorem transport {m n N : ℕ} {e : Fin n ↪ Fin m} {z : Input m} {P : Program m N}
    {A B : Finset (Fin n)} {x : Input n} (h : SliceProduct e z P A B x) :
    ProductAt P N (A.map e) (B.map e) (fill e z x) := by
  obtain ⟨U,V,hu,hv,ha⟩ := h
  refine ⟨U.map (liftBits e A), V.map (liftBits e B), by simpa using hu, by simpa using hv, ?_⟩
  intro a ha' b hb'
  obtain ⟨u,hu',rfl⟩ := mem_map.mp ha'
  obtain ⟨v,hv',rfl⟩ := mem_map.mp hb'
  suffices box (A.map e) (B.map e) (fill e z x) (liftBits e A u) (liftBits e B v) =
      fill e z (box A B x u v) by rw [this]; exact ha u hu' v hv'
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [fill_apply]
    have hm (S : Finset (Fin n)) : e j ∈ S.map e ↔ j ∈ S := by simp
    by_cases hj : j ∈ A
    · simp only [box, dite_eq_left hj, dite_eq_left ((hm A).mpr hj)]
      exact liftBits_apply e A u hj _
    simp only [box, dite_eq_right hj, dite_eq_right (mt (hm A).mp hj)]
    by_cases hk : j ∈ B
    · rw [dite_eq_left ((hm B).mpr hk), dite_eq_left hk]
      exact liftBits_apply e B v hk _
    rw [dite_eq_right (mt (hm B).mp hk), dite_eq_right hk, fill_apply]
  · have hm (S : Finset (Fin n)) : i ∉ S.map e := by
      intro hmem
      obtain ⟨j,_,hj⟩ := mem_map.mp hmem
      exact hi ⟨j,hj⟩
    simp only [box, dite_eq_right (hm A), dite_eq_right (hm B), fill_outside e _ _ hi]

theorem dense_slice {m n N r w : ℕ} (e : Fin n ↪ Fin m) (P : Program m N)
    (D : Finset (Input m)) (hc : ∀ x ∈ D, ∃ v : Fin (r+1) → Fin N, Cut P e w v x) :
    ∃ (z : Input m) (v : Fin (r+1) → Fin N) (H : Finset (Input n)),
      D.card ≤ 2^(m-n) * N^(r+1) * H.card ∧
      ∀ x ∈ H, fill e z x ∈ D ∧ Cut P e w v (fill e z x) := by
  let O := (univ.map e)ᶜ
  let K := Bits O × (Fin (r+1) → Fin N)
  let key : Input m → K := fun x => (fun i => x i,
    if h : x ∈ D then (hc x h).choose else fun _ => P.source)
  let F := fun k : K => D.filter fun x => key x = k
  have ne : (univ : Finset K).Nonempty :=
    ⟨(fun _ => false, fun _ => P.source), mem_univ _⟩
  obtain ⟨k,_,hmax⟩ := exists_max_image univ (fun k => (F k).card) ne
  let z : Input m := fun i => if hi : i ∈ O then k.1 ⟨i,hi⟩ else false
  let proj : Input m → Input n := fun x j => x (e j)
  have recov (x : Input m) (hx : x ∈ F k) : fill e z (proj x) = x := by
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [fill_apply]
    have ho : i ∈ O := by simpa [O] using hi
    rw [fill_outside e z _ hi]
    unfold z
    rw [dite_eq_left ho]
    exact congrFun (congrArg Prod.fst (mem_filter.mp hx).2.symm) ⟨i,ho⟩
  refine ⟨z,k.2,(F k).image proj,?_,?_⟩
  · have hinj : Set.InjOn proj ↑(F k) := by
      intro x hx y hy h
      exact (recov x hx).symm.trans ((congrArg (fill e z) h).trans (recov y hy))
    rw [card_image_of_injOn hinj]
    have hK : (univ : Finset K).card = 2^(m-n) * N^(r+1) := by
      have hO : O.card = m - n := by simp [O, card_compl]
      simp [K, Bits, hO]
    calc
      D.card = ∑ i : K, (F i).card := card_eq_sum_card_fiberwise (f := key) (fun _ _ => mem_univ _)
      _ ≤ ∑ _i : K, (F k).card := sum_le_sum hmax
      _ = _ := by rw [sum_const, smul_eq_mul, hK]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [recov x hx]
    obtain ⟨hd,he⟩ := mem_filter.mp hx
    refine ⟨hd,?_⟩
    rw [← he]
    simpa only [key, dite_eq_left hd] using (hc x hd).choose_spec

#print axioms transport
#print axioms dense_slice
end Discovery
