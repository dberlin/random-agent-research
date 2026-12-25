module

public import Component
public import TreeSeparator

@[expose] public section
namespace AdaptiveMCSP
open Finset Classical
noncomputable section

variable {X A I : Type} [Fintype X] {m q H : ℕ} {f : A → X → Bool}
    {mask : I → A → Finset X} {s : Finset A}

/-- Only the exterior endpoint of each crossing edge has to be fixed. -/
def Tree.BoundaryEq (T : Tree m) (C : Finset (Fin (m+1)))
    (w z : Fin (m+1) → A × I) : Prop :=
  ∀ e, (e.succ ∈ C → T.parent e ∉ C → w (T.parent e) = z (T.parent e)) ∧
    (T.parent e ∈ C → e.succ ∉ C → w e.succ = z e.succ)

private theorem boundary_of_marks (T : Tree m) (S : Finset (Fin (m+1)))
    (c : Fin (m+1) → Fin (m+1))
    (edge : ∀ e : Fin m, e.succ ∉ S → T.parent e ∉ S → c e.succ = c (T.parent e))
    {w z : Fin (m+1) → A × I} (same : ∀ v ∈ S, w v = z v) (j : Fin (m+1)) :
    T.BoundaryEq ((univ \ S).filter fun v => c v = j) w z := by
  intro e
  constructor
  · intro hi ho
    apply same
    by_contra hn
    obtain ⟨hs,hj⟩ := mem_filter.mp hi
    exact ho (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,
      (edge e (mem_sdiff.mp hs).2 hn).symm.trans hj⟩)
  · intro hi ho
    apply same
    by_contra hn
    obtain ⟨hs,hj⟩ := mem_filter.mp hi
    exact ho (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,
      (edge e hn (mem_sdiff.mp hs).2).trans hj⟩)

/-- The exchanged assembly need not produce the original table, or even an
allowed one. Its exterior fixes the region, and only the two original tables
are used for the donor tests. -/
theorem Assembly.component_eq_of_exchange {V : Type} [DecidableEq V]
    {C : Finset V} {w z : V → A × I} {h h' : X → Bool}
    (p : Assembly f mask s q H (Prod.fst ∘ w) (Prod.snd ∘ w) h)
    (r : Assembly f mask s q H (Prod.fst ∘ z) (Prod.snd ∘ z) h)
    (hc : Clean f mask q s) (size : C.card ≤ H)
    (mix : Assembly f mask s q H (Prod.fst ∘ C.piecewise w z) (Prod.snd ∘ C.piecewise w z) h') :
    C.image (Prod.fst ∘ w) = C.image (Prod.fst ∘ z) := by
  apply p.component_eq r hc size
  refine Eq.trans ?_ (mix.region_eq r ?_)
  · apply biUnion_congr rfl
    intro v hv
    simp only [Function.comp_apply, piecewise_eq_of_mem _ _ _ hv]
  · intro v hv
    simp only [Function.comp_apply, piecewise_eq_of_notMem _ _ _ hv]

variable [Fintype I]

private theorem count_from_donor_lists (u : Finset (Fin (m+1) → A × I))
    (lists : ∀ v, ∃ d : Finset A, d.card ≤ H ∧ ∀ w ∈ u, (w v).1 ∈ d) :
    u.card ≤ (H * Fintype.card I)^(m+1) := by
  choose d size mem using lists
  have sub : u ⊆ Fintype.piFinset (fun v => d v ×ˢ (univ : Finset I)) := by
    intro w hw
    exact Fintype.mem_piFinset.mpr fun v => mem_product.mpr ⟨mem v w hw,mem_univ _⟩
  apply (card_le_card sub).trans
  rw [Fintype.card_piFinset]
  refine (prod_le_pow_card _ _ (H * Fintype.card I) ?_).trans (by rw [card_fin])
  intro v _
  rw [card_product, card_univ]
  exact Nat.mul_le_mul_right _ (size v)

/-- Fixed-tree history bound. A record consists of an allowed table and the
full donor/occurrence pairs on the separator. The exchanged history is not
required to belong to `runs`. -/
theorem component_count (T : Tree m) (s : Finset A) (runs : Finset (Fin (m+1) → A × I))
    (allowed : Finset (X → Bool)) (hH : 1 ≤ H) (hc : Clean f mask q s)
    (fill : ∀ w ∈ runs, ∃ h ∈ allowed, Assembly f mask s q H (Prod.fst ∘ w) (Prod.snd ∘ w) h)
    (swap : ∀ w ∈ runs, ∀ z ∈ runs, ∀ C, T.BoundaryEq C w z →
      ∃ h', Assembly f mask s q H (Prod.fst ∘ C.piecewise w z) (Prod.snd ∘ C.piecewise w z) h') :
    runs.card ≤ allowed.card * (s.card * Fintype.card I)^((m+1)/H) *
      (H * Fintype.card I)^(m+1) := by
  obtain rfl | ⟨w₀,hw₀⟩ := runs.eq_empty_or_nonempty
  · simp
  obtain ⟨_,_,p₀⟩ := fill w₀ hw₀
  have pos : 0 < s.card * Fintype.card I := Nat.mul_pos (card_pos.mpr ⟨_,p₀.values 0⟩)
    (Fintype.card_pos_iff.mpr ⟨(w₀ 0).2⟩)
  obtain ⟨S,c,cost,small,edge⟩ := tree_separator T hH
  let records := allowed ×ˢ Fintype.piFinset (fun _ : ↥S => s ×ˢ (univ : Finset I))
  have price : records.card ≤ allowed.card * (s.card * Fintype.card I)^((m+1)/H) := by
    simp only [records, card_product, Fintype.card_piFinset, card_univ, prod_const,
      Fintype.card_coe]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos
      ((Nat.le_div_iff_mul_le hH).mpr (by rwa [Nat.mul_comm])))
  let fibre := fun r : (X → Bool) × (↥S → A × I) => runs.filter fun w =>
    Assembly f mask s q H (Prod.fst ∘ w) (Prod.snd ∘ w) r.1 ∧ ∀ v : ↥S, w v.val = r.2 v
  have cover : runs ⊆ records.biUnion fibre := by
    intro w hw
    obtain ⟨h,ha,p⟩ := fill w hw
    refine mem_biUnion.mpr ⟨(h, fun v : ↥S => w v), mem_product.mpr ⟨ha,?_⟩,
      mem_filter.mpr ⟨hw,p,fun _ => rfl⟩⟩
    exact Fintype.mem_piFinset.mpr fun v => mem_product.mpr ⟨p.values v,mem_univ _⟩
  have size (r) (_ : r ∈ records) : (fibre r).card ≤ (H * Fintype.card I)^(m+1) := by
    obtain h | ⟨z,hz⟩ := (fibre r).eq_empty_or_nonempty
    · simp [h]
    obtain ⟨hz,pz,rz⟩ := mem_filter.mp hz
    apply count_from_donor_lists
    intro v
    by_cases hv : v ∈ S
    · refine ⟨{(z v).1}, (card_singleton _).le.trans hH, ?_⟩
      intro w hw
      exact mem_singleton.mpr (congrArg Prod.fst
        (((mem_filter.mp hw).2.2 ⟨v,hv⟩).trans (rz ⟨v,hv⟩).symm))
    let C := (univ \ S).filter fun u => c u = c v
    refine ⟨C.image (Prod.fst ∘ z), card_image_le.trans (small (c v)), ?_⟩
    intro w hw
    obtain ⟨hw,pw,rw⟩ := mem_filter.mp hw
    have same (u) (hu : u ∈ S) : w u = z u := (rw ⟨u,hu⟩).trans (rz ⟨u,hu⟩).symm
    obtain ⟨_,mix⟩ := swap w hw z hz C (boundary_of_marks T S c edge same (c v))
    rw [← pw.component_eq_of_exchange pz hc (small (c v)) mix]
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,rfl⟩,rfl⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right _ price)
  simpa using sum_le_sum size

#check component_count
#print axioms component_count
#print axioms Assembly.component_eq_of_exchange
end
end AdaptiveMCSP
