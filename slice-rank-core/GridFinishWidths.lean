module

public import GridFinishFibre

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset

variable {n t q r : ℕ} {K J : Type} [Field K] [Fintype J] [LinearOrder J]
  {G : System (univ : Finset (Fin 4)) (Fin n) K t} {e : Positions 4 n ≃ J}
  {f : Table (Fin 4) (Fin n) K} {I : Finset (Fin 4)}

private theorem short_cut (pos : 0 < r)
    (one : ∀ a ∈ I, (fullCut f {a}).rank ≤ r)
    (S : Finset (Fin 4)) (sub : S ⊆ I) (small : S.card ≤ 1) :
    (fullCut f S).rank ≤ r := by
  rcases small.eq_or_lt with h | h
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    exact one a (sub (mem_singleton_self _))
  rw [card_eq_zero.mp (by omega : S.card = 0)]
  exact (fullCut_empty _).trans pos

private theorem three_cuts (onI : On I f) (bound : I.card ≤ 3) (pos : 0 < r)
    (one : ∀ a ∈ I, (fullCut f {a}).rank ≤ r) (S : Finset (Fin 4)) (sub : S ⊆ I) :
    (fullCut f S).rank ≤ r := by
  by_cases small : S.card ≤ 1
  · exact short_cut pos one S sub small
  rw [← relative_cut onI S]
  exact short_cut pos one _ sdiff_subset (by rw [card_sdiff_of_subset sub]; omega)

private theorem two_price (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) (card : I.card = 2) (x : Positions 4 n)
    (supp : Clean (pivots G e) f I x) (far : ∀ a ∉ I, Nat.sqrt q ≤ (x a).val) :
    ∀ S ⊆ I, (fullCut (fibre I x f) S).rank ≤ 2*Nat.sqrt q := by
  refine three_cuts (fibre_on _ _ _) (by omega) (Nat.mul_pos (by decide) (Nat.sqrt_pos.mpr hq)) ?_
  intro a ha
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (I \ {a}).card = 1 by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha),card,card_singleton])
  refine strip_rank (range (Nat.sqrt q)) (card_range _).le (fibre_on _ _ _) a ha
    (fun y => (y b).val) (by simp [hb,← Fin.ext_iff]) ?_
  intro y hy high
  obtain ⟨z,hz,eq,off⟩ := fibre_pivot supp hy
  obtain ⟨c,hc⟩ := root_axis (q:=q) (by decide)
    (fun _ v i hi le => ⟨⟨i-1,by unfold positionIndex at le; omega⟩,Nat.sub_add_cancel hi⟩)
    size fixed down hz
  change (z c).val + 1 ≤ Nat.sqrt q at hc
  have inside : c ∈ I := by
    by_contra bad
    rw [off c bad] at hc
    exact (far c bad).not_gt hc
  rw [eq c inside] at hc
  have ne : c ≠ a := by rintro rfl; omega
  have cb : c = b := mem_singleton.mp (hb ▸ (mem_sdiff.mpr ⟨inside,by simpa using ne⟩ : c ∈ I \ {a}))
  exact mem_range.mpr (cb ▸ hc)

private theorem three_price (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) (card : I.card = 3) (x : Positions 4 n)
    (supp : Clean (pivots G e) f I x) (far : ∀ a ∉ I, q ≤ (x a).val) :
    ∀ S ⊆ I, (fullCut (fibre I x f) S).rank ≤ 2*q := by
  refine three_cuts (fibre_on _ _ _) card.le (Nat.mul_pos (by decide) hq) ?_
  intro a ha
  obtain ⟨b,c,_,bc⟩ := card_eq_two.mp (show (I \ {a}).card = 2 by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr ha),card,card_singleton])
  obtain ⟨d,hd⟩ := card_eq_one.mp (show Iᶜ.card = 1 by rw [card_compl,card,Fintype.card_fin])
  have out : d ∉ I := mem_compl.mp (hd.symm ▸ mem_singleton_self d)
  let p : Fin 4 → Fin 4 := ![b,c,a,d]
  have onto : Function.Surjective p := by
    intro i
    by_cases hi : i ∈ I
    · by_cases ia : i = a
      · exact ⟨2,ia.symm⟩
      have h : i ∈ I \ {a} := mem_sdiff.mpr ⟨hi,by simpa using ia⟩
      rw [bc,mem_insert,mem_singleton] at h
      exact h.elim (fun e => ⟨0,e.symm⟩) (fun e => ⟨1,e.symm⟩)
    · have h := mem_compl.mpr hi
      rw [hd,mem_singleton] at h
      exact ⟨3,h.symm⟩
  let σ := Equiv.ofBijective p (Finite.surjective_iff_bijective.mp onto)
  refine strip_rank (grid (pivots G e) σ q) ((grid_size size fixed down σ).trans size)
    (fibre_on _ _ _) a ha (fun y => ((y b).val+1,(y c).val+1)) (by simp [bc,← Fin.ext_iff]) ?_
  intro y hy high
  obtain ⟨z,hz,eq,off⟩ := fibre_pivot supp hy
  have sub : ({b,c} : Finset (Fin 4)) ⊆ I := bc ▸ sdiff_subset
  rw [← eq b (sub (by simp)),← eq c (sub (by simp))]
  exact mem_grid (σ:=σ) (i:=z a) (j:=z d) (by rwa [eq a ha])
    (by rw [off d out]; exact far d out) (by
      change pt σ (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) ∈ _
      rwa [pt_read])

/-- At most one index reaches `L`, and no index reaches `M`. -/
def Tail (L M : ℕ) (x : Positions 4 n) : Prop :=
  (∀ a b, a ≠ b → L ≤ (x a).val → (x b).val < L) ∧ ∀ a, (x a).val < M

theorem support_tail {L M : ℕ} (hq : 0 < q) (size : t ≤ q)
    (fixed : ∀ j, (G.D j).card + 2 ≤ 4) (down : Down positionIndex (pivots G e))
    (kill : KillsProper G f) (near : Near (pivots G e) f q)
    (lo : Nat.sqrt q ≤ L) (hi : q ≤ M) (budget : t*(2*Nat.sqrt q) ≤ L) (limit : t*(2*q) ≤ M)
    (exception : ∀ x, f x ≠ 0 → x ∉ pivots G e → Tail L M x) :
    (∀ x, f x ≠ 0 → Tail L M x) ∧ ∀ S : Finset (Fin 4),
      (fullCut f S).rank ≤ if S.card = 2 then 74*q*q else M := by
  have last (x : Positions 4 n) (hx : f x ≠ 0) (a : Fin 4) : (x a).val < M := by
    by_contra! far
    let I := ({a} : Finset (Fin 4))ᶜ
    have out : a ∉ I := by simp [I]
    have high (b) (hb : b ∉ I) : M ≤ (x b).val := by
      have eq : b = a := by simpa [I] using hb
      rwa [eq]
    have clean : Clean (pivots G e) f I x := by
      intro y hy same
      by_contra miss
      have bad := (exception y hy miss).2 a
      rw [same a out] at bad
      exact far.not_gt bad
    exact limit.not_gt (fibre_price (H:=M) (by omega) le_rfl kill down near.single
      (I:=I) ⟨a,out⟩ x hx clean (fun b hb => Nat.succ_le_succ (high b hb))
      (three_price hq size fixed down (by simp [I,card_compl]) x clean
        (fun j hj => hi.trans (high j hj))))
  constructor
  · intro x hx
    refine ⟨?_,last x hx⟩
    intro a b ne ha
    by_contra! hb
    let I := ({a,b} : Finset (Fin 4))ᶜ
    have oa : a ∉ I := by simp [I]
    have ob : b ∉ I := by simp [I]
    have high (j) (hj : j ∉ I) : L ≤ (x j).val := by
      simp only [I,mem_compl,not_not,mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl <;> assumption
    have clean : Clean (pivots G e) f I x := by
      intro y hy same
      by_contra miss
      have bad := (exception y hy miss).1 a b ne
      rw [same a oa,same b ob] at bad
      exact hb.not_gt (bad ha)
    exact budget.not_gt (fibre_price (H:=L) ((Nat.sqrt_pos.mpr hq).trans_le lo) le_rfl kill down near.single
      (I:=I) ⟨a,oa⟩ x hx clean (fun j hj => Nat.succ_le_succ (high j hj))
      (two_price hq size fixed down (by simp [I,card_compl,ne]) x clean
        (fun j hj => lo.trans (high j hj))))
  · intro S
    split
    · exact pair_rank hq size fixed down kill near S (by assumption)
    have bound := short_cut (I:=univ) (f:=f) (hq.trans_le hi)
      (fun a _ => small_axis a (fun x hx => last x hx a))
    by_cases small : S.card ≤ 1
    · exact bound S (subset_univ _) small
    rw [← fullCut_compl]
    exact bound _ (subset_univ _) (by rw [card_compl,Fintype.card_fin]; omega)

#check support_tail
#print axioms support_tail

/-- Sorted, zero-based letters before undoing singleton quotients. -/
def Box (q : ℕ) (x : Positions 4 n) : Prop :=
  let σ := Tuple.sort fun a => (x a).val
  (x (σ 0)).val < Nat.sqrt q ∧ (x (σ 1)).val < q ∧
    (x (σ 2)).val < 3*q*Nat.sqrt q ∧ (x (σ 3)).val < 3*q*q

/-- All four support bounds and all cuts hold for the same relation. The
rounded box here is used for the volume count. -/
theorem finish_four (hq : 0 < q) (size : t ≤ q) (fixed : ∀ j, (G.D j).card + 2 ≤ 4)
    (down : Down positionIndex (pivots G e)) (kill : KillsProper G f)
    (supp : ∀ x, f x ≠ 0 → x ∈ pivots G e) :
    (∀ x, f x ≠ 0 → Box q x) ∧ ∀ S : Finset (Fin 4),
      (fullCut f S).rank ≤ if S.card = 2 then 74*q*q else 3*q*q := by
  have near : Near (pivots G e) f q :=
    ⟨fun _ hx => (hx.2 (supp _ hx.1)).elim,fun x hx σ a b =>
      low_pair (σ:=σ) (a:=x (σ 0)) (b:=x (σ 1)) size fixed down a b
        (by rw [pt_read]; exact supp _ hx)⟩
  have hs := Nat.sqrt_pos.mpr hq
  obtain ⟨tail,ranks⟩ := support_tail hq size fixed down kill near
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3*q) : Nat.sqrt q ≤ 3*q*Nat.sqrt q)
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3*q) : q ≤ 3*q*q)
    (by nlinarith [Nat.mul_pos hq hs]) (by nlinarith)
    (fun x hx miss => (miss (supp x hx)).elim)
  refine ⟨?_,ranks⟩
  · intro x hx
    let v := fun a => (x a).val
    let σ := Tuple.sort v
    have mono : Monotone (v ∘ σ) := Tuple.monotone_sort v
    obtain ⟨a,ha⟩ := root_axis (q:=q) (by decide)
      (fun _ u i hi le => ⟨⟨i-1,by unfold positionIndex at le; omega⟩,Nat.sub_add_cancel hi⟩)
      size fixed down (supp x hx)
    refine ⟨(mono (Fin.zero_le (σ.symm a))).trans_lt ?_,?_,?_,(tail x hx).2 _⟩
    · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using (show v a < Nat.sqrt q from ha)
    · by_contra! h
      have h2 := h.trans (mono (by decide : (1 : Fin 4) ≤ 2))
      have h3 := h.trans (mono (by decide : (1 : Fin 4) ≤ 3))
      exact h.not_gt (low_pair (σ:=σ) (a:=x (σ 0)) (b:=x (σ 1)) (i:=x (σ 2)) (j:=x (σ 3))
        size fixed down h2 h3 (by rw [pt_read]; exact supp _ hx)).2
    · by_contra! h
      exact ((tail x hx).1 (σ 2) (σ 3) (σ.injective.ne (by decide)) h).not_ge
        (h.trans (mono (by decide : (2 : Fin 4) ≤ 3)))

#check finish_four
#print axioms finish_four
end SliceCore.Block.Joint.GridTest
