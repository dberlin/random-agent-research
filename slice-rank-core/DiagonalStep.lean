module

public import PatternRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Module

variable {I J V F : Type} [Field F] [Fintype V]

/-- Choose independent pivot columns and correct the all-ones vector on those
columns alone. In particular no genericity or extension of the field is needed. -/
theorem exists_killing_vector [Fintype J] (L : (V → F) →ₗ[F] (J → F)) (S : Finset V) :
    ∃ (w : V → F) (D : Finset V), L w = 0 ∧ D ⊆ S ∧ S.card - Fintype.card J ≤ D.card ∧
      ∀ v ∈ D, w v = 1 := by
  let e (v : V) := (Pi.single v 1 : V → F)
  let col (v : V) := L (e v)
  obtain ⟨K, a, ha, span, li⟩ := exists_linearIndependent' F col
  let _ := Fintype.ofInjective a ha
  have small : Fintype.card K ≤ Fintype.card J := by
    simpa only [finrank_pi] using li.fintype_card_le_finrank
  have mem : L 1 ∈ Submodule.span F (Set.range (col ∘ a)) := by
    rw [span]
    have eq : (1 : V → F) = ∑ v, e v := by
      funext v
      simp [e, Finset.sum_apply, Pi.single_apply]
    rw [eq, map_sum]
    exact Submodule.sum_mem _ fun v _ => Submodule.subset_span ⟨v, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp mem
  let B := Finset.univ.image a
  refine ⟨1 - ∑ i, c i • e (a i), S \ B, ?_, Finset.sdiff_subset, ?_, ?_⟩
  · rw [map_sub, map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr hc.symm
  · have hb : B.card ≤ Fintype.card J := Finset.card_image_le.trans small
    exact (Nat.sub_le_sub_left hb _).trans (Finset.le_card_sdiff B S)
  · intro v hv
    have ne (i : K) : v ≠ a i := fun h =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
    simp [e, Finset.sum_apply, ne]

private def Split (A : Finset I) (T : Table I V F) : Prop :=
  ∃ B C : Finset I, B ⊆ A ∧ C ⊆ A ∧ B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧
    ∃ f g : Table I V F, On B f ∧ On C g ∧ T = f * g

private def Isolated (s : I) (T : Table I V F) : Prop :=
  ∃ (f : V → F) (g : Table I V F), ∀ v x, T (Function.update x s v) = f v * g x

private def contract (s : I) (w : V → F) (T : Table I V F) : Table I V F :=
  fun x => ∑ v, w v * T (Function.update x s v)

private theorem oriented {A B C : Finset I} {s : I} {f g : Table I V F}
    (hb : B ⊆ insert s A) (hc : C ⊆ insert s A) (nc : C.Nonempty)
    (dis : Disjoint B C) (sc : s ∉ C) (hf : On B f) (hg : On C g)
    (w : V → F) : Isolated s (f * g) ∨ Split A (contract s w (f * g)) := by
  have fix (v : V) (x : I → V) : g (Function.update x s v) = g x :=
    congrFun (hg.fixed sc v) x
  by_cases h : (B.erase s).Nonempty
  · right
    refine ⟨B.erase s, C, ?_, ?_, h, nc, dis.mono_left (Finset.erase_subset _ _),
      contract s w f, g, ?_, hg, ?_⟩
    · intro i hi
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (hb mem)).resolve_left ne
    · intro i hi
      exact (Finset.mem_insert.mp (hc hi)).resolve_left (fun e => sc (e ▸ hi))
    · intro x y e
      exact Finset.sum_congr rfl fun v _ => congrArg (w v * ·) (hf.row s v x y e)
    · funext x
      simp only [contract, Pi.mul_apply, fix, Finset.sum_mul, mul_assoc]
  · left
    refine ⟨fun v => f (fun _ => v), g, fun v x => ?_⟩
    rw [Pi.mul_apply, fix]
    refine congrArg (· * g x) (hf _ _ fun i hi => ?_)
    have eq : i = s := by
      by_contra ne
      exact h ⟨i, Finset.mem_erase.mpr ⟨ne, hi⟩⟩
    subst i
    exact Function.update_self ..

private theorem split_contract {A : Finset I} {s : I} {T : Table I V F}
    (h : Split (insert s A) T) (w : V → F) (hn : ¬ Isolated s T) :
    Split A (contract s w T) := by
  obtain ⟨B, C, hb, hc, nb, nc, dis, f, g, hf, hg, rfl⟩ := h
  by_cases sc : s ∈ C
  · rw [mul_comm] at hn ⊢
    exact (oriented hc hb nb dis.symm (Finset.disjoint_left.mp dis · sc) hg hf w).resolve_left hn
  · exact (oriented hb hc nc dis sc hf hg w).resolve_left hn

/-- Active axes shrink, while the letter and summand types stay fixed. The last
single axis admits no split, so this induction also handles the matrix step. -/
private theorem diagonal_bound (A : Finset I) (ne : A.Nonempty) (S : Finset V)
    (T : Table I V F) (K : Finset J) (U : J → Table I V F)
    (diag : ∀ v ∈ S, ∀ x, (∀ i ∈ A, x i = v) → T x ≠ 0)
    (off : ∀ x, ∀ i ∈ A, ∀ j ∈ A, x i ≠ x j → T x = 0)
    (split : ∀ j ∈ K, Split A (U j))
    (eq : ∀ x, T x = ∑ j ∈ K, U j x) : S.card ≤ K.card := by
  induction A using Finset.induction_on generalizing S T K U with
  | empty => simp at ne
  | @insert s A hs ih =>
    by_cases na : A.Nonempty
    · let H := K.filter fun j => Isolated s (U j)
      choose f g fac using fun j : ↥H => (Finset.mem_filter.mp j.property).2
      let L : (V → F) →ₗ[F] (↥H → F) :=
        { toFun := fun w j => ∑ v, w v * f j v
          map_add' := by intros; funext; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := by intros; funext; simp [Finset.mul_sum, mul_assoc] }
      obtain ⟨w, D, kill, sub, size, one⟩ := exists_killing_vector L S
      let R := K.filter fun j => ¬ Isolated s (U j)
      have rem : D.card ≤ R.card := by
        apply ih na D (contract s w T) R (fun j => contract s w (U j))
        · intro v hv x hx
          obtain ⟨i, hi⟩ := na
          unfold contract
          rw [Finset.sum_eq_single v, one v hv, one_mul]
          · apply diag v (sub hv)
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | ha
            · exact Function.update_self ..
            · rw [Function.update_of_ne (show k ≠ s from fun e => hs (e ▸ ha)), hx k ha]
          · intro u _ hu
            rw [off _ s (Finset.mem_insert_self ..) i (Finset.mem_insert_of_mem hi), mul_zero]
            rw [Function.update_self, Function.update_of_ne (show i ≠ s by rintro rfl; exact hs hi),
              hx i hi]
            exact hu
          · simp
        · intro x i hi j hj diff
          refine Finset.sum_eq_zero fun v _ => ?_
          rw [off _ i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj), mul_zero]
          rwa [Function.update_of_ne (show i ≠ s by rintro rfl; exact hs hi),
            Function.update_of_ne (show j ≠ s by rintro rfl; exact hs hj)]
        · intro j hj
          obtain ⟨mem, notIso⟩ := Finset.mem_filter.mp hj
          exact split_contract (split j mem) w notIso
        · intro x
          simp only [contract, eq, Finset.mul_sum]
          rw [Finset.sum_comm]
          symm
          apply Finset.sum_filter_of_ne
          intro j hj nz iso
          let k : ↥H := ⟨j, Finset.mem_filter.mpr ⟨hj, iso⟩⟩
          have zero : ∑ v, w v * f k v = 0 := congrFun kill k
          apply nz
          change ∑ v, w v * U k.val (Function.update x s v) = 0
          simp only [fac, ← mul_assoc, ← Finset.sum_mul, zero, zero_mul]
      rw [Fintype.card_coe] at size
      have count : H.card + R.card = K.card := Finset.card_filter_add_card_filter_not _
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp na] at split diag
      have empty : K = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨j, hj⟩
        obtain ⟨B, C, hb, hc, ⟨b, hB⟩, ⟨c, hC⟩, dis, _⟩ := split j hj
        have hbs : b = s := Finset.mem_singleton.mp (hb hB)
        have hcs : c = s := Finset.mem_singleton.mp (hc hC)
        subst b; subst c
        exact Finset.disjoint_left.mp dis hB hC
      have none : S = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨v, hv⟩
        exact diag v hv (fun _ => v) (fun _ _ => rfl) (by simp [eq, empty])
      simp [none]

variable [Fintype I] [Nonempty I] {X : I → Type} {l : ℕ} {p : Fin l → Pattern I}

/-- A nonzero diagonal subtensor bounds the length of every list of nontrivial
partitions, including bipartitions. The alphabets may differ from axis to axis. -/
theorem diagonal_partition_lower {T : (∀ i, X i) → F} (φ : ∀ i, V → X i)
    (diag : ∀ v, T (fun i => φ i v) ≠ 0)
    (off : ∀ x : I → V, ∀ i j, x i ≠ x j → T (fun k => φ k (x k)) = 0)
    (hp : ∀ j, 1 < (p j).parts.card) (h : Rectangular.Realizes T p) :
    Fintype.card V ≤ l := by
  obtain ⟨f, dep, eq⟩ := h.pull (Y := fun _ => V) φ
  let U (j : Fin l) (x : I → V) := ∏ B ∈ (p j).parts, f j B x
  suffices (Finset.univ : Finset V).card ≤ (Finset.univ : Finset (Fin l)).card by
    simpa using this
  refine diagonal_bound Finset.univ Finset.univ_nonempty _ (fun x => T (fun i => φ i (x i)))
    _ U ?_ (fun x i _ j _ => off x i j) ?_ eq
  · intro v _ x hx
    have e : x = fun _ => v := funext fun i => hx i (Finset.mem_univ _)
    rw [e]
    exact diag v
  · intro j _
    obtain ⟨s⟩ := ‹Nonempty I›
    obtain ⟨B, ⟨hb, _⟩, _⟩ := (p j).unique s
    obtain ⟨C, hc, cb⟩ := Finset.exists_mem_ne (hp j) B
    have away (D : Finset I) (hd : D ∈ (p j).parts.erase B) : D ⊆ Finset.univ \ B := by
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hd
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hB =>
        ne (((p j).unique i).unique ⟨mem, hi⟩ ⟨hb, hB⟩)⟩
    obtain ⟨i, hi⟩ := (p j).nonempty C hc
    refine ⟨B, Finset.univ \ B, Finset.subset_univ _, Finset.sdiff_subset,
      (p j).nonempty B hb, ⟨i, away C (Finset.mem_erase.mpr ⟨cb, hc⟩) hi⟩,
      Finset.disjoint_sdiff, f j B, fun x => ∏ D ∈ (p j).parts.erase B, f j D x,
      dep j B hb, ?_, ?_⟩
    · intro x y same
      exact Finset.prod_congr rfl fun D hd => dep j D (Finset.mem_erase.mp hd).2 x y
        fun k hk => same k (away D hd hk)
    · funext x
      exact (Finset.mul_prod_erase _ (fun D => f j D x) hb).symm

/-- One unit point per label, with independent relabellings of the axes. -/
def guard (F : Type) [Field F] (φ : ∀ i, V → X i) (x : ∀ i, X i) : F :=
  ∑ v, if ∀ i, x i = φ i v then 1 else 0

/-- The diagonal guard works against any prescribed list of nontrivial
partitions. For the upper bound assign one point per term and pad by zeros. -/
theorem guard_realizes_iff (φ : ∀ i, V → X i) (inj : ∀ i, Function.Injective (φ i))
    (hp : ∀ j, 1 < (p j).parts.card) :
    Rectangular.Realizes (guard F φ) p ↔ Fintype.card V ≤ l := by
  obtain ⟨s⟩ := ‹Nonempty I›
  constructor
  · apply diagonal_partition_lower φ _ _ hp
    · intro v
      unfold guard
      rw [Finset.sum_eq_single v]
      · simp
      · exact fun u _ ne => ite_eq_right (fun e => ne (inj s (e s).symm))
      · simp
    · intro x i j diff
      refine Finset.sum_eq_zero fun v _ => ite_eq_right fun e => ?_
      exact diff ((inj i (e i)).trans (inj j (e j)).symm)
  · intro size
    let e := Fin.castLE size ∘ Fintype.equivFin V
    have he : Function.Injective e := (Fin.castLE_injective size).comp (Fintype.equivFin V).injective
    let u (v : V) (B : Finset I) (x : ∀ i, X i) : F :=
      if ∀ i ∈ B, x i = φ i v then 1 else 0
    refine ⟨Function.extend e u 0, ?_, fun x => ?_⟩
    · intro j B _ x y same
      by_cases hj : ∃ v, e v = j
      · obtain ⟨v, rfl⟩ := hj
        have iff : (∀ i ∈ B, x i = φ i v) ↔ ∀ i ∈ B, y i = φ i v :=
          forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]
        simp only [he.extend_apply, u, iff]
      · rw [Function.extend_apply' _ _ _ hj]
        rfl
    · unfold guard
      apply Fintype.sum_of_injective e he
      · intro j hj
        obtain ⟨B, ⟨hb, _⟩, _⟩ := (p j).unique s
        rw [Function.extend_apply' _ _ _ hj]
        exact Finset.prod_eq_zero hb rfl
      · intro v
        rw [he.extend_apply]
        by_cases good : ∀ i, x i = φ i v
        · rw [ite_eq_left good]
          exact (Finset.prod_eq_one fun B _ => ite_eq_left (fun i _ => good i)).symm
        · rw [ite_eq_right good]
          obtain ⟨i, hi⟩ := not_forall.mp good
          obtain ⟨B, ⟨hb, hiB⟩, _⟩ := (p (e v)).unique i
          exact (Finset.prod_eq_zero hb (ite_eq_right fun h => hi (h i hiB))).symm

/-- On every box feasibility counts precisely the surviving points. -/
theorem guard_keep_iff (φ : ∀ i, V → X i) (inj : ∀ i, Function.Injective (φ i))
    (hp : ∀ j, 1 < (p j).parts.card) (S : ∀ i, Finset (X i)) :
    Rectangular.Realizes (Rect.keep S (guard F φ)) p ↔
      Fintype.card {v // ∀ i, φ i v ∈ S i} ≤ l := by
  let W := {v // ∀ i, φ i v ∈ S i}
  let ψ (i : I) (v : W) := φ i v.val
  have eq : Rect.keep S (guard F φ) = guard F ψ := by
    funext x
    unfold Rect.keep guard
    split
    · rename_i hx
      symm
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro v hv
        exact ite_eq_right fun h => hv ⟨⟨v, fun i => by rw [← h i]; exact hx i⟩, rfl⟩
      · exact fun _ => rfl
    · rename_i hx
      symm
      refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
      intro h
      apply hx
      intro i
      rw [h i]
      exact v.property i
  rw [eq]
  exact guard_realizes_iff ψ (fun i => (inj i).comp Subtype.val_injective) hp

/-- At the one-list threshold all guard letters are forced. In particular
every axis filled by the guard must be retained in full. -/
theorem guard_forces (φ : ∀ i, V → X i) (inj : ∀ i, Function.Injective (φ i))
    (hp : ∀ j, 1 < (p j).parts.card) (size : Fintype.card V = l + 1)
    (S : ∀ i, Finset (X i))
    (back : Rectangular.Realizes (Rect.keep S (guard F φ)) p →
      Rectangular.Realizes (guard F φ) p) : ∀ i v, φ i v ∈ S i := by
  intro i v
  by_contra miss
  have lt : Fintype.card {v // ∀ i, φ i v ∈ S i} < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    intro onto
    obtain ⟨w, rfl⟩ := onto v
    exact miss (w.property i)
  have le := (guard_realizes_iff φ inj hp).mp
    (back ((guard_keep_iff φ inj hp S).mpr (by omega)))
  omega

/-- The same count is the exact rank on the box for every nonempty family of
allowed nontrivial partitions, in particular the family of all bipartitions. -/
theorem guard_rank [∀ i, Fintype (X i)] (φ : ∀ i, V → X i)
    (inj : ∀ i, Function.Injective (φ i)) {R : Set (Pattern I)} (hr : R.Nonempty)
    (hp : ∀ P ∈ R, 1 < P.parts.card) (S : ∀ i, Finset (X i)) :
    Rectangular.rank hr (Rect.keep S (guard F φ)) =
      Fintype.card {v // ∀ i, φ i v ∈ S i} := by
  apply le_antisymm
  · refine Rectangular.rank_le hr ⟨fun _ => hr.choose, fun _ => hr.choose_spec, ?_⟩
    exact (guard_keep_iff φ inj (p := fun _ => hr.choose)
      (fun _ => hp _ hr.choose_spec) S).mpr le_rfl
  · obtain ⟨q, ok, rep⟩ := Rectangular.ranked hr (Rect.keep S (guard F φ))
    exact (guard_keep_iff φ inj (fun j => hp (q j) (ok j)) S).mp rep

#check guard_rank
#print axioms guard_rank
#check guard_realizes_iff
#check guard_keep_iff
#check guard_forces
#print axioms guard_realizes_iff
#print axioms guard_keep_iff
#print axioms guard_forces
#check exists_killing_vector
#check diagonal_partition_lower
#print axioms exists_killing_vector
#print axioms diagonal_partition_lower
end SliceCore.Block.Joint
