module

public import AffineCut

/-! # Greedy packing of intervals of cuts (pure combinatorics)

A deterministic greedy on a list of checks, each occupying an interval `Icc (lft a) (r a)` of
cuts.  Processed in list order, a check is kept iff every cut it occupies still has spare
capacity.  For a list sorted by right endpoints the kept set carries a `CutCertificate`, hence
the number of rejections is the cut price.  The decision for a check depends only on earlier
checks (`greedyKeep_append`, `greedyKeep_map`). -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace AffineMemory

open Finset

section Greedy

variable {α : Type*}

/-- Greedy with residual capacities: keep `a` iff every cut in `F a` has positive residual
capacity, and then decrease those capacities by one. -/
def greedyKeep (F : α → Finset ℕ) : List α → (ℕ → ℕ) → List α
  | [], _ => []
  | a :: l, w =>
    if ∃ x ∈ F a, w x = 0 then greedyKeep F l w
    else a :: greedyKeep F l (fun x => if x ∈ F a then w x - 1 else w x)

theorem greedyKeep_sublist (F : α → Finset ℕ) (l : List α) (w : ℕ → ℕ) :
    (greedyKeep F l w).Sublist l := by
  induction l generalizing w with
  | nil => simp [greedyKeep]
  | cons a l ih =>
    unfold greedyKeep
    split
    · exact (ih w).trans (List.sublist_cons_self a l)
    · exact (ih _).cons_cons a

theorem greedyKeep_append (F : α → Finset ℕ) (l₁ l₂ : List α) (w : ℕ → ℕ) :
    ∃ w', greedyKeep F (l₁ ++ l₂) w = greedyKeep F l₁ w ++ greedyKeep F l₂ w' := by
  induction l₁ generalizing w with
  | nil => exact ⟨w, by simp [greedyKeep]⟩
  | cons a l ih =>
    by_cases h : ∃ x ∈ F a, w x = 0
    · obtain ⟨w', hw'⟩ := ih w
      refine ⟨w', ?_⟩
      simp only [List.cons_append, greedyKeep, h, ite_true]
      exact hw'
    · obtain ⟨w', hw'⟩ := ih (fun x => if x ∈ F a then w x - 1 else w x)
      refine ⟨w', ?_⟩
      simp only [List.cons_append, greedyKeep, h, ite_false]
      rw [hw']

theorem greedyKeep_map {α' : Type*} (F : α → Finset ℕ) (g : α' → α) (l : List α')
    (w : ℕ → ℕ) :
    greedyKeep F (l.map g) w = (greedyKeep (fun a => F (g a)) l w).map g := by
  induction l generalizing w with
  | nil => simp [greedyKeep]
  | cons a l ih =>
    by_cases h : ∃ x ∈ F (g a), w x = 0
    · simp only [List.map_cons, greedyKeep, h, ite_true]
      exact ih w
    · simp only [List.map_cons, greedyKeep, h, ite_false]
      rw [ih]

/-- When the earliest-ending interval is kept, prune all but the rightmost selected cut
inside it. -/
private theorem prune' (lft r : α → ℕ) (a : α) (J : Finset ℕ) :
    ∃ K ⊆ J,
      (∀ x ∈ K ∩ Icc (lft a) (r a), ∀ y ∈ K ∩ Icc (lft a) (r a), x = y) ∧
      ∀ b, r a ≤ r b → (J ∩ Icc (lft b) (r b)).Nonempty →
        (K ∩ Icc (lft b) (r b)).Nonempty := by
  let D := J ∩ Icc (lft a) (r a)
  by_cases hd : D.Nonempty
  · let z := D.max' hd
    have hz : z ∈ D := max'_mem D hd
    obtain ⟨hj, hi⟩ := mem_inter.mp hz
    obtain ⟨_, hr⟩ := mem_Icc.mp hi
    let K := J.filter fun x => x ∈ Icc (lft a) (r a) → x = z
    refine ⟨K, filter_subset _ _, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨hk, ha⟩ := mem_inter.mp hx
      obtain ⟨hk', ha'⟩ := mem_inter.mp hy
      exact ((mem_filter.mp hk).2 ha).trans ((mem_filter.mp hk').2 ha').symm
    · rintro b hab ⟨x, hx⟩
      obtain ⟨hxj, hxb⟩ := mem_inter.mp hx
      by_cases hxa : x ∈ Icc (lft a) (r a)
      · have hxz : x ≤ z := le_max' D x (mem_inter.mpr ⟨hxj, hxa⟩)
        exact ⟨z, mem_inter.mpr ⟨mem_filter.mpr ⟨hj, fun _ => rfl⟩,
          mem_Icc.mpr ⟨(mem_Icc.mp hxb).1.trans hxz, hr.trans hab⟩⟩⟩
      · exact ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨hxj, fun h => (hxa h).elim⟩, hxb⟩⟩
  · refine ⟨J, Subset.rfl, ?_, fun _ _ h => h⟩
    exact fun x hx => (hd ⟨x, hx⟩).elim

variable [DecidableEq α]

/-- The deterministic greedy on a list sorted by right endpoints carries a cut certificate. -/
theorem greedy_certificate (lft r : α → ℕ) (l : List α) (hn : l.Nodup)
    (hs : l.Pairwise fun a b => r a ≤ r b) (w : ℕ → ℕ) :
    ∃ J : Finset ℕ, CutCertificate (fun a => Icc (lft a) (r a)) w l.toFinset
      (greedyKeep (fun a => Icc (lft a) (r a)) l w).toFinset
      (l.toFinset.biUnion fun a => Icc (lft a) (r a)) J := by
  induction l generalizing w with
  | nil =>
    exact ⟨∅, Subset.rfl, by simp [Feasible, load, greedyKeep], empty_subset _,
      by simp, by simp, by simp [greedyKeep]⟩
  | cons a l ih =>
    set F : α → Finset ℕ := fun a => Icc (lft a) (r a) with hF
    have hn' := (List.nodup_cons.mp hn).2
    have hal : a ∉ l := (List.nodup_cons.mp hn).1
    have hs' := (List.pairwise_cons.mp hs).2
    have hmin : ∀ b ∈ l, r a ≤ r b := (List.pairwise_cons.mp hs).1
    have hsubC : (l.toFinset.biUnion F) ⊆ ((a :: l).toFinset.biUnion F) :=
      biUnion_subset_biUnion_of_subset_left _ (by simp)
    by_cases h : ∃ x ∈ F a, w x = 0
    · have hg : greedyKeep F (a :: l) w = greedyKeep F l w := by
        simp only [greedyKeep, h, ite_true]
      rw [hg]
      obtain ⟨x, hx, hw⟩ := h
      obtain ⟨J, cert⟩ := ih hn' hs' w
      set A := (greedyKeep F l w).toFinset
      have hz : load F A x = 0 := Nat.eq_zero_of_le_zero ((cert.feasible x).trans_eq hw)
      refine ⟨insert x J, cert.accepted.trans (by simp), cert.feasible,
        insert_subset ?_ (cert.selected.trans hsubC), ?_, ?_, ?_⟩
      · exact mem_biUnion.mpr ⟨a, by simp, hx⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hz.trans hw.symm
        · exact cert.tight y hy
      · intro b hb hnb
        by_cases he : b = a
        · subst b
          exact ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hx⟩⟩
        · have hbl : b ∈ l.toFinset := by
            simp only [List.toFinset_cons, mem_insert] at hb
            exact hb.resolve_left he
          obtain ⟨y, hy⟩ := cert.cover b hbl hnb
          exact ⟨y, inter_subset_inter_right (subset_insert _ _) hy⟩
      · intro b hb
        have hnx : x ∉ F b := by
          intro hm
          have hp : 0 < load F A x := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hm⟩⟩
          omega
        have sub : insert x J ∩ F b ⊆ J ∩ F b := by
          intro y hy
          obtain ⟨hyj, hyb⟩ := mem_inter.mp hy
          exact mem_inter.mpr ⟨(mem_insert.mp hyj).resolve_left (fun e => hnx (e ▸ hyb)), hyb⟩
        exact fun y hy z hz' => cert.unique b hb y (sub hy) z (sub hz')
    · set v : ℕ → ℕ := fun x => if x ∈ F a then w x - 1 else w x with hv
      have hg : greedyKeep F (a :: l) w = a :: greedyKeep F l v := by
        simp only [greedyKeep, h, ite_false, hv]
      rw [hg]
      obtain ⟨J, cert⟩ := ih hn' hs' v
      set A := (greedyKeep F l v).toFinset
      obtain ⟨K, hK, hu, hc⟩ := prune' lft r a J
      have hna : a ∉ A := fun hm => hal (List.mem_toFinset.mp (cert.accepted hm))
      have inc (x : ℕ) : load F (insert a A) x = load F A x + (if x ∈ F a then 1 else 0) := by
        by_cases hx : x ∈ F a <;> simp [load, filter_insert, hx, hna]
      have restore (x : ℕ) : v x + (if x ∈ F a then 1 else 0) = w x := by
        by_cases hx : x ∈ F a
        · have hn0 : w x ≠ 0 := fun he => h ⟨x, hx, he⟩
          simp only [hv, hx, ↓reduceIte]
          omega
        · simp [hv, hx]
      have hA : (a :: greedyKeep F l v).toFinset = insert a A := by simp [A]
      rw [hA]
      refine ⟨K, insert_subset (by simp) (cert.accepted.trans (by simp)),
        ?_, hK.trans (cert.selected.trans hsubC), ?_, ?_, ?_⟩
      · intro x
        exact (inc x).trans_le ((Nat.add_le_add_right (cert.feasible x) _).trans_eq (restore x))
      · intro x hx
        exact (inc x).trans ((congrArg (· + _) (cert.tight x (hK hx))).trans (restore x))
      · intro b hb hnb
        simp only [mem_insert, not_or] at hnb
        have hbl : b ∈ l := by
          simp only [List.toFinset_cons, mem_insert, List.mem_toFinset] at hb
          exact hb.resolve_left hnb.1
        exact hc b (hmin b hbl) (cert.cover b (List.mem_toFinset.mpr hbl) hnb.2)
      · intro b hb
        rcases mem_insert.mp hb with rfl | hb
        · exact hu
        · have sub : K ∩ F b ⊆ J ∩ F b := inter_subset_inter_right hK
          exact fun x hx y hy => cert.unique b hb x (sub hx) y (sub hy)

/-- Weak duality in integer form. -/
theorem hits_sub_le {I : α → Finset ℕ} {w : ℕ → ℕ} {S A : Finset α} (h : A ⊆ S)
    (hf : Feasible I w A) (J : Finset ℕ) :
    (hits I S J : ℤ) - ∑ x ∈ J, (w x : ℤ) ≤ ((S \ A).card : ℤ) := by
  have h1 := cutPrice_le h hf J
  have h2 : hits I S J - ∑ x ∈ J, w x ≤ cutPrice I w S J :=
    Finset.le_sup (f := fun K => hits I S K - ∑ x ∈ K, w x) (mem_powerset.mpr Subset.rfl)
  have h3 : (∑ x ∈ J, (w x : ℤ)) = ((∑ x ∈ J, w x : ℕ) : ℤ) := by push_cast; rfl
  rw [h3]
  omega

end Greedy

end AffineMemory
