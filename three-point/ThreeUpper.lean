module
public import ThreeModel

@[expose] public section
namespace ThreePoint
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {x y z : Point I} {S : Finset I} {i j k : I}

-- A circuit on the original input wires, testing only the coordinates in S.
private def upperOn (S : Finset I) (u x : Point I) : Prop := ∀ i ∈ S, u i = x i

private def upperMask (x y z : Point I) (S : Finset I) : Wire I := fun u =>
  decide (upperOn S u x ∨ upperOn S u y ∨ upperOn S u z)

private def upperVar (x y z : Point I) (i : I) : Prop := ¬ (x i = y i ∧ y i = z i)

private def upperBuilt (x y z : Point I) (S : Finset I) (extra : ℕ) : Prop :=
  ∃ L : List (Gate I), Program L ∧ Avail L (upperMask x y z S) ∧
    L.length + 3 ≤ S.card + (S.filter (upperVar x y z)).card + extra

private theorem upperInput (L : List (Gate I)) (i : I) : Avail L (input i) :=
  .inr (.inl ⟨i, Signed.refl _⟩)

private theorem upperHead (L : List (Gate I)) (g : Gate I) : Avail (g :: L) g.val :=
  .inr (.inr ⟨g, List.mem_cons_self, Signed.refl _⟩)

-- The extra coordinate is tested against a prediction from the retained ones.
private theorem upperInsert (p : Wire I)
    (hx : ∀ u, upperOn S u x → p u = x i) (hy : ∀ u, upperOn S u y → p u = y i)
    (hz : ∀ u, upperOn S u z → p u = z i) :
    upperMask x y z (insert i S) =
      fun u => upperMask x y z S u && decide (u i = p u) := by
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [upperMask, decide_eq_true_eq, Bool.and_eq_true]
  have step (q : Point I) (h : ∀ v, upperOn S v q → p v = q i) :
      upperOn (insert i S) u q ↔ upperOn S u q ∧ u i = p u := by
    rw [upperOn, forall_mem_insert]
    exact ⟨fun ⟨e, m⟩ => ⟨m, e.trans (h u m).symm⟩,
      fun ⟨m, e⟩ => ⟨e.trans (h u m), m⟩⟩
  rw [step x hx, step y hy, step z hz]
  tauto

private def upperPredict (x y z : Point I) (S : Finset I) : Prop :=
  ∀ i, upperVar x y z i → ∃ j ∈ S, ∃ f : Bool → Bool,
    f (x j) = x i ∧ f (y j) = y i ∧ f (z j) = z i

private theorem upperAdd {extra : ℕ} (h : upperBuilt x y z S extra)
    (pred : upperPredict x y z S) (hi : i ∉ S) : upperBuilt x y z (insert i S) extra := by
  obtain ⟨L, prog, out, size⟩ := h
  by_cases hv : upperVar x y z i
  · obtain ⟨j, hj, f, fx, fy, fz⟩ := pred i hv
    let cmp : Gate I := ⟨input i, input j, fun a b => decide (a = f b)⟩
    let g : Gate I := ⟨upperMask x y z S, cmp.val, (· && ·)⟩
    have prog' : Program (cmp :: L) := .cons prog (upperInput L i) (upperInput L j)
    have old : Avail (cmp :: L) (upperMask x y z S) := by
      rcases out with c | v | ⟨a, ha, sa⟩
      · exact .inl c
      · exact .inr (.inl v)
      · exact .inr (.inr ⟨a, List.mem_cons_of_mem _ ha, sa⟩)
    refine ⟨g :: cmp :: L, .cons prog' old (upperHead L cmp), ?_, ?_⟩
    · rw [upperInsert (fun u => f (u j)) (fun u hu => (congrArg f (hu j hj)).trans fx)
        (fun u hu => (congrArg f (hu j hj)).trans fy)
        (fun u hu => (congrArg f (hu j hj)).trans fz)]
      exact upperHead _ g
    · have hn : i ∉ S.filter (upperVar x y z) := fun h => hi (mem_filter.mp h).1
      rw [card_insert_of_notMem hi, filter_insert, ite_eq_left hv, card_insert_of_notMem hn]
      simp only [List.length_cons]
      omega
  · obtain ⟨e, d⟩ := not_not.mp hv
    let g : Gate I := ⟨upperMask x y z S, input i, fun a b => a && decide (b = x i)⟩
    refine ⟨g :: L, .cons prog out (upperInput L i), ?_, ?_⟩
    · rw [upperInsert (fun _ => x i) (fun _ _ => rfl) (fun _ _ => e) (fun _ _ => e.trans d)]
      exact upperHead _ g
    · rw [card_insert_of_notMem hi, filter_insert, ite_eq_right hv, List.length_cons]
      omega

private theorem upperFinish [Fintype I] {extra : ℕ} (base : upperBuilt x y z S extra)
    (pred : upperPredict x y z S) :
    Fits (triple x y z) (Fintype.card I + spanSize x y z - 3 + extra) := by
  have extend (T : Finset I) (h : S ⊆ T) : upperBuilt x y z T extra := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases ht : T ⊆ S
      · rwa [Subset.antisymm ht h]
      obtain ⟨i, hi, hn⟩ := not_subset.mp ht
      have hs := subset_erase.mpr ⟨h, hn⟩
      have hp : upperPredict x y z (T.erase i) := by
        intro a ha
        obtain ⟨b, hb, f, hf⟩ := pred a ha
        exact ⟨b, hs hb, f, hf⟩
      have built := ih _ (erase_ssubset hi) hs
      simpa only [insert_erase hi] using upperAdd built hp (notMem_erase i T)
  obtain ⟨L, prog, out, size⟩ := extend univ (subset_univ _)
  have eq : upperMask x y z univ = triple x y z := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp [upperMask, upperOn, triple, funext_iff]
  refine ⟨L, prog, eq ▸ out, ?_⟩
  have span : (univ.filter (upperVar x y z)).card = spanSize x y z := by
    apply congrArg Finset.card
    ext a
    simp [upperVar]
  rw [card_univ, span] at size
  omega

private def upperLit (i : I) (b : Bool) : Wire I := fun u => decide (u i = b)

private theorem upperLiteral (L : List (Gate I)) (i : I) (b : Bool) : Avail L (upperLit i b) := by
  refine .inr (.inl ⟨i, !b, fun u => ?_⟩)
  unfold upperLit input
  cases u i <;> cases b <;> rfl

private theorem upperPairBits (a b : Bool) :
    (!(a && b)) = true ↔ (a = true ∧ ¬ b = true) ∨ (¬ a = true ∧ b = true) ∨
      (¬ a = true ∧ ¬ b = true) := by
  cases a <;> cases b <;> decide

private theorem upperStarBits (a b c : Bool) :
    (((a ^^ b) ^^ c) && !(a && b)) = true ↔
      (a = true ∧ ¬ b = true ∧ ¬ c = true) ∨ (¬ a = true ∧ b = true ∧ ¬ c = true) ∨
      (¬ a = true ∧ ¬ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem upperSeparate (hi : Branch x y z i) (hj : Branch y z x j) : i ≠ j := by
  rintro rfl
  exact hj.1 hi.2

private theorem upperPair (hi : Branch x y z i) (hj : Branch y z x j) :
    upperBuilt x y z {i, j} 0 := by
  let g : Gate I := ⟨upperLit i (x i), upperLit j (y j), fun a b => !(a && b)⟩
  refine ⟨[g], .cons .nil (upperLiteral _ _ _) (upperLiteral _ _ _), ?_, ?_⟩
  · have eq : upperMask x y z {i, j} = g.val := by
      funext u
      apply Bool.eq_iff_iff.mpr
      simp only [upperMask, upperOn, forall_mem_insert, mem_singleton, forall_eq,
        g, Gate.val, upperPairBits, upperLit, decide_eq_true_eq]
      rw [← hi.2, ← hj.2, Bool.eq_not_of_ne hi.1.symm, Bool.eq_not_of_ne hj.1.symm]
      simp only [Bool.eq_not_iff]
    rw [eq]
    exact upperHead [] g
  · have vi : upperVar x y z i := fun h => hi.1 h.1
    have vj : upperVar x y z j := fun h => hj.1 h.2
    simp [filter_insert, filter_singleton, vi, vj, upperSeparate hi hj]

-- Odd parity accepts the three singletons and 111; the second test removes 111.
private theorem upperStar (hi : Branch x y z i) (hj : Branch y z x j) (hk : Branch z x y k) :
    upperBuilt x y z {i, j, k} 1 := by
  let a := upperLit i (x i)
  let b := upperLit j (y j)
  let c := upperLit k (z k)
  let ab : Gate I := ⟨a, b, (· ^^ ·)⟩
  let odd : Gate I := ⟨ab.val, c, (· ^^ ·)⟩
  let both : Gate I := ⟨a, b, (· && ·)⟩
  let g : Gate I := ⟨odd.val, both.val, fun s t => s && !t⟩
  have p : Program [ab] := .cons .nil (upperLiteral _ _ _) (upperLiteral _ _ _)
  have q : Program [odd, ab] := .cons p (upperHead [] ab) (upperLiteral _ _ _)
  have r : Program [both, odd, ab] := .cons q (upperLiteral _ _ _) (upperLiteral _ _ _)
  have old : Avail [both, odd, ab] odd.val :=
    .inr (.inr ⟨odd, by simp, Signed.refl _⟩)
  refine ⟨[g, both, odd, ab], .cons r old (upperHead _ both), ?_, ?_⟩
  · have eq : upperMask x y z {i, j, k} = g.val := by
      funext u
      apply Bool.eq_iff_iff.mpr
      simp only [upperMask, upperOn, forall_mem_insert, mem_singleton, forall_eq, g, Gate.val,
        odd, both, ab, upperStarBits, a, b, c, upperLit, decide_eq_true_eq]
      rw [← hi.2, ← hj.2, ← hk.2, Bool.eq_not_of_ne hi.1.symm, Bool.eq_not_of_ne hj.1.symm,
        Bool.eq_not_of_ne hk.1.symm]
      simp only [Bool.eq_not_iff]
    rw [eq]
    exact upperHead _ g
  · have vi : upperVar x y z i := fun h => hi.1 h.1
    have vj : upperVar x y z j := fun h => hj.1 h.2
    have vk : upperVar x y z k := fun h => hk.1 (h.1.trans h.2).symm
    simp [filter_insert, filter_singleton, vi, vj, vk, upperSeparate hi hj, upperSeparate hj hk,
      (upperSeparate hk hi).symm]

private theorem upperBranch (hi : Branch x y z i) (hj : Branch x y z j) :
    ∃ f : Bool → Bool, f (x j) = x i ∧ f (y j) = y i ∧ f (z j) = z i := by
  refine ⟨fun b => if b = x j then x i else y i, ?_⟩
  simp [← hj.2, hj.1.symm, hi.2]

private theorem upperCases (a b c : Bool) (h : ¬ (a = b ∧ b = c)) :
    (a ≠ b ∧ b = c) ∨ (b ≠ c ∧ c = a) ∨ (c ≠ a ∧ a = b) := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem upperOrdered [Fintype I] (hi : Branch x y z i) (hj : Branch y z x j) :
    Fits (triple x y z) (price x y z) := by
  have hp (T : Finset I) (hti : i ∈ T) (htj : j ∈ T)
      (htk : ∀ a, Branch z x y a → ∃ k ∈ T, Branch z x y k) : upperPredict x y z T := by
    intro a ha
    rcases upperCases _ _ _ ha with h | h | h
    · exact ⟨i, hti, upperBranch h hi⟩
    · obtain ⟨f, fy, fz, fx⟩ := upperBranch h hj
      exact ⟨j, htj, f, fx, fy, fz⟩
    · obtain ⟨k, hk, bk⟩ := htk a h
      obtain ⟨f, fz, fx, fy⟩ := upperBranch h bk
      exact ⟨k, hk, f, fx, fy, fz⟩
  unfold price
  by_cases hz : ∃ k, Branch z x y k
  · rw [ite_eq_left (show Star x y z from ⟨⟨i, hi⟩, ⟨j, hj⟩, hz⟩)]
    obtain ⟨k, hk⟩ := hz
    exact upperFinish (upperStar hi hj hk) (hp _ (by simp) (by simp) (fun _ _ => ⟨k, by simp, hk⟩))
  · rw [ite_eq_right (show ¬ Star x y z from fun h => hz h.2.2)]
    exact upperFinish (upperPair hi hj) (hp _ (by simp) (by simp) (fun a h => (hz ⟨a, h⟩).elim))

private theorem upperRotate [Fintype I] (h : Fits (triple y z x) (price y z x)) :
    Fits (triple x y z) (price x y z) := by
  have te : triple x y z = triple y z x := by
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [triple, decide_eq_true_eq]
    tauto
  have se : spanSize x y z = spanSize y z x := by
    apply congrArg Finset.card
    ext a
    simp only [mem_filter, mem_univ, true_and]
    exact not_congr ⟨fun ⟨p, q⟩ => ⟨q, (p.trans q).symm⟩, fun ⟨p, q⟩ => ⟨(p.trans q).symm, p⟩⟩
  have st : Star x y z = Star y z x := by unfold Star; apply propext; tauto
  simpa only [te, price, se, st] using h

private theorem upperDifference (x y z : Point I) (h : x ≠ y) :
    (∃ i, Branch x y z i) ∨ (∃ j, Branch y z x j) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  rcases upperCases (x a) (y a) (z a) (fun e => ha e.1) with h | h | h
  · exact .inl ⟨a, h⟩
  · exact .inr ⟨a, h⟩
  · exact (ha h.2).elim

/-- The three-point price is attained by a straight-line program. -/
theorem upper [Fintype I] (x y z : Point I) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    Fits (triple x y z) (price x y z) := by
  rcases upperDifference x y z hxy with ⟨i, hi⟩ | ⟨j, hj⟩
  · rcases upperDifference y z x hyz with ⟨j, hj⟩ | ⟨k, hk⟩
    · exact upperOrdered hi hj
    · exact upperRotate (upperRotate (upperOrdered hk hi))
  · rcases upperDifference z x y hzx with ⟨k, hk⟩ | ⟨i, hi⟩
    · exact upperRotate (upperOrdered hj hk)
    · exact upperOrdered hi hj

#check upper
#print axioms upper
end
end ThreePoint
