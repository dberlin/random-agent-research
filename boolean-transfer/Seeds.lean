module
public import Polar

@[expose] public section
noncomputable section
namespace BooleanTransfer
open Finset Polynomial Module
open scoped Classical
variable {m D h : ℕ} {R J : Finset (Fin m)} {E : Type} [Field E] [CharP E 2] [Algebra Bit E]
variable (e : Encoding m D E)

/-- Small bias of a nonzero linearized polynomial with the two seed inputs. -/
theorem poly_bias (c : Fin m → E) (hc : ∃ i, c i ≠ 0) :
    (∑ s : Seed D, sign (pair e s.1 (∑ i, c i * e.coords.symm s.2 ^ (2^i.val)))) ≤
      ((2 : ℕ)^(D+m) : ℚ) := by
  let p : E[X] := ∑ i, monomial (2^i.val) (c i)
  have hp : p ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    have he : p.coeff (2^i.val) = c i := by
      unfold p; rw [finsetSum_coeff, sum_eq_single i]
      · simp
      · intro j _ hji
        have hn : (2:ℕ)^j.val ≠ 2^i.val := fun h => hji (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) h))
        simp [coeff_monomial, hn]
      · simp
    exact fun h => hi (by rw [← he, h, coeff_zero])
  have hd : p.natDegree ≤ 2^m :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by decide) i.isLt.le)
  let roots := univ.filter fun t : Cube D => p.eval (e.coords.symm t) = 0
  have hr : roots.card ≤ 2^m := by
    have sub : roots.image e.coords.symm ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (mem_filter.mp ht).2)
    rw [← card_image_of_injective roots e.coords.symm.injective]
    exact (card_le_card sub).trans (p.roots.toFinset_card_le.trans ((card_roots' p).trans hd))
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ = ∑ _ ∈ roots, ((2:ℕ)^D : ℚ) := by
      unfold roots; rw [sum_filter]
      apply sum_congr rfl; intro t _
      have ev : p.eval (e.coords.symm t) = ∑ i, c i * e.coords.symm t ^ (2^i.val) := by
        simp [p, eval_finsetSum, eval_monomial]
      dsimp only; rw [← ev]; split
      · rename_i h; simp [h, sign]
      · rename_i h; exact pair_sum e h
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, pow_add, mul_comm]; exact_mod_cast Nat.mul_le_mul_left (2^D) hr

def test (s : Seed D) (y : Cube m) (v : Fin h → Side R) (w : Fin h → Side J) : Bit :=
  ∑ k, tri e s (ext0 R (v k)) (ext0 J (w k)) y

/-- Looking at a column with nonzero weights recovers a nonzero combination
of the independent row probes. It has support disjoint from `y`. -/
theorem frame_bias {y : Cube m} (hy : y ≠ 0) (hz : ∀ i ∈ R ∪ J, y i = 0)
    (dis : Disjoint R J) {v : Fin h → Side R} (hv : LinearIndependent Bit v)
    {w : Fin h → Side J} (hw : w ≠ 0) :
    (∑ s : Seed D, sign (test e s y v w)) ≤ ((2 : ℕ)^(D+m) : ℚ) := by
  let c := fun i => ∑ k, coeff3 e (ext0 R (v k)) (ext0 J (w k)) y i
  have htest (s : Seed D) : test e s y v w =
      pair e s.1 (∑ i, c i * e.coords.symm s.2 ^ (2^i.val)) := by
    simp only [test, tri, c, sum_mul, ← map_sum]; congr 1; exact sum_comm
  simp_rw [htest]
  apply poly_bias
  obtain ⟨k,j,hkj⟩ : ∃ k, ∃ j : J, w k j ≠ 0 := by
    by_contra! h; exact hw (by ext k j; exact h k j)
  let u := ∑ l, w l j • v l
  have hu : u ≠ 0 := fun he => hkj ((Fintype.linearIndependent_iff.mp hv _ he) k)
  have hu' : ext0 R u ≠ 0 := fun he => hu (ext0_inj R (he.trans (map_zero _).symm))
  have hu'' : ext0 R u ≠ y := by
    intro he; apply hu; funext i
    simpa using (congrFun he i.val).trans (hz i.val (mem_union_left _ i.property))
  have hj : j.val ∉ R := fun h => disjoint_left.mp dis h j.property
  have ce : c j.val = cross (e.embed (ext0 R u)) (e.embed y) := by
    have hsum (s : Finset (Fin h)) :
        cross (e.embed (ext0 R (∑ l ∈ s, w l j • v l))) (e.embed y) =
        ∑ l ∈ s, cross (e.embed (ext0 R (v l))) (e.embed y) * algebraMap Bit E (w l j) := by
      induction s using Finset.induction_on with
      | empty => simp [cross]
      | @insert l s hl ih =>
        rw [sum_insert hl, sum_insert hl, map_add, map_add, cross_add, ih]
        rcases bitCases (w l j) with he | he <;> simp [he, cross]
    unfold c u; rw [hsum]
    simp [coeff3, hz _ (mem_union_right R j.property), hj]
  refine ⟨j.val, ?_⟩; rw [ce]
  exact cross_ne (fun h => hu' (e.inj (h.trans (map_zero _).symm)))
    (fun h => hy (e.inj (h.trans (map_zero _).symm))) (fun h => hu'' (e.inj h))

theorem zeros_count {S W : Type} [Fintype S] [Fintype W] [AddCommGroup W]
    (f : S → W → Bit) (add : ∀ s w z, f s (w+z) = f s w + f s z)
    (b : ℕ) (bias : ∀ w, w ≠ 0 → (∑ s, sign (f s w)) ≤ (b : ℚ)) :
    (univ.filter fun s => ∀ w, f s w = 0).card * Fintype.card W ≤
      Fintype.card S + Fintype.card W * b := by
  have count : (∑ s, ∑ w, sign (f s w)) =
      ((univ.filter fun s => ∀ w, f s w = 0).card : ℚ) * Fintype.card W := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    split
    · rename_i he; simp [he, sign]
    · rename_i he; push Not at he; obtain ⟨z,hz⟩ := he
      apply cancel_sum (f s) z; intro w; rw [add, (bitCases _).resolve_left hz]
  have bound : (∑ s, ∑ w, sign (f s w)) ≤ (Fintype.card S : ℚ) + Fintype.card W * b := by
    rw [sum_comm]
    calc
      _ ≤ ∑ w : W, ((if w = 0 then (Fintype.card S : ℚ) else 0) + b) := by
        refine sum_le_sum fun w _ => ?_
        split
        · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
          simpa using (sum_le_sum (s := (univ : Finset S)) (f := fun s => sign (f s w))
            (g := fun _ => (1 : ℚ)) fun s _ => by unfold sign; split <;> norm_num)
        · rename_i hw; simpa using bias w hw
      _ = _ := by simp [sum_add_distrib]
  rw [count] at bound; exact_mod_cast bound

@[simp] theorem card_seed (D : ℕ) : Fintype.card (Seed D) = 2^(D+D) := by
  rw [Fintype.card_prod, card_cube, pow_add]

theorem fixed_frame {y : Cube m} (hy : y ≠ 0) (hz : ∀ i ∈ R ∪ J, y i = 0)
    (dis : Disjoint R J) {v : Fin h → Side R} (hv : LinearIndependent Bit v)
    (hm : 1 ≤ m) (hd : 11*m ≤ D) (hj : 7*m ≤ J.card*h) :
    (univ.filter fun s => ∀ w : Fin h → Side J, test e s y v w = 0).card * 2^(6*m) ≤
      Fintype.card (Seed D) := by
  have H := zeros_count (W := Fin h → Side J) (fun s w => test e s y v w)
    (by intro s w z; unfold test; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
        rw [Pi.add_apply, map_add, tri_symm, tri_add, tri_symm, tri_symm e s (ext0 J (z i))])
    (2^(D+m)) (fun _ hw => by simpa only [Nat.cast_pow] using frame_bias e hy hz dis hv hw)
  rw [Fintype.card_fun, Fintype.card_fin, card_side, ← pow_mul, card_seed] at H
  rw [card_seed]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(J.card*h) by positivity)
  rw [mul_right_comm _ (2^(6*m))]
  refine (Nat.mul_le_mul_right _ H).trans ?_
  rw [add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have step (u : ℕ) (hu : u+1 ≤ D+D + J.card*h) :
      2^u + 2^u ≤ (2:ℕ)^(D+D + J.card*h) := by
    rw [← mul_two, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) hu
  exact (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))).trans (step _ (by omega))

#print axioms frame_bias
#print axioms fixed_frame
end BooleanTransfer
