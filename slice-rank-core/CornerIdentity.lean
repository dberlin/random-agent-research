import CornerGroups
import CornerGrowth

noncomputable section
namespace SliceCore.Corner
open Classical Module Submodule Filter MvPolynomial

variable {K E T J : Type} [Field K] [CommRing E] [Algebra K E] {n : ℕ}

private theorem product_in (L : Submodule K E) (s : Finset (Fin n)) (a : Fin n → E)
    (ha : ∀ i, a i ∈ L) : ∏ i ∈ s, a i ∈ L ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Submodule.mem_one]; exact ⟨1,map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact mul_mem_mul (ha i) ih

private theorem error_in (A L : Submodule K E) (s : Finset (Fin n)) (a b : Fin n → E)
    (ha : ∀ i, a i ∈ L) (hb : ∀ i, b i ∈ L) (hd : ∀ i, a i - b i ∈ A) :
    (∏ i ∈ s, a i) - ∏ i ∈ s, b i ∈ A * L ^ (s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel,show a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
      (a i - b i) * (∏ j ∈ s, a j) + b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) by ring]
    refine add_mem (mul_mem_mul (hd i) (product_in L s a ha)) ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have h := mul_mem_mul (hb i) ih
    rw [mul_left_comm,← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr hs)] at h
    exact h

private theorem local_product (A L : Submodule K E) (sub : A ≤ L)
    (B : Matrix (Fin n) (Fin n) K) (hu : IsUnit B.det) (x : Fin n → E) (hx : ∀ i, x i ∈ L)
    (C : Matrix (Fin n) (Fin n) E) (hd : ∀ i j, x j * algebraMap K E (B i j) - C i j ∈ A)
    (hc : C.det = 0) : ∏ i, x i ∈ A * L^(n-1) := by
  have hm (i j) : x j * algebraMap K E (B i j) ∈ L := by
    rw [mul_comm,← Algebra.smul_def]; exact L.smul_mem _ (hx j)
  have hC (i j) : C i j ∈ L := by simpa using L.sub_mem (hm i j) (sub (hd i j))
  have h : (∏ i, x i) * algebraMap K E B.det ∈ A * L^(n-1) := by
    rw [RingHom.map_det,← Matrix.det_mul_row, ← sub_zero (Matrix.det _), ← hc, Matrix.det_apply,
      Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [← smul_sub,Units.smul_def]
    apply Submodule.smul_of_tower_mem
    simpa only [Matrix.of_apply,Fintype.card_fin,Finset.card_univ] using
      error_in A L Finset.univ (fun i => x i * (algebraMap K E).mapMatrix B (σ i) i) (fun i => C (σ i) i)
        (fun i => hm _ i) (fun i => hC _ i) (fun i => hd _ i)
  have h' := (A * L^(n-1)).smul_mem B.det⁻¹ h
  rw [Algebra.smul_def,mul_left_comm,← map_mul,inv_mul_cancel₀ hu.ne_zero,map_one,mul_one] at h'
  exact h'

/-- Expand one factor at a time in the corresponding group's generators.
A local factor immediately pays for the whole product. -/
private theorem groups_span (A L : Submodule K E) (w : T → E) (G : Fin n → Finset T)
    (decomp : ∀ i, A ⊔ span K (w '' (G i : Set T)) = L)
    (hit : ∀ a : Fin n → T, (∀ i, a i ∈ G i) → ∏ i, w (a i) ∈ A * L^(n-1)) :
    L^n ≤ A * L^(n-1) := by
  have step (k r : ℕ) (eq : k+r=n) (g : Fin k → Finset T)
      (hg : ∀ i, A ⊔ span K (w '' (g i : Set T)) = L) (p : E) (hp : p ∈ L^r)
      (h : ∀ a : Fin k → T, (∀ i, a i ∈ g i) → p * ∏ i, w (a i) ∈ A * L^(n-1))
      (y : E) (hy : y ∈ L^k) : p*y ∈ A * L^(n-1) := by
    induction k generalizing r p y with
    | zero =>
      rw [pow_zero,Submodule.mem_one] at hy
      obtain ⟨c,rfl⟩ := hy
      rw [mul_comm p,← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (by simpa using h Fin.elim0 fun i => i.elim0)
    | succ k ih =>
      rw [pow_succ'] at hy
      refine Submodule.mul_induction_on hy ?_ (fun x z hx hz => by rw [mul_add]; exact add_mem hx hz)
      intro x hx z hz
      rw [← hg 0] at hx
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
      rw [add_mul,mul_add]
      apply add_mem
      · rw [mul_left_comm]
        have h' := mul_mem_mul hp hz
        rw [← pow_add,show r+k=n-1 by omega] at h'
        exact mul_mem_mul hb h'
      clear hx
      induction hc using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t,ht,rfl⟩ := hx
        have hw : w t ∈ L := by rw [← hg 0]; exact mem_sup_right (subset_span ⟨t,ht,rfl⟩)
        rw [← mul_assoc]
        refine ih (r+1) (by omega) (fun i => g i.succ) (fun i => hg i.succ) (p*w t)
          (by rw [pow_succ]; exact mul_mem_mul hp hw) ?_ z hz
        intro a ha
        have he := h (Fin.cons t a) (by
          intro i
          cases i using Fin.cases with
          | zero => exact ht
          | succ i => simpa using ha i)
        rw [Fin.prod_univ_succ] at he
        simpa [mul_assoc] using he
      | zero => simp
      | add x y _ _ ix iy => rw [add_mul,mul_add]; exact add_mem ix iy
      | smul c x _ ix => rw [smul_mul_assoc,mul_smul_comm]; exact Submodule.smul_mem _ c ix
  intro y hy
  simpa using step n 0 (by omega) G decomp 1 (by simp [Submodule.mem_one]; exact ⟨1,map_one _⟩)
    (fun a ha => by simpa using hit a ha) y hy

/-- The original homogeneous proof: singularity forces the exact product
identity for the stabilized span, contradicting the two growth estimates. -/
theorem homogeneous_minor [Fintype J] (hn : 0 < n) (f : Filter T) [f.NeBot]
    (v : T → Fin n → K) (hav : Avoids f v) (x : J → E) (w : T → E)
    [FiniteDimensional K (span K (Set.range w))]
    (ind : ∀ t, AlgebraicIndependent K (fun i : Option J => i.elim (w t) x))
    (C : T → Fin n → E) (loc : ∀ t i, w t * algebraMap K E (v t i) - C t i ∈ span K (Set.range x)) :
    ∃ a : Fin n → T, LinearIndependent K (v ∘ a) ∧ (Matrix.of fun i j => C (a j) i).det ≠ 0 := by
  obtain ⟨s,hs,stable⟩ := stable_span (K := K) f w
  obtain ⟨t,ht⟩ := Filter.nonempty_of_mem hs
  obtain ⟨G,hG,hi⟩ := finite_groups f v hav w s stable n le_rfl
  let A := span K (Set.range x)
  let L := A ⊔ span K (w '' s)
  let := Submodule.finiteDimensional_of_le (span_mono (R := K) (Set.image_subset_range w s))
  let : FiniteDimensional K L := Module.Finite.of_fg
    ((fg_span (Set.finite_range x)).sup (Module.Finite.iff_fg.mp inferInstance))
  have sub : A ≤ L := le_sup_left
  have hw (u) (hu : u ∈ s) : w u ∈ L := mem_sup_right (subset_span ⟨u,hu,rfl⟩)
  by_contra! h
  have identity : L^n = A * L^(n-1) := by
    apply le_antisymm
    · refine groups_span A L w G (fun i => by rw [(hG i).2]) ?_
      intro a ha
      let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => v (a j) i
      have hu : IsUnit B.det := (B.isUnit_iff_isUnit_det).mp
        ((Matrix.linearIndependent_col_iff_isUnit (A := B)).mp (hi a ha))
      exact local_product A L sub B hu (w ∘ a) (fun i => hw _ ((hG i).1 (ha i)))
        _ (fun i j => loc (a j) i) (h a (hi a ha))
    · exact (mul_le_mul' sub le_rfl).trans (by rw [← pow_succ', Nat.sub_add_cancel hn])
  apply power_gap L x _ (ind t) (by
    rintro (_|i)
    · exact hw t ht
    exact sub (subset_span ⟨i,rfl⟩)) (n-1)
  rw [Nat.sub_add_cancel hn]; exact identity.le

/-- Apply the homogeneous argument directly to a polynomial test family. -/
theorem homogeneous_test {W P : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Fintype J] [Infinite K] (hn : 0 < n) (f : Filter T) [f.NeBot] (v : T → Fin n → K)
    (hav : Avoids f v) (test : W →ₗ[K] MvPolynomial P K) (S : J → W) (w : T → W)
    (dense : ∀ t, DenseExtra test S (w t)) (C : T → Fin n → W)
    (loc : ∀ t i, v t i • w t - C t i ∈ span K (Set.range S)) :
    ∃ (a : Fin n → T) (z : P → K), LinearIndependent K (v ∘ a) ∧
      (Matrix.of fun i j => eval z (test (C (a j) i))).rank = n := by
  have sub : span K (Set.range (test ∘ w)) ≤ LinearMap.range test :=
    span_le.mpr (by rintro _ ⟨t,rfl⟩; exact ⟨w t,rfl⟩)
  let := Submodule.finiteDimensional_of_le sub
  have ind (t : T) : AlgebraicIndependent K
      (fun i : Option J => i.elim (test (w t)) (test ∘ S)) := by
    refine algebraicIndependent_iff.mpr fun p hp => ?_
    by_contra ne
    obtain ⟨z,hz⟩ := dense t p ne
    have eq := congrArg (aeval z : MvPolynomial P K →ₐ[K] K) hp
    rw [comp_aeval_apply,map_zero] at eq
    have e (i : Option J) : i.elim (test (w t)) (test ∘ S) = test (i.elim (w t) S) := by
      cases i <;> rfl
    simp only [e] at eq
    exact hz eq
  obtain ⟨a,ha,hdet⟩ := homogeneous_minor hn f v hav (test ∘ S) (test ∘ w) ind
    (fun t i => test (C t i)) (by
      intro t i
      rw [Set.range_comp,← Submodule.map_span]
      exact ⟨_,loc t i,by rw [map_sub,map_smul,Algebra.smul_def,mul_comm]; rfl⟩)
  let M := Matrix.of fun i j => test (C (a j) i)
  obtain ⟨z,hz⟩ : ∃ z : P → K, eval z M.det ≠ 0 := by
    by_contra! h
    exact hdet (MvPolynomial.funext fun z => (h z).trans (map_zero _).symm)
  rw [RingHom.map_det] at hz
  exact ⟨a,z,ha,(Matrix.rank_of_det_ne_zero hz).trans (Fintype.card_fin _)⟩

#check homogeneous_test
#print axioms homogeneous_test
#check homogeneous_minor
#print axioms homogeneous_minor
end SliceCore.Corner
