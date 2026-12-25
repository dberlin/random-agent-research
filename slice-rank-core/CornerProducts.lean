module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.Order.Filter.Basic

@[expose] public section
noncomputable section
namespace SliceCore.Corner
open Classical Module Submodule Filter

variable {K E T : Type} [Field K] [CommRing E] [Algebra K E]
  {n : ℕ}

section Products
variable {R : Type} [CommRing R] [Algebra R E] (L : Submodule R E)

private theorem prod_mem {I : Type} (s : Finset I) (a : I → E) (ha : ∀ i, a i ∈ L) :
    ∏ i ∈ s, a i ∈ L ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Submodule.mem_one]; exact ⟨1, map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact mul_mem_mul (ha i) ih

private theorem prod_error {I : Type} (s : Finset I) (a b : I → E)
    (ha : ∀ i, a i ∈ L) (hb : ∀ i, b i ∈ L) (hd : ∀ i, a i - b i ∈ (1 : Submodule R E)) :
    (∏ i ∈ s, a i) - ∏ i ∈ s, b i ∈ L ^ (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel, show a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
        (a i - b i) * (∏ j ∈ s, a j) + b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) by ring]
    refine add_mem (by simpa using mul_mem_mul (hd i) (prod_mem L s a ha)) ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have h := mul_mem_mul (hb i) ih
    rw [← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr hs)] at h
    exact h

/-- A singular lifted determinant forces its top product into the preceding power.
Local entries are scalars over R; no test is required to kill them. -/
theorem determinant_drop (B : Matrix (Fin n) (Fin n) E) (x : Fin n → E)
    (C : Matrix (Fin n) (Fin n) E) (h1 : (1 : E) ∈ L) (hx : ∀ j, x j ∈ L)
    (hb : ∀ i j, B i j ∈ (1 : Submodule R E))
    (hd : ∀ i j, x j * B i j - C i j ∈ (1 : Submodule R E)) (hc : C.det = 0) :
    (∏ j, x j) * B.det ∈ L ^ (n - 1) := by
  have hm (i j) : x j * B i j ∈ L := by simpa using mul_mem_mul (hx j) (hb i j)
  have hC (i j) : C i j ∈ L := by
    simpa using L.sub_mem (hm i j) (Submodule.one_le.mpr h1 (hd i j))
  rw [← Matrix.det_mul_row, ← sub_zero (Matrix.det _), ← hc, Matrix.det_apply,
    Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [← smul_sub, Units.smul_def]
  apply Submodule.smul_of_tower_mem
  simpa only [Matrix.of_apply, Fintype.card_fin, Finset.card_univ] using
    prod_error L Finset.univ (fun i => x i * B (σ i) i) (fun i => C (σ i) i)
      (fun i => hm _ i) (fun i => hC _ i) (fun i => hd _ i)

/-- The determinant trick replaces the Hilbert growth comparison: stabilization
would make every element integral over the local evaluation algebra. -/
theorem strict_growth [IsDomain E] [Nontrivial R] (hfg : L.FG) (h1 : (1 : E) ∈ L)
    {x : E} (hx : x ∈ L) (ht : Transcendental R x) (m : ℕ) : ¬ L ^ (m+1) ≤ L ^ m := by
  intro h
  have hne : L ^ m ≠ ⊥ := by
    have hh := L.pow_mem_pow h1 m
    intro he
    simp [he] at hh
  apply ht
  apply IsIntegral.isAlgebraic
  refine isIntegral_of_smul_mem_submodule (L ^ m) hne (hfg.pow _) x fun y hy => h ?_
  rw [pow_succ']
  exact mul_mem_mul hx hy
end Products

/-- Genericity needed of high directions, formulated on the admissible parameters. -/
def Avoids (f : Filter T) (v : T → Fin n → K) : Prop :=
  ∀ P : Submodule K (Fin n → K), P ≠ ⊤ → ∀ᶠ t in f, v t ∉ P

/-- Select a minimal evaluation span. Further generic restrictions do not change it. -/
theorem stable_span (f : Filter T) (w : T → E)
    [FiniteDimensional K (span K (Set.range w))] :
    ∃ s ∈ f, ∀ u ∈ f, span K (w '' (s ∩ u)) = span K (w '' s) := by
  let p (d : ℕ) := ∃ s ∈ f, finrank K (span K (w '' s)) = d
  have he : ∃ d, p d := ⟨_, Set.univ, univ_mem, rfl⟩
  obtain ⟨s,hs,hd⟩ := Nat.find_spec he
  refine ⟨s,hs,fun u hu => ?_⟩
  let := Submodule.finiteDimensional_of_le (span_mono (R := K) (Set.image_subset_range w s))
  apply eq_of_le_of_finrank_le (span_mono (Set.image_mono Set.inter_subset_left))
  rw [hd]
  exact Nat.find_min' he ⟨_, inter_mem hs hu, rfl⟩

/-- Sequential transversal argument. At each stage discard directions in the
span of the partial transversal. No simultaneous choice of finite groups is needed. -/
theorem transversal_drop (R : Subalgebra K E) (f : Filter T) (v : T → Fin n → K)
    (w : T → E) (s : Set T) (hav : Avoids f v)
    (hs : ∀ u ∈ f, span K (w '' (s ∩ u)) = span K (w '' s))
    (hd : ∀ a : Fin n → T, (∀ i, a i ∈ s) → LinearIndependent K (v ∘ a) →
      ∏ i, w (a i) ∈ (span R (insert 1 (w '' s))) ^ (n-1)) :
    (span R (insert 1 (w '' s))) ^ n ≤ (span R (insert 1 (w '' s))) ^ (n-1) := by
  let L := span R (insert 1 (w '' s))
  have step (r k : ℕ) (e : k + r = n) (a : Fin k → T) (ha : ∀ i, a i ∈ s)
      (hi : LinearIndependent K (v ∘ a)) (y : E) (hy : y ∈ L ^ r) :
      (∏ i, w (a i)) * y ∈ L ^ (n-1) := by
    induction r generalizing k y with
    | zero =>
      rw [pow_zero, Submodule.mem_one] at hy
      obtain ⟨c,rfl⟩ := hy
      rw [Nat.add_zero] at e
      subst k
      rw [mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hd a ha hi)
    | succ r ih =>
      let P := span K (Set.range (v ∘ a))
      have hp : P ≠ ⊤ := by
        have hb : finrank K P ≤ k := (finrank_range_le_card (v ∘ a)).trans (Fintype.card_fin _).le
        intro eq
        rw [eq, finrank_top, finrank_pi, Fintype.card_fin] at hb
        omega
      let u := {t | v t ∉ P}
      have hu : u ∈ f := hav P hp
      have hL : L = span R (insert 1 (w '' (s ∩ u))) := by
        simp only [L, Submodule.span_insert]
        rw [← span_span_of_tower K R (w '' (s ∩ u)), hs u hu, span_span_of_tower]
      rw [pow_succ'] at hy
      refine Submodule.mul_induction_on hy ?_ (fun x z hx hz => by rw [mul_add]; exact add_mem hx hz)
      intro x hx z hz
      rw [hL] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | ⟨t,⟨ht,htu⟩,rfl⟩
        · rw [one_mul]
          have hh := mul_mem_mul (prod_mem L Finset.univ (w ∘ a)
            (fun i => subset_span (Set.mem_insert_of_mem _ ⟨a i,ha i,rfl⟩))) hz
          rw [Finset.card_univ, Fintype.card_fin, ← pow_add, show k + r = n - 1 by omega] at hh
          exact hh
        · have hai : ∀ i, (Fin.cons t a : Fin (k+1) → T) i ∈ s := by
            intro i
            cases i using Fin.cases <;> simp [ht,ha]
          have hii : LinearIndependent K (v ∘ (Fin.cons t a : Fin (k+1) → T)) := by
            convert hi.finCons (x := v t) htu using 1
            ext i
            cases i using Fin.cases <;> simp
          have hh := ih (k+1) (by omega) (Fin.cons t a) hai hii z hz
          rw [Fin.prod_univ_succ] at hh
          simpa [mul_assoc, mul_left_comm, mul_comm] using hh
      | zero => simp
      | add x y _ _ ix iy => rw [add_mul, mul_add]; exact add_mem ix iy
      | smul c x _ ix => rw [smul_mul_assoc, mul_smul_comm]; exact Submodule.smul_mem _ c ix
  intro y hy
  simpa using step n 0 (zero_add _) Fin.elim0 (fun i => i.elim0) linearIndependent_empty_type y hy

/-- For a generic family of high directions there is a transversal whose
nonlocal columns have full rank, even after arbitrary local corrections. -/
theorem full_minor [IsDomain E] (hn : 0 < n) (R : Subalgebra K E)
    (f : Filter T) [f.NeBot] (v : T → Fin n → K) (hav : Avoids f v)
    (w : T → E) [FiniteDimensional K (span K (Set.range w))]
    (ht : ∀ t, Transcendental R (w t)) (C : T → Fin n → E)
    (hlocal : ∀ t i, w t * algebraMap K E (v t i) - C t i ∈ R) :
    ∃ a : Fin n → T, LinearIndependent K (v ∘ a) ∧
      (Matrix.of fun i j => C (a j) i).det ≠ 0 := by
  obtain ⟨s,hs,hstable⟩ := stable_span (K := K) f w
  obtain ⟨t,hts⟩ := Filter.nonempty_of_mem hs
  let L := span R (insert 1 (w '' s))
  have h1 : (1 : E) ∈ L := subset_span (Set.mem_insert _ _)
  have hw (u) (hu : u ∈ s) : w u ∈ L := subset_span (Set.mem_insert_of_mem _ ⟨u,hu,rfl⟩)
  have hfg : L.FG := by
    let := Submodule.finiteDimensional_of_le (span_mono (R := K) (Set.image_subset_range w s))
    obtain ⟨A,hA,e⟩ := Submodule.fg_def.mp ((Submodule.fg_top (span K (w '' s))).mp
      Module.Finite.fg_top)
    unfold L
    rw [span_insert,
      ← span_span_of_tower K R (w '' s), ← e, span_span_of_tower]
    exact (fg_span_singleton _).sup (fg_span hA)
  by_contra! h
  apply strict_growth L hfg h1 (hw t hts) (ht t) (n-1)
  rw [Nat.sub_add_cancel hn]
  refine transversal_drop R f v w s hav hstable ?_
  intro a ha hi
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => v (a j) i
  have hu : IsUnit B.det := (B.isUnit_iff_isUnit_det).mp
    ((Matrix.linearIndependent_col_iff_isUnit (A := B)).mp hi)
  have hm (z : E) (hz : z ∈ R) : z ∈ (1 : Submodule R E) :=
    Submodule.mem_one.mpr ⟨⟨z,hz⟩,rfl⟩
  have hh := determinant_drop L ((algebraMap K E).mapMatrix B) (w ∘ a)
    (Matrix.of fun i j => C (a j) i) h1 (fun j => hw _ (ha j))
    (fun _ _ => hm _ (R.algebraMap_mem _)) (fun i j => hm _ (hlocal (a j) i)) (h a hi)
  rw [← RingHom.map_det] at hh
  have hx := (L ^ (n - 1)).smul_mem (algebraMap K R B.det⁻¹) hh
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_left_comm, ← map_mul,
    inv_mul_cancel₀ hu.ne_zero, map_one, mul_one] at hx
  exact hx

#check full_minor
#print axioms full_minor
#check determinant_drop
#print axioms determinant_drop
#check strict_growth
#print axioms strict_growth
#check stable_span
#print axioms stable_span
#check transversal_drop
#print axioms transversal_drop
end SliceCore.Corner
