module
public import CornerProductsRank

@[expose] public section
noncomputable section
namespace SliceCore.Corner
open Classical Module Submodule Filter MvPolynomial

variable {K A T I : Type} [Field K] {n : ℕ}

/-- Any polynomial family containing the coordinate vectors avoids every proper
subspace generically. The parameter set T need only be polynomially dense. -/
theorem polynomial_directions (param : T → A → K)
    (dense : ∀ p : MvPolynomial A K, p ≠ 0 → ∃ t, eval (param t) p ≠ 0)
    (v : Fin n → MvPolynomial A K)
    (basis : ∀ i, ∃ z : A → K, ∀ j, eval z (v j) = if i = j then 1 else 0) :
    ∃ f : Filter T, f.NeBot ∧ Avoids f (fun t j => eval (param t) (v j)) := by
  let f : Filter T :=
    { sets := {s | ∃ p : MvPolynomial A K, p ≠ 0 ∧ ∀ t, eval (param t) p ≠ 0 → t ∈ s}
      univ_sets := ⟨1,one_ne_zero,fun _ _ => Set.mem_univ _⟩
      sets_of_superset := by
        rintro s u ⟨p,hp,hs⟩ hsu
        exact ⟨p,hp,fun t ht => hsu (hs t ht)⟩
      inter_sets := by
        rintro s u ⟨p,hp,hs⟩ ⟨q,hq,hu⟩
        refine ⟨p*q,mul_ne_zero hp hq,fun t ht => ?_⟩
        rw [map_mul] at ht
        exact ⟨hs t (left_ne_zero_of_mul ht),hu t (right_ne_zero_of_mul ht)⟩ }
  refine ⟨f, ?_, ?_⟩
  · refine ⟨fun he => ?_⟩
    have h : ∅ ∈ f := by rw [he]; simp
    obtain ⟨p,hp,h⟩ := h
    obtain ⟨t,ht⟩ := dense p hp
    exact h t ht
  intro U hU
  obtain ⟨l,hl,hker⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hU)
  let p := ∑ i, v i * C (l fun j => if i = j then 1 else 0)
  have ev (z : A → K) : eval z p = l (fun j => eval z (v j)) := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [p]
  refine ⟨p,?_,fun t ht h => ht ((ev _).trans (hker h))⟩
  intro he
  apply hl
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply, LinearMap.pi_apply_eq_sum_univ]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨z,hz⟩ := basis i
  have e := ev z
  simp only [he,map_zero,hz] at e
  rw [← e,smul_zero]

variable [Fintype I] {z : I → ℕ}

/-- Generic decomposable directions on the high rectangle, restricted to any
nonempty principal open. `e` numbers the V positions of the rectangle. -/
theorem rectangle_directions [Infinite K] (e : Fin n ≃ ((i : I) → Fin (z i)))
    (q : MvPolynomial (Σ i, Fin (z i)) K) (hq : q ≠ 0) :
    ∃ f : Filter {u : (Σ i, Fin (z i)) → K // eval u q ≠ 0}, f.NeBot ∧
      Avoids f (fun u j => ∏ i, u.val ⟨i,e j i⟩) := by
  let v (j : Fin n) := ∏ i, (X ⟨i,e j i⟩ : MvPolynomial (Σ i, Fin (z i)) K)
  have hd (p : MvPolynomial (Σ i, Fin (z i)) K) (hp : p ≠ 0) :
      ∃ u : {u : (Σ i, Fin (z i)) → K // eval u q ≠ 0}, eval u.val p ≠ 0 := by
    by_contra! h
    apply mul_ne_zero hq hp
    apply MvPolynomial.funext
    intro u
    rw [map_mul,map_zero]
    by_cases hu : eval u q = 0
    · rw [hu,zero_mul]
    · rw [h ⟨u,hu⟩, mul_zero]
  have hb (j : Fin n) : ∃ u, ∀ k, eval u (v k) = if j = k then 1 else 0 := by
    refine ⟨fun t => if e j t.1 = t.2 then 1 else 0, fun k => ?_⟩
    by_cases h : j = k
    · simp [v,h]
    · have hh : ∃ i, e j i ≠ e k i := by
        by_contra! he
        exact h (e.injective (funext he))
      obtain ⟨i,hi⟩ := hh
      rw [ite_eq_right h]
      simp only [v,map_prod,eval_X]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simpa only [v,map_prod,eval_X] using polynomial_directions Subtype.val hd v hb

variable {W P J : Type} [AddCommGroup W] [Module K W]

/-- Concrete contraction data for a single nonlocal generator. `d` counts its
free high tuples, and D is the flattening of the test across its low cut. -/
def Flattened (test : W →ₗ[K] MvPolynomial P K) (C : T → Fin n → W) (b r : ℕ) : Prop :=
  ∃ (d x y : ℕ) (free : Fin n → Fin d) (A : Fin n → Fin x → K)
    (B : T → Fin d → Fin y → K) (D : (P → K) → Matrix (Fin x) (Fin y) K),
    d * b ≤ n ∧ (∀ u, (D u).rank ≤ r) ∧
    ∀ t i u, eval u (test (C t i)) =
      ∑ q, (∑ p, A i p * D u p q) * B t (free i) q

theorem Flattened.cost {test : W →ₗ[K] MvPolynomial P K} {C : T → Fin n → W}
    {b r : ℕ} (h : Flattened test C b r) (a : Fin n → T) (u : P → K) :
    CutCost (Matrix.of fun i j => eval u (test (C (a j) i))) b r := by
  obtain ⟨d,x,y,free,A,B,D,hd,hD,he⟩ := h
  simp_rw [he]
  exact cut_of_flattening free hd A (B ∘ a) (D u) (hD u)

/-- Isolating a high corner, from a nonempty open family of localized forms.
No independent-transversal or nonlocal-rank assumption is needed. -/
theorem height_open [Infinite K] [FiniteDimensional K W] {h g : ℕ}
    (hn : 0 < n) (e : Fin n ≃ ((i : I) → Fin (z i)))
    (q : MvPolynomial (Σ i, Fin (z i)) K) (hq : q ≠ 0)
    (test : W →ₗ[K] MvPolynomial P K) (S : J → W)
    (w : {u : (Σ i, Fin (z i)) → K // eval u q ≠ 0} → W)
    (hdense : ∀ t, DenseExtra test S (w t))
    (C : Fin h ⊕ Fin g → {u : (Σ i, Fin (z i)) → K // eval u q ≠ 0} → Fin n → W)
    (hloc : ∀ t j, (∏ i, t.val ⟨i,e j i⟩) • w t - ∑ k, C k t j ∈ span K (Set.range S))
    (b R : ℕ) (hcut : ∀ k, Flattened test (C k) b (Sum.elim (fun _ => R) (fun _ => 1) k)) :
    b ≤ h * R + g := by
  obtain ⟨f,hf,hav⟩ := rectangle_directions e q hq
  exact height_split hn f _ hav test S w hdense C hloc b R fun k => (hcut k).cost

#check Flattened.cost
#print axioms Flattened.cost
#check height_open
#print axioms height_open
#check polynomial_directions
#print axioms polynomial_directions
#check rectangle_directions
#print axioms rectangle_directions
end SliceCore.Corner
