module

public import Proxy

@[expose] public section
noncomputable section
namespace SliceCore.Proxy
open Classical MvPolynomial
variable {I V J F : Type} [Field F] [Fintype I] [Fintype V] [Fintype J] {k : ℕ}

/-- The coefficient equation is chosen before the extension, the tensor and the constraints. -/
def Universal (k : ℕ) (T : J → (I → V) → F) (s : I) (a : V → F) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) {A : Type} [Fintype A]
    (loc : A → I) (d : A → V → E),
    let R := residual (fun x => ∑ j, c j * g (T j x)) s loc d
    Fintype.card A + Module.finrank E R ≤ k → ∀ y ∈ R, (fun v => g (a v)) ⬝ᵥ y = 0


private theorem coefficient {T : J → (I → V) → F} {s : I} {p : V → Poly k I V F}
    (hp : ∀ j w, p ⬝ᵥ generic k (T j) s w = 0) (m : Vars k I V →₀ ℕ) :
    Universal k T s (fun v => (p v).coeff m) := by
  intro E _ g c A _ loc d R price y hy
  have h := generic_mix (fun j x => g (T j x)) c s (fun v => MvPolynomial.map g (p v))
    (fun j => change_field (T := T j) (s := s) (hp j) g)
  have eq := congrArg (fun z : Poly k I V E => z.coeff m) (relation h loc d price hy)
  rw [dotProduct_comm] at eq ⊢
  simpa [dotProduct, constVec, coeff_sum, coeff_C_mul, coeff_map] using eq

/-- Even on an arbitrary active set the pivot equation uses only active positions. -/
theorem pivot (T : J → (I → V) → F) (s : I) (S : Finset V)
    (large : Fintype.card J * bound k (Fintype.card I - 1) < S.card) :
    ∃ u ∈ S, ∃ a : V → F, a u = 1 ∧ (∀ v, v ∉ S → a v = 0) ∧ Universal k T s a := by
  rw [← words_card, ← Fintype.card_prod] at large
  let A (jw : J × Words k I) (v : V) := if v ∈ S then generic k (T jw.1) s jw.2 v else 0
  obtain ⟨p, hp, u, hu, ne⟩ := excess_relation A S large
  let r := fun v => if v ∈ S then p v else 0
  have hr (j : J) (w : Words k I) : r ⬝ᵥ generic k (T j) s w = 0 := by
    simpa only [dotProduct, A, r, ite_mul, zero_mul, mul_ite, mul_zero] using hp (j, w)
  obtain ⟨m, hm⟩ : ∃ m, (r u).coeff m ≠ 0 := by
    by_contra! h
    have eq : r u = 0 := MvPolynomial.ext _ _ fun m => by simp [h]
    exact ne (by simpa [r, hu] using eq)
  let b := fun v => (r v).coeff m
  refine ⟨u, hu, (b u)⁻¹ • b, ?_, ?_, ?_⟩
  · exact inv_mul_cancel₀ hm
  · intro v hv
    simp [b, r, hv]
  · intro E _ g c B _ loc d R price y hy
    have eq : (fun v => g (((b u)⁻¹ • b) v)) = g ((b u)⁻¹) • (fun v => g (b v)) := by
      funext v
      simp
    rw [eq, smul_dotProduct, coefficient (T := T) (s := s) hr m E g c loc d price y hy,
      smul_zero]

#print axioms pivot
end SliceCore.Proxy
