module

public import IteratedTerms
public import Certificates

@[expose] public section
noncomputable section
namespace PartialComposition.Iterated
open Secret Finset
open scoped Classical

private lemma printed {N m w : ℕ} {P : Printed N} (width : P.width = w)
    (bound : P.terms.card ≤ m) : Listed P.family.promise m w := by
  refine ⟨↥P.terms,P.L,inferInstance,P.l,fun t => P.family.key t.val,fun _ _ => true,
    fun t => P.family.color t.val,?_,width,?_⟩
  · simpa only [Fintype.card_coe] using bound
  intro z b e
  obtain ⟨t,ht,r,c,u⟩ := (P.unique_iff z b).mp e
  exact ⟨⟨t,ht⟩,r,c,fun s hs => Subtype.ext (u _ s.property hs)⟩

private lemma growth {N : ℕ} {f : Promise (Cube (Fin N))} {α ε : ℝ} (h : ℕ) (ha : 0 < α)
    (rate : α * (N:ℝ)^(1-ε) ≤ (bdeg f:ℝ)) :
    (α^(h+1) / (loss:ℝ)^h) * ((N^(h+1):ℕ):ℝ)^(1-ε) ≤ (bdeg (tree f h):ℝ) := by
  have lp : 0 < (loss:ℝ) := by unfold loss; positivity
  rw [Nat.cast_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (bdeg (tree f h):ℝ)]
  have p := pow_le_pow_left₀ (by positivity) rate (h+1)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),mul_comm (1-ε),
    Real.rpow_natCast_mul (by positivity)] at p
  exact p.trans (by exact_mod_cast lower f h)

/-- The iteration paragraph after Theorem 2. The base list is the *same*
    on every node. The dimension is `N^(h+1)`, the degree constant depends
    only on ε and h, and the number of certificates is polynomial in N. -/
theorem fixed_height (h : ℕ) {ε : ℝ} (lo : 0 < ε) (hi : ε < 1) :
    ∃ k w c : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ N (a : Printed.threshold k ≤ N),
      let f := tree (Printed.emit k N a).family.promise h
      Fintype.card (Fin (h+1) → Fin N) = N^(h+1) ∧
      A*((N^(h+1):ℕ):ℝ)^(1-ε) ≤ (bdeg f:ℝ) ∧
      ∃ (T J : Type) (_ : Fintype T) (_ : Fintype J)
        (key : T → J → (Fin (h+1) → Fin N)) (v : T → J → Bool) (color : T → Bool),
        Fintype.card T ≤ N^c ∧ Fintype.card J = w^(h+1) ∧ Pattern.UniqueTerms f key v color ∧
        Deg (ordinary _).coord (w^(h+1)) (signed key v color) ∧
        ∀ x b, f x = some b → signed key v color x = sgn b := by
  obtain ⟨k,w,c,α,ha,spec⟩ := Printed.certificates ε lo hi
  have lp : 0 < (loss:ℝ) := by unfold loss; positivity
  refine ⟨k,w,c*nodes w h,α^(h+1)/(loss:ℝ)^h,by positivity,fun N a => ?_⟩
  obtain ⟨width,le,size,_,rate,_⟩ := spec N a
  obtain ⟨T,J,ft,fj,key,v,color,m,q,u⟩ := expand (printed width (le.trans size)) h
  obtain ⟨deg,e⟩ := signed_exact u
  rw [q] at deg
  rw [← pow_mul] at m
  exact ⟨by simp,growth h ha rate,T,J,ft,fj,key,v,color,m,q,u,deg,e⟩

end PartialComposition.Iterated
