import FloorsExampleDegree
import FloorsExamplePacking

namespace Floors.Matching
open Finset
noncomputable section
variable {k j : ℕ} {P : Gate (Fin k)}

def costs {I : Type} (p : Gate I) (b : Bool) : Set ℕ :=
  {n | ∃ x S, p x = b ∧ Forces p x S ∧ #S = n}

theorem inner_min (a : RowOK j P) (hj : 3 ≤ j) :
    IsLeast (costs (inner P) false) k ∧
    (costs (inner P) true).Nonempty ∧ ∀ c ∈ costs (inner P) true, k*j < c := by
  have hk : 0 < k := by have := a.size; omega
  let r : Fin k := ⟨0,hk⟩
  obtain ⟨w,hw⟩ := a.word
  let x : Block k → Bool := fun z => w z.2
  let S := univ.image fun l : Fin k => (r,l)
  have hx : inner P x = false := by
    have h : G P x = true := G_true.mpr ⟨r,hw⟩
    simp [inner,h]
  refine ⟨⟨⟨x,S,hx,?_,?_⟩,?_⟩,?_,?_⟩
  · intro y h
    have er : row y r = w := funext fun l => h _ (mem_image.mpr ⟨l,mem_univ _,rfl⟩)
    have g : G P y = true := G_true.mpr ⟨r,by rw [er,hw]⟩
    rw [hx]; simp [inner,g]
  · unfold S; rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]; simp
  · rintro c ⟨y,T,_,h,rfl⟩; exact (inner_price a hj h).1
  · have g : G P (fun _ => false) = false := G_false.mpr fun _ => a.reject hj false
    exact ⟨_,(fun _ => false),univ,by simp [inner,g],
      fun _ h => congrArg _ (funext fun i => h i (mem_univ _)),rfl⟩
  · rintro c ⟨y,T,e,h,rfl⟩
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hk).trans_le ((inner_price a hj h).2 e)

theorem f_min (a : RowOK j P) (hj : 3 ≤ j) (hk : k = 100*j) (b : Bool) :
    ∃ c, IsLeast (costs (f P) b) c ∧ k^3 < 100^2*c ∧ c ≤ k^3 := by
  classical
  have hit : k^3 ∈ costs (f P) b := f_upper a hj b
  have ne : ∃ n, n ∈ costs (f P) b := ⟨_,hit⟩
  let c := Nat.find ne
  have h : IsLeast (costs (f P) b) c := ⟨Nat.find_spec ne,fun _ hn => Nat.find_min' ne hn⟩
  refine ⟨c,h,?_,h.2 hit⟩
  obtain ⟨x,S,_,hs,e⟩ := h.1
  rw [← e,show k^3 = 100^2 * (k*j^2) by rw [hk]; ring]
  exact Nat.mul_lt_mul_of_pos_left (f_lower a hj hs) (by decide)

/-- An explicit uniform FC budget and corresponding packing bound, together
with both exact sensitivities, full real multilinear degree, full deterministic
depth, and a separate witness for the maximum certificate lower bound. -/
theorem matching_family (a : RowOK j P) (hj : 3 ≤ j) (hk : k = 100*j) :
    Fintype.card (Scope k) = k^4 ∧
    (∀ d, (DegreeLE (f P) d ↔ k^4 ≤ d) ∧ (DepthLE (f P) d ↔ k^4 ≤ d)) ∧
    (∀ b, ∃ c, IsLeast (costs (f P) b) c ∧ k^3 < 100^2*c ∧ c ≤ k^3) ∧
    (∀ x, ∃ S, Forces (f P) x S ∧ #S = k^4) ∧
    (∃ x, f P x = false ∧ ∀ S, Forces (f P) x S → k^2*j^2 < #S) ∧
    (∀ x, #(pivots (f P) x) ≤ k^2) ∧
    (∀ b, ∃ x, f P x = b ∧ #(pivots (f P) x) = k^2) ∧
    (∀ x, Budget (f P) x (201^2 * k^2)) ∧
    (∀ x B, Packing (f P) x B → #B ≤ 201^2*k^2) ∧
    (∀ b, ∃ x B, f P x = b ∧ Packing (f P) x B ∧ #B = k^2 ∧
       ∀ w, Charges (f P) x w → (k:ℝ)^2 ≤ ∑ i, w i) :=
  ⟨scope_card,f_degree a hj,f_min a hj hk,fun x => f_upper_all x P,f_hard a hj,
    (f_sensitivity a hj false).1,fun b => (f_sensitivity a hj b).2,f_fractional a hj hk,
    (f_packing a hj hk false).2,fun b => (f_packing a hj hk b).1⟩

end
end Floors.Matching
