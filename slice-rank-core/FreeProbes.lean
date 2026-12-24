module
public import Tests
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section
namespace SliceCore
open Classical MvPolynomial

variable {I V F J : Type} [Field F] [Fintype V] {k m : ℕ}

omit [Fintype V] in
private theorem probe_sub_mul {R : Type} [CommRing R] (A : Fin k → I → V → R)
    (p q : Fin k → R) (b c : R) (i : I) (v : V) :
    probe A (fun l => b * p l - c * q l) i v =
      b * probe A p i v - c * probe A q i v := by
  simp only [probe, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem dot_sub_mul {R : Type} [CommRing R] (g p q : V → R) (b c : R) :
    g ⬝ᵥ (fun v => b * p v - c * q v) = b * (g ⬝ᵥ p) - c * (g ⬝ᵥ q) := by
  simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [mul_left_comm b, mul_left_comm c]

private theorem freeProbesOn (slot : J → I) (f : J → V → F) (s : Finset J)
    (hk : s.card + m ≤ k) (h : Fin m → I → V → F)
    (hh : ∀ a, ∀ j ∈ s, f j ⬝ᵥ h a (slot j) = 0) :
    let R := MvPolynomial (Fin k × I × V) F
    let A := fun (l : Fin k) (i : I) (v : V) => (X (l,i,v) : R)
    ∃ (t : Fin m → Fin k → R) (z : Fin k × I × V → F),
      (∀ a, ∀ j ∈ s, (fun v => C (f j v)) ⬝ᵥ probe A (t a) (slot j) = 0) ∧
      (∀ a i v, eval z (probe A (t a) i v) = h a i v) := by
  intro R A
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have le : m ≤ k := by simpa using hk
    let H := Function.extend (Fin.castLE le) h 0
    refine ⟨fun a l => if l = Fin.castLE le a then 1 else 0,
      fun x => H x.1 x.2.1 x.2.2, by simp, ?_⟩
    intro a i v
    simp [probe, A, H, (Fin.castLE_injective le).extend_apply]
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hk
    have hs : ∀ a, ∀ l ∈ s, f l ⬝ᵥ h a (slot l) = 0 :=
      fun a l hl => hh a l (Finset.mem_insert_of_mem hl)
    by_cases red : ∀ u : I → V → F, (∀ l ∈ s, f l ⬝ᵥ u (slot l) = 0) →
        f j ⬝ᵥ u (slot j) = 0
    · obtain ⟨t,z,ht,hz⟩ := ih (m := m) (by omega) h hs
      refine ⟨t,z,?_,hz⟩
      intro a l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · apply MvPolynomial.ext
        intro d
        simp [dotProduct, coeff_C_mul]
        apply red (fun i v => (probe A (t a) i v).coeff d)
        intro l hl
        simpa [dotProduct, coeff_C_mul] using
          congrArg (fun p : MvPolynomial (Fin k × I × V) F => p.coeff d) (ht a l hl)
      · exact ht a l hl
    push Not at red
    obtain ⟨u, hu, hne⟩ := red
    let w := fun i v => (f j ⬝ᵥ u (slot j))⁻¹ * u i v
    have hw (l : J) : f l ⬝ᵥ w (slot l) =
        (f j ⬝ᵥ u (slot j))⁻¹ * (f l ⬝ᵥ u (slot l)) := by
      simp only [dotProduct, w, Finset.mul_sum, mul_left_comm (∑ v, f j v * u (slot j) v)⁻¹]
    let H : Fin (m+1) → I → V → F := Fin.cons w h
    have hH : ∀ a, ∀ l ∈ s, f l ⬝ᵥ H a (slot l) = 0 := by
      intro a
      cases a using Fin.cases with
      | zero =>
        intro l hl
        simp only [H, Fin.cons_zero, hw, hu l hl, mul_zero]
      | succ a => simpa only [H, Fin.cons_succ] using hs a
    obtain ⟨t,z,ht,hz⟩ := ih (m := m+1) (by omega) H hH
    let b := fun a => (fun v => C (f j v)) ⬝ᵥ probe A (t a) (slot j)
    refine ⟨fun a l => b 0 * t a.succ l - b a.succ * t 0 l,z,?_,?_⟩
    · intro a l hl
      rw [show probe A (fun l => b 0 * t a.succ l - b a.succ * t 0 l) (slot l) = _ from
        funext (probe_sub_mul A (t a.succ) (t 0) (b 0) (b a.succ) (slot l)), dot_sub_mul]
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact sub_eq_zero.mpr (mul_comm _ _)
      · rw [ht _ _ hl, ht _ _ hl, mul_zero, mul_zero, sub_self]
    · have hb (a) : eval z (b a) = f j ⬝ᵥ H a (slot j) := by
        simp only [b, dotProduct, map_sum, map_mul, eval_C, hz]
      intro a i v
      simp only [probe_sub_mul, map_sub, map_mul, hb, hz, H, Fin.cons_zero, Fin.cons_succ,
        hw, inv_mul_cancel₀ hne, hh a j (Finset.mem_insert_self ..), one_mul, zero_mul, sub_zero]

/-- Simultaneously lift any list of kernel vectors to probes of the same generic columns. -/
theorem freeProbes [Fintype J] (slot : J → I) (f : J → V → F)
    (hk : Fintype.card J + m ≤ k) (h : Fin m → I → V → F)
    (hh : ∀ a, Meets slot f (h a)) :
    let R := MvPolynomial (Fin k × I × V) F
    let A := fun (l : Fin k) (i : I) (v : V) => (X (l,i,v) : R)
    ∃ (t : Fin m → Fin k → R) (z : Fin k × I × V → F),
      (∀ a, Meets slot (fun j v => C (f j v)) (probe A (t a))) ∧
      (∀ a i v, eval z (probe A (t a) i v) = h a i v) := by
  obtain ⟨t,z,ht,hz⟩ := freeProbesOn slot f Finset.univ hk h (fun a j _ => hh a j)
  exact ⟨t,z,fun a j => ht a j (Finset.mem_univ j),hz⟩

#print axioms freeProbes
end SliceCore
