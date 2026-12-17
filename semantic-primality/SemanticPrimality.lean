import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Sym.Card

/-! Coverage modulo three, counting read vectors, and splicing at common
cut states. A local segment label
specifies the tested positions, their multiplicities, and their answers.
`paths` is the type of paths between the predetermined endpoints for
each individual block. It may contain arbitrarily many alternative paths. -/
namespace SemanticPrimality
open Finset

section Coverage

variable {m : ℕ}

/-- The leading bit is fixed and the remaining positions are numbered from zero. -/
def number (x : Fin m → Bool) : ℕ :=
  2 ^ m + ∑ j, if x j then 2 ^ j.val else 0

/-- The cylinder of inputs matching one accepting path avoids multiples of three. -/
def avoidsThree (v : Fin m → ℕ) (x : Fin m → Bool) : Prop :=
  ∀ y : Fin m → Bool, (∀ j, v j ≠ 0 → y j = x j) → ¬ 3 ∣ number y

/-- Two absent positions allow all three residues, even with the other bits fixed. -/
theorem coverage_mod_three {v : Fin m → ℕ} {x : Fin m → Bool} (h : avoidsThree v x)
    (i j : Fin m) (hi : v i = 0) (hj : v j = 0) : i = j := by
  by_contra hij
  let rest := (univ.erase i).erase j
  let base := 2 ^ m + ∑ k ∈ rest, if x k then 2 ^ k.val else 0
  have avoid (a b : Bool) :
      ¬ 3 ∣ base + (if a then 2 ^ i.val else 0) + (if b then 2 ^ j.val else 0) := by
    let y := fun k => if k = i then a else if k = j then b else x k
    have ok : ¬ 3 ∣ number y := h y (by
      intro k hk
      have ki : k ≠ i := fun e => hk (e ▸ hi)
      have kj : k ≠ j := fun e => hk (e ▸ hj)
      simp [y, ki, kj])
    let f := fun k : Fin m => if y k then 2 ^ k.val else 0
    have hr : ∑ k ∈ rest, f k = ∑ k ∈ rest, if x k then 2 ^ k.val else 0 := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨kj, hk⟩ := mem_erase.mp hk
      simp [f, y, (mem_erase.mp hk).1, kj]
    have split : ∑ k, f k = (∑ k ∈ rest, f k) + f j + f i := by
      rw [← sum_erase_add _ f (mem_univ i),
        ← sum_erase_add _ f (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
    change ¬ 3 ∣ 2 ^ m + ∑ k, f k at ok
    rw [split, hr] at ok
    simpa [base, f, y, Ne.symm hij, add_assoc, add_left_comm, add_comm] using ok
  have ni : ¬ 3 ∣ 2 ^ i.val := fun e => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow e)
  have nj : ¬ 3 ∣ 2 ^ j.val := fun e => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow e)
  have h00 := avoid false false
  have h01 := avoid false true
  have h10 := avoid true false
  have h11 := avoid true true
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h00 h01 h10 h11
  omega

/-- Count distinct vectors up to a common deadline, not the paths realizing them.
The missing position is optional; the unused excess budget is one extra bin. -/
theorem multiplicity_bound (V : Finset (Fin m → ℕ)) (e : ℕ)
    (deadline : ∀ v ∈ V, (∑ j, v j) + 1 ≤ m + e)
    (sound : ∀ v ∈ V, ∃ x, avoidsThree v x) :
    V.card ≤ (m + 1) * (m + e).choose e := by
  let bins := Sym.equivNatSumOfFintype (Option (Fin m)) e
  let decode := fun c : Option (Fin m) × Sym (Option (Fin m)) e =>
    fun j => (bins c.2).val (some j) + if c.1 = some j then 0 else 1
  have cover : V ⊆ univ.image decode := by
    intro v hv
    obtain ⟨x, hx⟩ := sound v hv
    have missing : ∃ z : Option (Fin m), ∀ j, z = some j ↔ v j = 0 := by
      by_cases h : ∃ i, v i = 0
      · obtain ⟨i, hi⟩ := h
        exact ⟨some i, fun j => ⟨fun eq => Option.some.inj eq ▸ hi,
          fun hj => congrArg some (coverage_mod_three hx i j hi hj)⟩⟩
      · exact ⟨none, fun j => by simp [show v j ≠ 0 from fun hj => h ⟨j, hj⟩]⟩
    obtain ⟨z, hz⟩ := missing
    have few : (univ.filter fun j => v j = 0).card ≤ 1 :=
      card_le_one.mpr fun i hi j hj =>
        coverage_mod_three hx i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    let excess := ∑ j, (v j - 1)
    have total : excess + m = (∑ j, v j) + (univ.filter fun j => v j = 0).card := by
      have point (j : Fin m) : v j - 1 + 1 = v j + if v j = 0 then 1 else 0 := by
        split <;> omega
      simpa [excess, sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun j _ => point j)
    have bound : excess ≤ e := by have := deadline v hv; omega
    let counts : Option (Fin m) → ℕ := fun o => o.elim (e - excess) (fun j => v j - 1)
    have mass : ∑ i, counts i = e := by
      rw [Fintype.sum_option]
      exact Nat.sub_add_cancel bound
    refine mem_image.mpr ⟨(z, bins.symm ⟨counts, mass⟩), mem_univ _, ?_⟩
    funext j
    simp only [decode, Equiv.apply_symm_apply, hz]
    change v j - 1 + (if v j = 0 then 0 else 1) = v j
    split <;> omega
  calc
    V.card ≤ (univ.image decode).card := card_le_card cover
    _ ≤ Fintype.card (Option (Fin m) × Sym (Option (Fin m)) e) := card_image_le.trans_eq card_univ
    _ = _ := by
      rw [Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
        show m + 1 + e - 1 = m + e by omega]

end Coverage

variable {J I : Type} [Fintype I] [DecidableEq I]

/-- On an exterior-preserving variation, every position read only on the
exterior at the anchor is still unread by the varying segments. -/
theorem no_switch (red : Finset I) (a b : I → ℕ)
    (total : ∑ i, b i = ∑ i, a i)
    (unchanged : ∀ i ∉ red, b i = a i)
    (privateBit : ∀ i ∈ red, a i = 0) : ∀ i ∈ red, b i = 0 := by
  have outside : ∑ i ∈ redᶜ, b i = ∑ i ∈ redᶜ, a i :=
    sum_congr rfl (fun i hi => unchanged i (mem_compl.mp hi))
  have h : ∑ i ∈ red, b i = 0 := by
    rw [← sum_add_sum_compl red b, ← sum_add_sum_compl red a, outside] at total
    exact (Nat.add_right_cancel total).trans (sum_eq_zero privateBit)
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (b i))).mp h

/-- Values are immaterial at untested positions. -/
def consistent {paths : I → Type} (reads : ∀ i, paths i → J → ℕ)
    (answer : ∀ i, paths i → J → Bool) (L : ∀ i, paths i) (x : J → Bool) : Prop :=
  ∀ i j, reads i (L i) j ≠ 0 → answer i (L i) j = x j

/-- Keep the indicated color's paths from the variation. The other
color's private positions can be overwritten arbitrarily. -/
private theorem color_consistent {paths : I → Type} (reads : ∀ i, paths i → J → ℕ)
    (answer : ∀ i, paths i → J → Bool) (red : Finset I) (B : Set J)
    (anchor L : ∀ i, paths i) (x mixed : J → Bool)
    (ok : consistent reads answer L x)
    (total : ∀ j, ∑ i, reads i (L i) j = ∑ i, reads i (anchor i) j)
    (unchanged : ∀ i ∉ red, L i = anchor i)
    (privateBit : ∀ j ∈ B, ∀ i ∈ red, reads i (anchor i) j = 0)
    (agree : ∀ j ∉ B, x j = mixed j) :
    ∀ i ∈ red, ∀ j, reads i (L i) j ≠ 0 → answer i (L i) j = mixed j := by
  intro i hi j hr
  have out : j ∉ B := by
    intro hj
    apply hr
    exact no_switch red (fun l => reads l (anchor l) j) (fun l => reads l (L l) j)
      (total j) (fun l hl => by rw [unchanged l hl]) (privateBit j hj) i hi
  exact (ok i j hr).trans (agree j out)

/-- Every pair of variations gives a consistent path on the product. The
common cut states are encoded by the dependent type of segment choices. -/
theorem splice {paths : I → Type} (reads : ∀ i, paths i → J → ℕ)
    (answer : ∀ i, paths i → J → Bool) (red : Finset I) (A B : Set J)
    [DecidablePred (· ∈ A)]
    (anchor left right : ∀ i, paths i) (x y z : J → Bool)
    (leftOK : consistent reads answer left y) (rightOK : consistent reads answer right z)
    (countL : ∀ j, ∑ i, reads i (left i) j = ∑ i, reads i (anchor i) j)
    (countR : ∀ j, ∑ i, reads i (right i) j = ∑ i, reads i (anchor i) j)
    (whiteSame : ∀ i ∉ red, left i = anchor i)
    (redSame : ∀ i ∈ red, right i = anchor i)
    (privateA : ∀ j ∈ A, ∀ i ∉ red, reads i (anchor i) j = 0)
    (privateB : ∀ j ∈ B, ∀ i ∈ red, reads i (anchor i) j = 0)
    (leftFoot : ∀ j ∉ A, y j = x j) (rightFoot : ∀ j ∉ B, z j = x j) :
    consistent reads answer (fun i => if i ∈ red then left i else right i)
      (fun j => if j ∈ A then y j else z j) := by
  let mixed := fun j => if j ∈ A then y j else z j
  have agreeL : ∀ j ∉ B, y j = mixed j := by
    intro j hj
    by_cases ha : j ∈ A
    · simp [mixed, ha]
    · simp [mixed, ha, leftFoot j ha, rightFoot j hj]
  have agreeR : ∀ j ∉ A, z j = mixed j := by
    intro j hj
    simp [mixed, hj]
  have hl := color_consistent reads answer red B anchor left y mixed leftOK countL
    whiteSame privateB agreeL
  have hr := color_consistent reads answer redᶜ A anchor right z mixed rightOK countR
    (fun i hi => redSame i (by simpa using hi))
    (fun j hj i hi => privateA j hj i (mem_compl.mp hi)) agreeR
  intro i j
  by_cases hi : i ∈ red
  · simpa only [hi, ite_true] using hl i hi j
  · simpa only [hi, ite_false] using hr i (mem_compl.mpr hi) j

#print axioms coverage_mod_three
#print axioms multiplicity_bound
#print axioms no_switch
#print axioms splice
end SemanticPrimality
