module

public import SlackProtectProfile

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Module Submodule
variable {I E : Type} [Field E] {X : I → Type} {s : I} {l e : ℕ}

namespace RowSystem
variable (G : RowSystem X E s l)

theorem mem (T : (∀ i, X i) → E) : T ∈ G.space ↔
    ∃ u : Fin l → (∀ i, X i) → E,
    (∀ j x y, (∀ i ∈ (G.block j).erase s, x i = y i) → u j x = u j y) ∧
    T = ∑ j, G.gen j * u j := Iff.rfl

private def changeScalar (f : Fin l → (∀ i, X i) → E)
    (hf : ∀ j x v, f j (Function.update x s v) = f j x) : RowSystem X E s l where
  block := G.block
  contains := G.contains
  gen j := if (G.block j).erase s = ∅ then f j else G.gen j
  dep := by
    intro j x y same
    split
    · rename_i h
      have eq : Function.update x s (y s) = y := by
        funext i
        by_cases is : i = s
        · subst i; simp
        rw [Function.update_of_ne is]
        exact same i fun hi => (by simpa [h] using (Finset.mem_erase.mpr ⟨is,hi⟩ : i ∈ (G.block j).erase s))
      exact (hf j x (y s)).symm.trans (congrArg (f j) eq)
    · exact G.dep j x y same

variable [Fintype I] [∀ i, Fintype (X i)]

private theorem change_qualifies (hn : 3 ≤ Fintype.card I - 1) (h : G.Qualifies e)
    (f : Fin l → (∀ i, X i) → E) (hf : ∀ j x v, f j (Function.update x s v) = f j x) :
    (G.changeScalar f hf).Qualifies e := by
  obtain ⟨R,allowed,price⟩ := h
  have same (B : Finset I) (size : 2 ≤ B.card) (j) (hj : G.block j = B) :
      (G.changeScalar f hf).gen j = G.gen j := by
    have nz : (G.block j).erase s ≠ ∅ := by
      intro eq
      have k := Finset.card_erase_add_one (G.contains j)
      rw [eq,Finset.card_empty,hj] at k
      omega
    simp [changeScalar,nz]
  have one (p : I) : 3 ≤ (Finset.univ.erase p).card := by simp [Finset.card_erase_of_mem,hn]
  have singles (p : I) (x₀ : ∀ i, X i) : (G.changeScalar f hf).singles p x₀ = G.singles p x₀ := by
    unfold RowSystem.singles
    apply congrArg (span E)
    ext u
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [same _ (by have := one p; omega) j hj]
  refine ⟨R,allowed,?_⟩
  intro p q ne sp sq x₀
  have two : 2 ≤ ((Finset.univ.erase p).erase q).card := by
    rw [Finset.card_erase_of_mem (by simp [ne.symm])]
    have := one p
    omega
  have pairs : (G.changeScalar f hf).pairs p q x₀ = G.pairs p q x₀ := by
    unfold RowSystem.pairs
    apply congrArg (span E)
    ext u
    apply exists_congr
    intro j
    apply and_congr_right
    intro hj
    rw [same _ two j hj]
  rw [pairs,singles,singles]
  exact price p q ne sp sq x₀

/-- An invisible profile makes the contraction adjustable: it requires no
change at any slot whose multiplier is a scalar on the input grid. -/
theorem absorb (hn : 3 ≤ Fintype.card I - 1) (h : G.Qualifies e)
    (a : X s → E) (rows : X s → (∀ i, X i) → E)
    (dep : ∀ v x w, rows v (Function.update x s w) = rows v x)
    (kill : ∀ K : RowSystem X E s l, K.Qualifies e → ∀ H : (∀ i, X i) → E,
      (∀ x v, H (Function.update x s v) = H x) → H ∉ K.space → ∀ y : X s → E,
      (∀ v, rows v - y v • H ∈ K.space) → a ⬝ᵥ y = 0)
    (c : X s → E) (rep : ∀ v, rows v - c v • (∑ w, a w • rows w) ∈ G.space) :
    ∃ u : Fin l → (∀ i, X i) → E,
      (∀ j x y, (∀ i ∈ (G.block j).erase s, x i = y i) → u j x = u j y) ∧
      (∀ j, (G.block j).erase s = ∅ → u j = 0) ∧
      ∑ w, a w • rows w = ∑ j, G.gen j * u j := by
  let H := ∑ w, a w • rows w
  have hH (x) (v) : H (Function.update x s v) = H x := by
    simp only [H,Finset.sum_apply,Pi.smul_apply,dep]
  let A := G.changeScalar 0 (fun _ _ _ => rfl)
  suffices H ∈ A.space by
    obtain ⟨u,hu,eq⟩ := (A.mem _).mp this
    refine ⟨fun j => if (G.block j).erase s = ∅ then 0 else u j, ?_, fun j hj => ite_eq_left hj, ?_⟩
    · intro j x y same
      dsimp only
      split
      · rfl
      · exact hu j x y same
    · rw [show (∑ w, a w • rows w) = _ from eq]
      apply Finset.sum_congr rfl
      intro j _
      by_cases k : (G.block j).erase s = ∅ <;> simp [A,changeScalar,k]
  by_contra out
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one E
    (show A.space.mkQ H ≠ 0 by simpa using out)
  let L := φ.comp A.space.mkQ
  have one : L H = 1 := hφ
  let P := LinearMap.id (R := E) (M := (∀ i, X i) → E) - L.smulRight H
  have proj (T) : P T = T - L T • H := rfl
  have fix (j x v) : P (G.gen j) (Function.update x s v) = P (G.gen j) x := by
    have eq := G.dep j (Function.update x s v) x fun i hi =>
      Function.update_of_ne (by rintro rfl; exact hi (G.contains j)) _ _
    simp only [proj,Pi.sub_apply,Pi.smul_apply,eq,hH]
  let K := G.changeScalar (fun j => P (G.gen j)) fix
  have nz : H ≠ 0 := fun eq => out (eq.symm ▸ A.space.zero_mem)
  obtain ⟨x,_⟩ := Function.ne_iff.mp nz
  have commute (u : Fin l → (∀ i, X i) → E)
      (hu : ∀ j x y, (∀ i ∈ (G.block j).erase s, x i = y i) → u j x = u j y) :
      P (∑ j, G.gen j * u j) = ∑ j, K.gen j * u j := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases k : (G.block j).erase s = ∅
    · have scalar (T : (∀ i, X i) → E) : T * u j = u j x • T := by
        funext y
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hu j y x (by simp [k]), mul_comm]
      rw [scalar, map_smul, scalar]
      simp [K,changeScalar,k]
    · have mem : G.gen j * u j ∈ A.space := by
        refine (A.mem _).mpr ⟨fun i => if i = j then u i else 0, ?_, ?_⟩
        · intro i
          dsimp only
          split
          · exact hu i
          · exact fun _ _ _ => rfl
        · simp [mul_ite,A,changeScalar,k]
      have zero : L (G.gen j * u j) = 0 := by
        rw [show L = φ.comp A.space.mkQ from rfl, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero A.space).mpr mem, map_zero]
      simp [proj, zero, K, changeScalar, k]
  have outside : H ∉ K.space := by
    intro hin
    obtain ⟨u,hu,eq⟩ := (K.mem _).mp hin
    rw [← commute u hu] at eq
    have hz := congrArg L eq
    rw [one, proj, map_sub, map_smul, one, smul_eq_mul, mul_one, sub_self] at hz
    exact one_ne_zero hz
  have zero := kill K (G.change_qualifies hn h _ fix) H hH outside (fun v => L (rows v)) fun v => by
    obtain ⟨u,hu,eq⟩ := (G.mem _).mp (rep v)
    refine (K.mem _).mpr ⟨u,hu,?_⟩
    change rows v - c v • H = _ at eq
    rw [← commute u hu, ← eq, proj, map_sub, map_smul, one, smul_eq_mul, mul_one,
      sub_smul, sub_sub_sub_cancel_right]
  change (∑ v, a v * L (rows v)) = 0 at zero
  simp only [H,map_sum,map_smul,smul_eq_mul,zero] at one
  exact zero_ne_one one

#check absorb
#print axioms absorb
end RowSystem
end SliceCore.Block.Rectangular.Slack
