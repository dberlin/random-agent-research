module

public import AllPatterns

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F : Type} [Field F] {l : ℕ}

/-- A realization with all singleton factors prescribed, including those off the cut axis. -/
def Rigid (U : Table I V F) (p : Fin l → Pattern I) (f : Fin l → I → V → F)
    (S : I → Finset V) (trace : Fin l → Finset I → Table I V F) : Prop :=
  ∃ factors : Fin l → Finset I → Table I V F,
    (∀ j B, B ∈ (p j).parts → On B (factors j B)) ∧
    (∀ x, U x = ∑ j, ∏ B ∈ (p j).parts, factors j B x) ∧
    (∀ j i, {i} ∈ (p j).parts → ∀ x, factors j {i} x = f j i (x i)) ∧
    ∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ S i) → factors j B x = trace j B x

/-- Discard terms whose row multiplier is a prescribed scalar. -/
private def adjustable {A : Finset I} (G : System A V F l) : System A V F l where
  D := G.D
  sub := G.sub
  g j := if G.D j = ∅ then 0 else G.g j
  depends j := by
    split
    · exact fun _ _ _ => rfl
    · exact G.depends j

/-- Project along `H`, fixing the adjustable terms. Only the generators with scalar
multipliers need to change, so the projected space still costs exactly `l` slots. -/
private theorem project_scalar {A : Finset I} (G : System A V F l) (H : Table I V F)
    (dep : On A H) (out : H ∉ (adjustable G).space) :
    ∃ (K : System A V F l) (L : Table I V F →ₗ[F] F), L H = 1 ∧ H ∉ K.space ∧
      ∀ T ∈ G.space, T - L T • H ∈ K.space := by
  let W := (adjustable G).space
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F
    (show W.mkQ H ≠ 0 by simpa [W] using out)
  let L := φ.comp W.mkQ
  have one : L H = 1 := hφ
  let P := LinearMap.id (R := F) (M := Table I V F) - L.smulRight H
  have proj (T : Table I V F) : P T = T - L T • H := rfl
  let K : System A V F l := {
    D := G.D
    sub := G.sub
    g := fun j => if G.D j = ∅ then P (G.g j) else G.g j
    depends := by
      intro j
      split
      · rename_i e
        intro x y h
        have he : ∀ i ∈ A, x i = y i := by simpa [e] using h
        simp only [proj, Pi.sub_apply, Pi.smul_apply, G.depends j x y h, dep x y he]
      · exact G.depends j }
  have nz : H ≠ 0 := fun e => out (e.symm ▸ W.zero_mem)
  obtain ⟨x, _⟩ := Function.ne_iff.mp nz
  have commute (u : Fin l → Table I V F) (hu : ∀ j, On (G.D j) (u j)) :
      P (∑ j, G.g j * u j) = ∑ j, K.g j * u j := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : G.D j = ∅
    · have scalar (T : Table I V F) : T * u j = u j x • T := by
        funext y
        have eq := hu j y x (by simp [e])
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, eq, mul_comm]
      rw [scalar, map_smul, scalar]
      simp [K, e]
    · have mem : G.g j * u j ∈ W := by
        refine ((adjustable G).mem _).mpr ⟨fun i => if i = j then u i else 0, ?_, ?_⟩
        · intro i
          dsimp only
          split
          · exact hu i
          · exact fun _ _ _ => rfl
        · simp [mul_ite, adjustable, e]
      have zero : L (G.g j * u j) = 0 := by
        rw [show L = φ.comp W.mkQ from rfl, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero W).mpr mem, map_zero]
      simp [proj, zero, K, e]
  refine ⟨K, L, one, ?_, ?_⟩
  · intro h
    obtain ⟨u, hu, eq⟩ := (K.mem _).mp h
    rw [← commute u hu] at eq
    have hzero := congrArg L eq
    rw [one, proj, map_sub, map_smul, one, smul_eq_mul, mul_one, sub_self] at hzero
    exact one_ne_zero hzero
  · intro T h
    obtain ⟨u, hu, rfl⟩ := (G.mem _).mp h
    exact (K.mem _).mpr ⟨u, hu, commute u hu⟩

/-- A cut invisible to every affordable one-dimensional quotient preserves all
prescribed singleton factors, in both directions and without a minimality hypothesis. -/
theorem rigid_cut [Fintype I] [Fintype V] {q : ℕ} {U : Table I V F} (s : I) (a b : V → F)
    (kill : ∀ {n : ℕ}, n < q → ∀ G : System (Finset.univ.erase s) V F n,
      ∀ H : Table I V F, On (Finset.univ.erase s) H → H ∉ G.space → ∀ y : V → F,
        (∀ v, rows s U v - y v • H ∈ G.space) → a ⬝ᵥ y = 0)
    (hl : l < q) (p : Fin l → Pattern I) (f : Fin l → I → V → F) :
    ∀ (S : I → Finset V) (trace : Fin l → Finset I → Table I V F), (∀ v ∈ S s, b v = 0) →
      (Rigid U p f S trace ↔ Rigid (Proxy.along s (Proxy.cut a b) U) p f S trace) := by
  intro S trace off
  let Δ := ∑ v, a v • rows s U v
  have hΔ : On (Finset.univ.erase s) Δ := by
    have all : On Finset.univ U := fun x y h => congrArg U (funext fun i => h i (Finset.mem_univ i))
    intro x y h
    simp only [Δ, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun v _ => congrArg (a v • ·) (all.row s v x y h)
  have absorb (G : System (Finset.univ.erase s) V F l) (c : V → F)
      (rep : ∀ v, rows s U v - c v • Δ ∈ G.space) : Δ ∈ (adjustable G).space := by
    by_contra out
    obtain ⟨K, L, one, outside, proj⟩ := project_scalar G Δ hΔ out
    have zero := kill hl K Δ hΔ outside (fun v => L (rows s U v)) fun v => by
      have mem := proj _ (rep v)
      rw [map_sub, map_smul, one, smul_eq_mul, mul_one, sub_smul, sub_sub_sub_cancel_right] at mem
      exact mem
    change (∑ v, a v * L (rows s U v)) = 0 at zero
    simp only [Δ, map_sum, map_smul, smul_eq_mul, zero] at one
    exact zero_ne_one one
  have move (T W : Table I V F) (c d : V → F)
      (back : ∀ x, T x = U x - c (x s) * Δ x) (diff : ∀ x, W x = T x + d (x s) * Δ x)
      (zero : ∀ v ∈ S s, d v = 0) (h : Rigid T p f S trace) : Rigid W p f S trace := by
    obtain ⟨u, dep, eq, fixed, pinned⟩ := h
    choose B hb using fun j => ((p j).unique s).exists
    let g (j : Fin l) (x : I → V) := ∏ C ∈ (p j).parts.erase (B j), u j C x
    have gd (j : Fin l) : On (Finset.univ.erase s \ (B j).erase s) (g j) := by
      intro x y e
      apply Finset.prod_congr rfl
      intro C hc
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hc
      apply dep j C mem
      intro i hi
      have out : i ∉ B j := fun hi' => ne (((p j).unique i).unique ⟨mem, hi⟩ ⟨(hb j).1, hi'⟩)
      exact e i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨by rintro rfl; exact out (hb j).2, Finset.mem_univ _⟩,
        fun h' => out (Finset.mem_erase.mp h').2⟩)
    let G : System (Finset.univ.erase s) V F l :=
      ⟨fun j => (B j).erase s, fun j => Finset.erase_subset_erase s (Finset.subset_univ _), g, gd⟩
    have rep (v : V) : rows s U v - c v • Δ ∈ G.space := by
      refine (G.mem _).mpr ⟨fun j => rows s (u j (B j)) v,
        fun j => (dep j _ (hb j).1).row s v, ?_⟩
      funext x
      have he : Δ (Function.update x s v) = Δ x := congrFun (hΔ.fixed (s := s) (by simp) v) x
      have ht := back (Function.update x s v)
      simp only [Function.update_self, he] at ht
      change U (Function.update x s v) - c v * Δ x = _
      rw [← ht, eq, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.prod_erase_mul _ _ (hb j).1]
      exact congrArg (· * u j (B j) (Function.update x s v))
        (congrFun ((gd j).fixed (s := s) (by simp) v) x)
    obtain ⟨r, hr, er⟩ := ((adjustable G).mem _).mp (absorb G c rep)
    let R (j : Fin l) (x : I → V) := if (B j).erase s = ∅ then 0 else r j x
    have rd (j : Fin l) : On ((B j).erase s) (R j) := by
      intro x y e
      simp only [R, hr j x y e]
    have delta (x : I → V) : Δ x = ∑ j, g j x * R j x := by
      rw [er, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      by_cases empty : (B j).erase s = ∅ <;> simp [adjustable, G, R, empty]
    let w (j : Fin l) (C : Finset I) (x : I → V) :=
      if C = B j then u j C x + d (x s) * R j x else u j C x
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro j C hc x y e
      by_cases he : C = B j
      · subst C
        have re := rd j x y fun i hi => e i (Finset.mem_erase.mp hi).2
        simp only [w, ite_true, dep j _ hc x y e, e s (hb j).2, re]
      · simp only [w, ite_eq_right he, dep j C hc x y e]
    · intro x
      rw [diff, eq, delta, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.prod_erase_mul _ _ (hb j).1, ← Finset.prod_erase_mul (p j).parts
        (fun C => w j C x) (hb j).1]
      have same : (∏ C ∈ (p j).parts.erase (B j), w j C x) = g j x := by
        apply Finset.prod_congr rfl
        intro C hc
        simp only [w, ite_eq_right (Finset.mem_erase.mp hc).1]
      rw [same]
      change g j x * u j (B j) x + _ = _
      simp only [w, ite_true, mul_add, mul_left_comm (d (x s))]
    · intro j i hi x
      by_cases he : {i} = B j
      · have si : s = i := Finset.mem_singleton.mp (he.symm ▸ (hb j).2 : s ∈ ({i} : Finset I))
        have empty : (B j).erase s = ∅ := by rw [← he, si, Finset.erase_singleton]
        simp [w, R, empty, fixed j i hi]
      · simp only [w, ite_eq_right he, fixed j i hi]
    · intro j C hc x hx
      rw [← pinned j C hc x hx]
      by_cases e : C = B j
      · subst C; simp [w, zero _ (hx s (hb j).2)]
      · simp [w, e]
  have cut (x : I → V) : Proxy.along s (Proxy.cut a b) U x = U x - b (x s) * Δ x := by
    simp only [Proxy.along, Proxy.cut, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Pi.smul_apply, Function.update_eq_self, smul_eq_mul, dotProduct, Δ, Finset.sum_apply, rows]
    rw [mul_comm]
  exact ⟨move _ _ 0 (-b) (by simp) (by simp [cut, sub_eq_add_neg])
    (fun v hv => by simp [off v hv]), move _ _ b b cut (by simp [cut]) off⟩

#check Rigid
#check rigid_cut
#print axioms rigid_cut
end SliceCore.Block
