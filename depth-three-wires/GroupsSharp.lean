import Mathlib
import Groups
import GroupsPerm
import Composition
import Sharp

/-!
# Corollary 21: the bound with exponent `1 + γ` for groups built from `A₅`-containing factors

`HardE β m d G` is `Hard m d G` (`Groups.lean`) with the exponent `β` of the logarithm in place
of `alpha`; `Hard m d G` is `HardE alpha m d G` by definition (`hardE_alpha_iff`).

The transfer results of Section 6 are proved again for every exponent `β ≥ 0`, with the proofs
of `Groups.lean` and `Composition.lean` (Theorem 13(b)–(e) and Theorem 15 "read with `1 + γ` in
place of `alpha`"): `HardE.bound_of_hom`, `HardE.bound_of_factor`, `HardE.of_abelian_kernel`,
`HardE.of_solvable_kernel`, `hardE_of_isSolvable`, `HardE.of_normalClosure`, `HardE.of_mulEquiv`,
`HardE.of_extension`, `HardE.prod`, `HardE.of_compositionFactors`.

With `headline_sharp` (Theorem 20) this gives `hardE_A5_sharp`, the exponent `1 + γ` for the
alternating and symmetric groups on at least five points (`hardE_alternating_sharp`,
`hardE_perm_sharp`), and **Corollary 21** (`hardE_sharp_of_factors`): a finite group each of whose
nonabelian composition factors contains a copy of `A₅` has the bound with exponent `1 + γ`.
-/

namespace DepthThree

open scoped commutatorElement

/-- The wire bound with exponent `β` of the logarithm: `Hard m d G` with `β` in place of
`alpha`. -/
def HardE (β : ℝ) (m d : ℕ) (G : Type) [Group G] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : G → Bool, Sees f →
    ∀ Γ : GCircuit m (Fin n → G), Γ.Local d → (∀ w, Γ.out w = f (List.ofFn w).prod) →
      c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ β ≤ (Γ.wires : ℝ)

theorem hardE_alpha_iff {m d : ℕ} {G : Type} [Group G] : HardE alpha m d G ↔ Hard m d G :=
  Iff.rfl

section Transfer

variable {β : ℝ}

/-- The bound at length `k` implies the bound at every length `n` with `k ≤ n ≤ 4 k`, with the
constant divided by `16`. -/
theorem bound_transferE (hβ : 0 ≤ β) {c : ℝ} (hc : 0 < c) {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ 4 * k) :
    c / 16 * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ β ≤
      c * (k : ℝ) ^ 2 / (Real.logb 2 k) ^ β := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hn' : (n:ℝ) ≤ 4 * k := by exact_mod_cast hn
  have hlk : 0 < Real.logb 2 k := Real.logb_pos (by norm_num) (by linarith)
  have hlkn : Real.logb 2 k ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hkn'
  refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hlk _)
    (Real.rpow_le_rpow hlk.le hlkn hβ)
  have hsq : (n:ℝ) ^ 2 ≤ 16 * (k:ℝ) ^ 2 := by nlinarith
  calc c / 16 * (n:ℝ) ^ 2 ≤ c / 16 * (16 * (k:ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = c * (k:ℝ) ^ 2 := by ring

/-- From `HardE β m d H`: the bound for every group `G` receiving a homomorphism `φ` from `H` and
every predicate `f` of `G` such that `h ↦ f (t · φ h)` is seen, with constants that do not
depend on `G`, `φ`, `t`, `f`. -/
theorem HardE.bound_of_hom {m d : ℕ} {H : Type} [Group H] (hH : HardE β m d H) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G] (φ : H →* G) (t : G)
      (f : G → Bool), Sees (fun h => f (t * φ h)) → ∀ Γ : GCircuit m (Fin n → G), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ β ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := hH
  refine ⟨c, hc, max n₀ 1, ?_⟩
  intro n hn G _ φ t f hf Γ hloc hΓ
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let ψ : Fin (n' + 1) → H → G := fun p a => if p.1 = 0 then t * φ a else φ a
  have hloc' := GCircuit.comap_local Γ hloc ψ
  have hprod : ∀ w : Fin (n' + 1) → H,
      (List.ofFn (fun p => ψ p (w p))).prod = t * φ (List.ofFn w).prod := by
    intro w
    have e1 : List.ofFn (fun p : Fin (n' + 1) => ψ p (w p)) =
        (t * φ (w 0)) :: List.ofFn (fun i : Fin n' => φ (w i.succ)) := by
      rw [List.ofFn_succ]
      simp [ψ]
    rw [e1, List.prod_cons, List.ofFn_succ (f := w), List.prod_cons, map_mul, map_list_prod,
      List.map_ofFn, mul_assoc]
    rfl
  have hres := h (n' + 1) hn0 (fun a => f (t * φ a)) hf
    (Γ.comap (fun (w : Fin (n' + 1) → H) p => ψ p (w p))) hloc'
    (fun w => by rw [GCircuit.comap_out, hΓ, hprod])
  rwa [GCircuit.comap_wires] at hres

/-! ### Item 3: predicates that factor through a quotient -/

/-- From `HardE β m d Q`: the bound for every group `G` mapping onto `Q` and every predicate of `G`
of the form `g ∘ π` with `g` seen, with constants that do not depend on `G`, `π`, `g`. -/
theorem HardE.bound_of_factor {m d : ℕ} {Q : Type} [Group Q] (hQ : HardE β m d Q) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G] (π : G →* Q),
      Function.Surjective π → ∀ g : Q → Bool, Sees g → ∀ Γ : GCircuit m (Fin n → G),
        Γ.Local d → (∀ w, Γ.out w = g (π (List.ofFn w).prod)) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ β ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := hQ
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn G _ π hπ g hg Γ hloc hΓ
  have hσ : ∀ q, π (Function.surjInv hπ q) = q := Function.surjInv_eq hπ
  have hres := h n hn g hg (Γ.comap (fun (w : Fin n → Q) p => Function.surjInv hπ (w p)))
    (GCircuit.comap_local Γ hloc (fun _ q => Function.surjInv hπ q))
    (fun w => by
      rw [GCircuit.comap_out, hΓ, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, hσ])
  rwa [GCircuit.comap_wires] at hres

/-- **`Hard` lifts along a surjection with abelian kernel.** -/
theorem HardE.of_abelian_kernel (hβ : 0 ≤ β) {m d : ℕ} {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (hπ : Function.Surjective π) (hab : ∀ a ∈ π.ker, ∀ b ∈ π.ker, a * b = b * a)
    (hQ : HardE β m d Q) : HardE β m d G := by
  obtain ⟨c, hc, n₀, h⟩ := hQ
  refine ⟨c / 16, by positivity, max (2 * n₀ + 3) 8, ?_⟩
  intro n hn f hf Γ hloc hΓ
  have hn1 : 2 * n₀ + 3 ≤ n := (le_max_left _ _).trans hn
  have hn2 : 8 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨k, pad, hpad, rfl⟩ : ∃ k pad, pad ≤ 1 ∧ n = 1 + k + 1 + k + pad :=
    ⟨(n - 2) / 2, (n - 2) % 2, by omega, by omega⟩
  obtain ⟨c₀, x, g, hg, hfac⟩ := exists_commutator_factor π hπ hab f hf
  have hσ : ∀ q, π (Function.surjInv hπ q) = q := Function.surjInv_eq hπ
  have hres := h k (by omega) g hg (Γ.comap (commWord c₀ x (Function.surjInv hπ) k pad))
    (GCircuit.comap_local_oneDep Γ hloc _ (commWord_oneDep c₀ x _ k pad))
    (fun w => by
      rw [GCircuit.comap_out, hΓ, commWord_prod, hfac, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, hσ])
  rw [GCircuit.comap_wires] at hres
  exact (bound_transferE hβ hc (by omega) (by omega) (by omega)).trans hres

/-- `Hard` lifts along a surjection whose kernel has a derived series reaching the trivial
group. -/
theorem HardE.of_dser_ker (hβ : 0 ≤ β) {m d : ℕ} (ℓ : ℕ) : ∀ {G Q : Type} [Group G] [Group Q] (π : G →* Q),
    Function.Surjective π → dser π.ker ℓ = ⊥ → HardE β m d Q → HardE β m d G := by
  induction ℓ with
  | zero =>
    intro G Q _ _ π hπ hℓ hQ
    refine HardE.of_abelian_kernel hβ π hπ (fun a ha b hb => ?_) hQ
    have hk : π.ker = ⊥ := hℓ
    rw [hk, Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  | succ ℓ ih =>
    intro G Q _ _ π hπ hℓ hQ
    have hN : (dser π.ker ℓ).Normal := dser_normal π.ker ℓ
    have hNle : dser π.ker ℓ ≤ π.ker := dser_le π.ker ℓ
    have hcomm : ⁅dser π.ker ℓ, dser π.ker ℓ⁆ = ⊥ := hℓ
    have hQ' : HardE β m d (G ⧸ dser π.ker ℓ) := by
      refine ih (QuotientGroup.lift (dser π.ker ℓ) π hNle)
        (QuotientGroup.lift_surjective_of_surjective _ π hπ hNle) ?_ hQ
      rw [QuotientGroup.ker_lift, dser_map, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    refine HardE.of_abelian_kernel hβ (QuotientGroup.mk' (dser π.ker ℓ))
      (QuotientGroup.mk'_surjective _) (fun a ha b hb => ?_) hQ'
    rw [QuotientGroup.ker_mk'] at ha hb
    have h1 : ⁅a, b⁆ ∈ ⁅dser π.ker ℓ, dser π.ker ℓ⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [hcomm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1

/-- **`Hard` lifts along a surjection with solvable kernel.** -/
theorem HardE.of_solvable_kernel (hβ : 0 ≤ β) {m d : ℕ} {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (hπ : Function.Surjective π) [Group.IsSolvable π.ker] (hQ : HardE β m d Q) : HardE β m d G := by
  obtain ⟨ℓ, hℓ⟩ := dser_eq_bot_of_isSolvable π.ker
  exact HardE.of_dser_ker hβ ℓ π hπ hℓ hQ

theorem hardE_of_isSolvable {m d : ℕ} {G : Type} [Group G] [Group.IsSolvable G] : HardE β m d G :=
  ⟨1, one_pos, 0, fun _ _ f hf => absurd hf (not_sees_of_isSolvable f)⟩

/-- **`Hard` passes from a perfect group `H` to any group `G` in which the normal closure of
the image of `H` contains every perfect normal subgroup.** -/
theorem HardE.of_normalClosure {m d : ℕ} {H G : Type} [Group H] [Group G] (hH : HardE β m d H)
    (hperf : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤) (φ : H →* G)
    (hφ : ∀ R : Subgroup G, R.Normal → ⁅R, R⁆ = R →
      R ≤ Subgroup.normalClosure (φ.range : Set G)) : HardE β m d G := by
  obtain ⟨c, hc, n₀, h⟩ := hH.bound_of_hom
  refine ⟨c, hc, n₀, fun n hn f hf Γ hloc hΓ => ?_⟩
  obtain ⟨R, hRn, hRp, t, r, hr, r', hr', hne⟩ := hf
  have hex : ∃ y g k, f (y * (g * φ k * g⁻¹)) ≠ f y := by
    by_contra hcon
    push Not at hcon
    let St : Subgroup G :=
      { carrier := {h | ∀ y, f (y * h) = f y}
        mul_mem' := fun {a b} ha hb y => by rw [← mul_assoc, hb, ha]
        one_mem' := fun y => by rw [mul_one]
        inv_mem' := fun {a} ha y => by
          have h' := ha (y * a⁻¹)
          rw [inv_mul_cancel_right] at h'
          exact h'.symm }
    have hle : Subgroup.normalClosure (φ.range : Set G) ≤ St := by
      refine (Subgroup.closure_le _).2 ?_
      intro a ha
      obtain ⟨b, hb, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 ha
      obtain ⟨k, rfl⟩ := hb
      obtain ⟨g, rfl⟩ := isConj_iff.1 hconj
      exact fun y => hcon y g k
    have h1 : ∀ s ∈ R, f (t * s) = f t := fun s hs => hle (hφ R hRn hRp hs) t
    exact hne ((h1 r hr).trans (h1 r' hr').symm)
  obtain ⟨y, g, k, hne'⟩ := hex
  refine h n hn G ((MulAut.conj g).toMonoidHom.comp φ) y f ?_ Γ hloc hΓ
  refine ⟨⊤, inferInstance, hperf, 1, k, Subgroup.mem_top _, 1, Subgroup.mem_top _, ?_⟩
  show f (y * (MulAut.conj g).toMonoidHom.comp φ (1 * k)) ≠
    f (y * (MulAut.conj g).toMonoidHom.comp φ (1 * 1))
  rw [one_mul, one_mul, map_one, mul_one]
  exact hne'

/-! ### Item 8: isomorphisms -/

theorem HardE.of_mulEquiv (hβ : 0 ≤ β) {m d : ℕ} {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (hG : HardE β m d G) : HardE β m d H :=
  HardE.of_abelian_kernel hβ e.symm.toMonoidHom e.symm.surjective (fun a ha b _ => by
    have ha' : a = 1 := (MulEquiv.map_eq_one_iff e.symm).1 (MonoidHom.mem_ker.1 ha)
    rw [ha', one_mul, mul_one]) hG

/-- **`Hard` for an extension of finite groups.** -/
theorem HardE.of_extension (hβ : 0 ≤ β) {m d : ℕ} {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : HardE β m d N) (hQ : HardE β m d (G ⧸ N)) : HardE β m d G := by
  obtain ⟨i, hi⟩ := exists_dser_stable N
  obtain ⟨P, hPdef⟩ : ∃ P, P = dser N i := ⟨_, rfl⟩
  have hPp : ⁅P, P⁆ = P := by rw [hPdef]; exact hi
  have hPN : P ≤ N := by rw [hPdef]; exact dser_le N i
  have hPn : P.Normal := by rw [hPdef]; exact dser_normal N i
  have hGP : HardE β m d (G ⧸ P) := by
    have hle : P ≤ (QuotientGroup.mk' N).ker := by rw [QuotientGroup.ker_mk']; exact hPN
    refine HardE.of_dser_ker hβ i (QuotientGroup.lift P (QuotientGroup.mk' N) hle)
      (QuotientGroup.lift_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective N) hle) ?_ hQ
    rw [QuotientGroup.ker_lift, dser_map, QuotientGroup.ker_mk', ← hPdef,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  obtain ⟨c₁, hc₁, n₁, h₁⟩ := hN.bound_of_hom
  obtain ⟨c₂, hc₂, n₂, h₂⟩ := hGP.bound_of_factor
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max n₁ n₂, fun n hn f hf Γ hloc hΓ => ?_⟩
  have hmono : ∀ c' : ℝ, min c₁ c₂ ≤ c' →
      min c₁ c₂ * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ β ≤
        c' * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ β := by
    intro c' hc'
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity)) ?_
    refine Real.rpow_nonneg ?_ _
    show 0 ≤ Real.log n / Real.log 2
    exact div_nonneg (Real.log_natCast_nonneg n) (Real.log_nonneg one_le_two)
  obtain ⟨R, hRn, hRp, t, r, hr, r', hr', hne⟩ := hf
  by_cases hcase : ∃ y, ∃ p ∈ P, f (y * p) ≠ f y
  · -- `f` is not invariant under `P`: restrict to a coset of `N`
    obtain ⟨y, p, hp, hne'⟩ := hcase
    refine (hmono c₁ (min_le_left _ _)).trans
      (h₁ n ((le_max_left _ _).trans hn) G N.subtype y f ?_ Γ hloc hΓ)
    refine ⟨P.subgroupOf N, inferInstance, ?_, 1, ⟨p, hPN hp⟩, ?_, 1, one_mem _, ?_⟩
    · apply Subgroup.map_injective N.subtype_injective
      rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hPN, hPp]
    · exact Subgroup.mem_subgroupOf.2 hp
    · show f (y * N.subtype (1 * ⟨p, hPN hp⟩)) ≠ f (y * N.subtype (1 * 1))
      rw [one_mul, one_mul, map_one, mul_one]
      exact hne'
  · -- `f` factors through `G ⧸ P`
    push Not at hcase
    have hσ : ∀ q, QuotientGroup.mk' P (Function.surjInv (QuotientGroup.mk'_surjective P) q) = q :=
      Function.surjInv_eq _
    have hg : ∀ x, f (Function.surjInv (QuotientGroup.mk'_surjective P) (QuotientGroup.mk' P x))
        = f x := by
      intro x
      have hmem : x⁻¹ * Function.surjInv (QuotientGroup.mk'_surjective P)
          (QuotientGroup.mk' P x) ∈ P := QuotientGroup.eq.1 (hσ _).symm
      have h' := hcase x _ hmem
      rwa [mul_inv_cancel_left] at h'
    refine (hmono c₂ (min_le_right _ _)).trans
      (h₂ n ((le_max_right _ _).trans hn) G (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)
        (fun q => f (Function.surjInv (QuotientGroup.mk'_surjective P) q)) ?_ Γ hloc
        (fun w => by rw [hΓ, hg]))
    refine ⟨R.map (QuotientGroup.mk' P), hRn.map _ (QuotientGroup.mk'_surjective P), ?_,
      QuotientGroup.mk' P t, _, Subgroup.mem_map_of_mem _ hr, _, Subgroup.mem_map_of_mem _ hr', ?_⟩
    · rw [← Subgroup.map_commutator, hRp]
    · show f (Function.surjInv (QuotientGroup.mk'_surjective P)
          (QuotientGroup.mk' P t * QuotientGroup.mk' P r)) ≠
        f (Function.surjInv (QuotientGroup.mk'_surjective P)
          (QuotientGroup.mk' P t * QuotientGroup.mk' P r'))
      rw [← map_mul, ← map_mul, hg, hg]
      exact hne

/-! ### Item 10: products of finite groups -/

/-- **`Hard` for a product of finite groups.** -/
theorem HardE.prod (hβ : 0 ≤ β) {m d : ℕ} {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (hG : HardE β m d G) (hH : HardE β m d H) : HardE β m d (G × H) := by
  have e1 : G ≃* (MonoidHom.snd G H).ker :=
    { toFun := fun g => ⟨(g, 1), rfl⟩
      invFun := fun x => x.1.1
      left_inv := fun g => rfl
      right_inv := fun x => by
        obtain ⟨⟨a, b⟩, hx⟩ := x
        have hb : b = 1 := hx
        subst hb
        rfl
      map_mul' := fun a b => by
        apply Subtype.ext
        simp }
  have e2 : H ≃* (G × H) ⧸ (MonoidHom.snd G H).ker :=
    (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H)
      (fun h => ⟨(1, h), rfl⟩)).symm
  exact HardE.of_extension hβ (MonoidHom.snd G H).ker (hG.of_mulEquiv hβ e1) (hH.of_mulEquiv hβ e2)

/-- **Theorem 15.** A finite group has the bound if every nonabelian simple quotient of every
subnormal subgroup has it; these quotients are the nonabelian composition factors. -/
theorem HardE.of_compositionFactors (hβ : 0 ≤ β) {m d : ℕ} {G : Type} [Group G] [Finite G]
    (h : ∀ B : Subgroup G, B.IsSubnormal → ∀ (K : Subgroup B) [K.Normal],
      IsSimpleGroup (B ⧸ K) → (∃ a b : B ⧸ K, a * b ≠ b * a) → HardE β m d (B ⧸ K)) :
    HardE β m d G := by
  have key : ∀ k : ℕ, ∀ B : Subgroup G, Nat.card B = k → B.IsSubnormal → HardE β m d B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro B hBk hB
      by_cases hnt : Nontrivial B
      · obtain ⟨N, hNn, hNt, hmax⟩ := exists_maximal_normal (B := B)
        have := hNn
        have hsimp := isSimpleGroup_quotient_of_maximal N hNt hmax
        have hQ : HardE β m d (B ⧸ N) := by
          by_cases hcomm : ∀ a b : B ⧸ N, a * b = b * a
          · have := Group.isSolvable_of_comm hcomm
            exact hardE_of_isSolvable
          · push Not at hcomm
            exact h B hB N hsimp hcomm
        -- `N` as a subgroup of `G`
        let N' : Subgroup G := N.map B.subtype
        have hN'B : N' ≤ B := by
          rintro _ ⟨x, -, rfl⟩
          exact x.2
        have hsub : N'.subgroupOf B = N := by
          show (N.map B.subtype).comap B.subtype = N
          exact Subgroup.comap_map_eq_self_of_injective B.subtype_injective N
        have hN'sn : N'.IsSubnormal :=
          Subgroup.IsSubnormal.step N' B hN'B hB (by rw [hsub]; exact hNn)
        have hcardN : Nat.card N' = Nat.card N :=
          (Nat.card_congr (N.equivMapOfInjective B.subtype B.subtype_injective).toEquiv).symm
        have hlt : Nat.card N < Nat.card B := by
          have := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.2 hNt)
          rwa [Subgroup.card_top] at this
        have hN' : HardE β m d N' := ih _ (hBk ▸ hcardN ▸ hlt) N' rfl hN'sn
        have hN : HardE β m d N :=
          hN'.of_mulEquiv hβ (N.equivMapOfInjective B.subtype B.subtype_injective).symm
        exact HardE.of_extension hβ N hN hQ
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have := hnt
        have : Group.IsSolvable B := Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _)
        exact hardE_of_isSolvable
  exact (key _ ⊤ rfl Subgroup.IsSubnormal.top).of_mulEquiv hβ Subgroup.topEquiv


end Transfer

/-! ### `A₅` and the groups built from it -/

theorem one_add_gamma_nonneg : 0 ≤ 1 + gamma := by linarith [gamma_pos]

/-- `A₅` has the bound with exponent `1 + γ` (Theorem 20). -/
theorem hardE_A5_sharp {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) :
    HardE (1 + gamma) m d (alternatingGroup (Fin 5)) := by
  obtain ⟨n₀, h⟩ := headline_sharp m hm d hd
  have hℓ : (0:ℝ) < (localConst m d : ℝ) := by exact_mod_cast localConst_pos hm hd
  refine ⟨1 / (2 ^ 17 * 9 ^ (1 + gamma) * (localConst m d : ℝ)), by positivity, n₀,
    fun n hn f hf Γ hloc hΓ => ?_⟩
  have e : 1 / (2 ^ 17 * 9 ^ (1 + gamma) * (localConst m d : ℝ)) * (n : ℝ) ^ 2 /
      (Real.logb 2 n) ^ (1 + gamma) = (n : ℝ) ^ 2 / (2 ^ 17 * 9 ^ (1 + gamma) *
        (localConst m d : ℝ) * (Real.logb 2 n) ^ (1 + gamma)) := by
    rw [div_mul_eq_mul_div, one_mul, div_div]
  rw [e]
  exact h n hn f hf.nonconstant Γ hloc hΓ

/-- In a simple group, the normal closure of the image of an injective homomorphism from a
nontrivial group is everything. -/
theorem normalClosure_range_eq_top {H S : Type} [Group H] [Group S] [Nontrivial H]
    [IsSimpleGroup S] (φ : H →* S) (hφ : Function.Injective φ) :
    Subgroup.normalClosure (φ.range : Set S) = ⊤ := by
  rcases (Subgroup.normalClosure_normal (s := (φ.range : Set S))).eq_bot_or_eq_top with h | h
  · exfalso
    obtain ⟨a, ha⟩ := exists_ne (1 : H)
    have h1 : φ a ∈ Subgroup.normalClosure (φ.range : Set S) :=
      Subgroup.subset_normalClosure ⟨a, rfl⟩
    rw [h, Subgroup.mem_bot] at h1
    exact ha (hφ (h1.trans (map_one _).symm))
  · exact h

/-- A simple group containing a copy of `A₅` has the bound with exponent `1 + γ`. -/
theorem hardE_sharp_of_simple {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) {S : Type} [Group S]
    [IsSimpleGroup S] (φ : alternatingGroup (Fin 5) →* S) (hφ : Function.Injective φ) :
    HardE (1 + gamma) m d S := by
  refine (hardE_A5_sharp hm hd).of_normalClosure perfect_A5 φ (fun R _ _ => ?_)
  rw [normalClosure_range_eq_top φ hφ]
  exact le_top

/-- The alternating group on at least five points has the bound with exponent `1 + γ`. -/
theorem hardE_alternating_sharp {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) {α : Type} [Fintype α]
    [DecidableEq α] (hα : 5 ≤ Fintype.card α) :
    HardE (1 + gamma) m d (alternatingGroup α) := by
  obtain ⟨ι⟩ : Nonempty (Fin 5 ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hα)
  refine (hardE_A5_sharp hm hd).of_normalClosure perfect_A5 (altEmb ι) (fun R _ _ => ?_)
  rw [normalClosure_altEmb hα ι]
  exact le_top

/-- The symmetric group on at least five points has the bound with exponent `1 + γ`. -/
theorem hardE_perm_sharp {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) {α : Type} [Fintype α]
    [DecidableEq α] (hα : 5 ≤ Fintype.card α) :
    HardE (1 + gamma) m d (Equiv.Perm α) := by
  obtain ⟨ι⟩ : Nonempty (Fin 5 ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hα)
  refine (hardE_A5_sharp hm hd).of_normalClosure perfect_A5 (permEmb ι) (fun R _ hR r hr => ?_)
  have h1 : Subgroup.normalClosure ((altEmb ι).range : Set (alternatingGroup α)) ≤
      (Subgroup.normalClosure ((permEmb ι).range : Set (Equiv.Perm α))).comap
        (alternatingGroup α).subtype :=
    Subgroup.normalClosure_le_normal (fun x hx => by
      obtain ⟨a, rfl⟩ := hx
      exact Subgroup.subset_normalClosure ⟨a, rfl⟩)
  rw [normalClosure_altEmb hα ι] at h1
  exact h1 (Subgroup.mem_top ⟨r, le_alternatingGroup_of_perfect R hR hr⟩)

/-- **Corollary 21.** Let `G` be a finite group such that every nonabelian simple quotient
`B ⧸ K` of a subnormal subgroup `B` of `G` (these are the nonabelian composition factors of `G`)
contains a subgroup isomorphic to `A₅`. Then `G` has the bound with exponent `1 + γ`. -/
theorem hardE_sharp_of_factors {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) {G : Type} [Group G]
    [Finite G]
    (h : ∀ B : Subgroup G, B.IsSubnormal → ∀ (K : Subgroup B) [K.Normal],
      IsSimpleGroup (B ⧸ K) → (∃ a b : B ⧸ K, a * b ≠ b * a) →
        ∃ φ : alternatingGroup (Fin 5) →* B ⧸ K, Function.Injective φ) :
    HardE (1 + gamma) m d G :=
  HardE.of_compositionFactors one_add_gamma_nonneg (fun B hB K _ hs hna => by
    obtain ⟨φ, hφ⟩ := h B hB K hs hna
    exact hardE_sharp_of_simple hm hd φ hφ)

end DepthThree

#print axioms DepthThree.HardE.of_extension
#print axioms DepthThree.HardE.of_compositionFactors
#print axioms DepthThree.hardE_A5_sharp
#print axioms DepthThree.hardE_alternating_sharp
#print axioms DepthThree.hardE_perm_sharp
#print axioms DepthThree.hardE_sharp_of_factors
