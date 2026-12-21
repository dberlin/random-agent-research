import Mathlib
import Words
import Numeric
import Headline
import Local
import WordsLocal
import HeadlineLocal

/-!
# The wire bound for general groups

`Hard m d G` says that the nearly quadratic wire bound holds for the word problem of `G`, for
every predicate that is not constant on some coset of some perfect normal subgroup (`Sees`),
against depth-three circuits over `ZMod m` whose input wires read at most `d` letters.

* `hard_of_goodClass`, `hard_A5`: the bound of `HeadlineLocal.lean`, for any group with a good
  class of labels.
* `Hard.bound_of_hom`, `Hard.bound_of_factor`: transfer along a homomorphism and along a
  surjection.
* `Hard.of_abelian_kernel`, `Hard.of_solvable_kernel`: `Hard` lifts along a surjection with
  abelian, respectively solvable, kernel.
* `hard_of_isSolvable`: `Hard` holds vacuously for solvable groups.
* `Hard.of_normalClosure`: `Hard` passes from a perfect group `H` to a group `G` in which the
  normal closure of the image of `H` contains every perfect normal subgroup.
* `Hard.of_mulEquiv`, `Hard.of_extension`, `Hard.prod`: isomorphisms, extensions of finite
  groups, products of finite groups.
-/

namespace DepthThree

open scoped commutatorElement

/-- `f` is not constant on some left coset of some perfect normal subgroup of `G`. -/
def Sees {G : Type} [Group G] (f : G → Bool) : Prop :=
  ∃ R : Subgroup G, R.Normal ∧ ⁅R, R⁆ = R ∧ ∃ t : G, ∃ r ∈ R, ∃ r' ∈ R, f (t * r) ≠ f (t * r')

/-- The nearly quadratic wire bound holds for every predicate of `G` that is not constant on
some coset of some perfect normal subgroup, against depth-three circuits over `ZMod m` whose
input wires read at most `d` letters. -/
def Hard (m d : ℕ) (G : Type) [Group G] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : G → Bool, Sees f →
    ∀ Γ : GCircuit m (Fin n → G), Γ.Local d → (∀ w, Γ.out w = f (List.ofFn w).prod) →
      c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ)

/-! ### Elementary facts -/

theorem alpha_pos : 0 < alpha := by
  unfold alpha
  have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h : 0 < Real.logb (1 + Real.sqrt 2) 2 := Real.logb_pos (by linarith) (by norm_num)
  linarith

/-- The bound at length `k` implies the bound at every length `n` with `k ≤ n ≤ 4 k`, with the
constant divided by `16`. -/
theorem bound_transfer {c : ℝ} (hc : 0 < c) {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hn : n ≤ 4 * k) :
    c / 16 * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤
      c * (k : ℝ) ^ 2 / (Real.logb 2 k) ^ alpha := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hn' : (n:ℝ) ≤ 4 * k := by exact_mod_cast hn
  have hlk : 0 < Real.logb 2 k := Real.logb_pos (by norm_num) (by linarith)
  have hlkn : Real.logb 2 k ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hkn'
  refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hlk _)
    (Real.rpow_le_rpow hlk.le hlkn alpha_pos.le)
  have hsq : (n:ℝ) ^ 2 ≤ 16 * (k:ℝ) ^ 2 := by nlinarith
  calc c / 16 * (n:ℝ) ^ 2 ≤ c / 16 * (16 * (k:ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = c * (k:ℝ) ^ 2 := by ring

/-- Each output position of `Φ` depends on at most one input position. -/
def OneDep {ι ι' S S' : Type} (Φ : (ι' → S') → ι → S) : Prop :=
  ∀ p, ∃ o : Option ι', ∀ w w', (∀ p', o = some p' → w p' = w' p') → Φ w p = Φ w' p

theorem GCircuit.comap_local_oneDep {m : ℕ} {ι ι' S S' : Type} (Γ : GCircuit m (ι → S)) {d : ℕ}
    (hΓ : Γ.Local d) (Φ : (ι' → S') → ι → S) (hΦ : OneDep Φ) : (Γ.comap Φ).Local d := by
  choose σ hσ using hΦ
  exact GCircuit.comap_local_of Γ hΓ Φ σ hσ

theorem oneDep_const {ι ι' S S' : Type} (v : ι → S) : OneDep (fun (_ : ι' → S') => v) :=
  fun _ => ⟨none, fun _ _ _ => rfl⟩

theorem oneDep_read {ι ι' S S' : Type} (ψ : ι → S' → S) (e : ι → ι') :
    OneDep (fun (w : ι' → S') p => ψ p (w (e p))) :=
  fun p => ⟨some (e p), fun w w' h => by
    show ψ p (w (e p)) = ψ p (w' (e p))
    rw [h _ rfl]⟩

theorem OneDep.append {ι' S S' : Type} {a b : ℕ} {Φ : (ι' → S') → Fin a → S}
    {Ψ : (ι' → S') → Fin b → S} (hΦ : OneDep Φ) (hΨ : OneDep Ψ) :
    OneDep (fun w => Fin.append (Φ w) (Ψ w)) := by
  intro p
  induction p using Fin.addCases with
  | left i =>
    obtain ⟨o, ho⟩ := hΦ i
    exact ⟨o, fun w w' h => by simp only [Fin.append_left]; exact ho w w' h⟩
  | right i =>
    obtain ⟨o, ho⟩ := hΨ i
    exact ⟨o, fun w w' h => by simp only [Fin.append_right]; exact ho w w' h⟩

theorem prod_ofFn_inv_rev {G : Type} [Group G] : ∀ (k : ℕ) (a : Fin k → G),
    (List.ofFn (fun i : Fin k => (a i.rev)⁻¹)).prod = ((List.ofFn a).prod)⁻¹
  | 0, a => by simp
  | k + 1, a => by
    have ih := prod_ofFn_inv_rev k (fun i => a i.succ)
    rw [List.ofFn_succ_last, List.ofFn_succ (f := a), List.prod_append, List.prod_singleton,
      List.prod_cons, mul_inv_rev, ← ih]
    simp [Fin.rev_castSucc]

/-! ### Item 1: groups with a good class -/

/-- `headline_local` for any group with a good class of labels satisfying `SplitTwo`. -/
theorem bound_of_goodClass (m : ℕ) (hm : 2 ≤ m) (d : ℕ) (hd : 1 ≤ d) {G : Type} [Group G]
    {C : Set G} (hC : GoodClass G C) (hS : SplitTwo G C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : G → Bool,
      (∃ g g', f g ≠ f g') → ∀ Γ : GCircuit m (Fin n → G), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  have hℓ' : 1 ≤ localConst m d := localConst_pos hm hd
  have hℓ'r : (0:ℝ) < (localConst m d : ℕ) := by exact_mod_cast hℓ'
  have h96 : 0 < (96:ℝ) ^ alpha := Real.rpow_pos_of_pos (by norm_num) alpha
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀, c₀ = 4 ^ d * (2 * (pell d * 2 ^ d)) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ := eventually_log_sq' (32 * (c₀ + 8) + 2)
  refine ⟨1 / (16384 * (96:ℝ) ^ alpha * (localConst m d : ℕ)), by positivity, max n₁ m, ?_⟩
  intro n hn f hf Γ hloc hΓ
  have hmn : m ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hm.trans hmn
  obtain ⟨H, hlow, hup⟩ := exists_height n hn2
  have hk : (pell H : ℝ) < 96 * Real.logb 2 n := pell_lt_log n H hn2 hup
  have hk0 : (0:ℝ) < pell H := by exact_mod_cast pell_pos H
  have hE := hn₁ n ((le_max_left _ _).trans hn)
  have hkn : (32 * (c₀ + 8) + 2) * pell H ^ 2 + 2 ≤ n := by
    have h1 : (pell H : ℝ) ^ 2 ≤ (96 * Real.logb 2 n) ^ 2 := pow_le_pow_left₀ hk0.le hk.le 2
    have h2 : ((32 * (c₀ + 8) + 2 : ℕ) : ℝ) * (pell H : ℝ) ^ 2 + 2 ≤ n := by
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (32 * (c₀ + 8) + 2))
      linarith
    exact_mod_cast h2
  have hP : pell H * 2 ^ H ≤ pell H ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (two_pow_le_pell H)
  have hPpos : 0 < pell H * 2 ^ H := Nat.mul_pos (pell_pos H) (by positivity)
  have hk1 : pell H ≤ pell H ^ 2 := Nat.le_self_pow (by norm_num) _
  have hK1 : pell H ^ 2 ≤ (32 * (c₀ + 8) + 2) * pell H ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hq_hyp : 32 * (pell H * 2 ^ H) * (c₀ + 8) + 2 * (pell H * 2 ^ H) + 1 ≤ n := by
    calc 32 * (pell H * 2 ^ H) * (c₀ + 8) + 2 * (pell H * 2 ^ H) + 1
        = (32 * (c₀ + 8) + 2) * (pell H * 2 ^ H) + 1 := by ring
      _ ≤ (32 * (c₀ + 8) + 2) * pell H ^ 2 + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hP) 1
      _ ≤ n := by omega
  obtain ⟨q', hq, hc₀q, hnq', hnq, hqn⟩ := exists_q' n (pell H * 2 ^ H) c₀ hPpos hq_hyp
  have hW := wires_lower_local hm hC hS H d q' hd hmn hlow (by omega) hq hqn
    (by rw [← hc₀def]; exact hc₀q) hnq' f hf Γ hloc hΓ
  exact real_bound alpha rfl n H q' Γ.wires (localConst m d) hn2 hup hnq hW hℓ'

/-- A predicate that is not constant on a coset is not constant. -/
theorem Sees.nonconstant {G : Type} [Group G] {f : G → Bool} (hf : Sees f) :
    ∃ g g', f g ≠ f g' := by
  obtain ⟨R, -, -, t, r, -, r', -, hne⟩ := hf
  exact ⟨_, _, hne⟩

theorem hard_of_goodClass {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) {G : Type} [Group G] {C : Set G}
    (hC : GoodClass G C) (hS : SplitTwo G C) : Hard m d G := by
  obtain ⟨c, hc, n₀, h⟩ := bound_of_goodClass m hm d hd hC hS
  exact ⟨c, hc, n₀, fun n hn f hf Γ hloc hΓ => h n hn f hf.nonconstant Γ hloc hΓ⟩

theorem hard_A5 {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) : Hard m d (alternatingGroup (Fin 5)) :=
  hard_of_goodClass hm hd goodClass_A5 splitTwo_A5

/-! ### Item 2: translation by a homomorphism -/

/-- From `Hard m d H`: the bound for every group `G` receiving a homomorphism `φ` from `H` and
every predicate `f` of `G` such that `h ↦ f (t · φ h)` is seen, with constants that do not
depend on `G`, `φ`, `t`, `f`. -/
theorem Hard.bound_of_hom {m d : ℕ} {H : Type} [Group H] (hH : Hard m d H) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G] (φ : H →* G) (t : G)
      (f : G → Bool), Sees (fun h => f (t * φ h)) → ∀ Γ : GCircuit m (Fin n → G), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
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

/-- From `Hard m d Q`: the bound for every group `G` mapping onto `Q` and every predicate of `G`
of the form `g ∘ π` with `g` seen, with constants that do not depend on `G`, `π`, `g`. -/
theorem Hard.bound_of_factor {m d : ℕ} {Q : Type} [Group Q] (hQ : Hard m d Q) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (G : Type) [Group G] (π : G →* Q),
      Function.Surjective π → ∀ g : Q → Bool, Sees g → ∀ Γ : GCircuit m (Fin n → G),
        Γ.Local d → (∀ w, Γ.out w = g (π (List.ofFn w).prod)) →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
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

/-! ### Item 4: abelian kernel -/

/-- If `π : G → Q` is onto with abelian kernel and `f` is seen, then some predicate
`l ↦ f (c · [x, l])` factors through `π` as a seen predicate of `Q`. -/
theorem exists_commutator_factor {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (hπ : Function.Surjective π) (hab : ∀ a ∈ π.ker, ∀ b ∈ π.ker, a * b = b * a)
    (f : G → Bool) (hf : Sees f) :
    ∃ (c x : G) (g : Q → Bool), Sees g ∧ ∀ l : G, f (c * ⁅x, l⁆) = g (π l) := by
  obtain ⟨R, hRn, hRp, t, r₁, hr₁, r₂, hr₂, hne⟩ := hf
  have key : ∃ z ∈ R, ∃ x : G,
      (∀ l a, a ∈ π.ker → f (t * z * ⁅x, l * a⁆) = f (t * z * ⁅x, l⁆)) ∧
      ∃ b ∈ R, f (t * z * ⁅x, b⁆) ≠ f (t * z) := by
    by_cases ha : ∃ z ∈ R, ∃ r ∈ R, ∃ a ∈ π.ker, f (t * z * ⁅a, r⁆) ≠ f (t * z)
    · -- case (a): `x` in the kernel
      obtain ⟨z, hz, r, hr, a, ha, hne'⟩ := ha
      refine ⟨z, hz, a, fun l a' ha' => ?_, r, hr, hne'⟩
      have h1 : a' * a⁻¹ = a⁻¹ * a' := hab a' ha' a⁻¹ (inv_mem ha)
      have h2 : ⁅a, l * a'⁆ = ⁅a, l⁆ := by
        simp only [commutatorElement_def]
        calc a * (l * a') * a⁻¹ * (l * a')⁻¹ = a * l * (a' * a⁻¹) * a'⁻¹ * l⁻¹ := by group
          _ = a * l * (a⁻¹ * a') * a'⁻¹ * l⁻¹ := by rw [h1]
          _ = a * l * a⁻¹ * l⁻¹ := by group
      rw [h2]
    · -- case (b): `x` in `R`
      push Not at ha
      have hex : ∃ z ∈ R, ∃ x ∈ R, ∃ b ∈ R, f (t * z * ⁅x, b⁆) ≠ f (t * z) := by
        by_contra hcon
        push Not at hcon
        have hall : ∀ s ∈ ⁅R, R⁆, s ∈ R ∧ ∀ z ∈ R, f (t * z * s) = f (t * z) := by
          intro s hs
          rw [Subgroup.commutator_def] at hs
          induction hs using Subgroup.closure_induction with
          | mem s hs =>
            obtain ⟨x, hx, b, hb, rfl⟩ := hs
            exact ⟨hRp.le (Subgroup.commutator_mem_commutator hx hb),
              fun z hz => hcon z hz x hx b hb⟩
          | one => exact ⟨R.one_mem, fun z _ => by rw [mul_one]⟩
          | mul s₁ s₂ _ _ h₁ h₂ =>
            refine ⟨R.mul_mem h₁.1 h₂.1, fun z hz => ?_⟩
            have e : t * z * (s₁ * s₂) = t * (z * s₁) * s₂ := by group
            rw [e, h₂.2 (z * s₁) (R.mul_mem hz h₁.1), ← mul_assoc, h₁.2 z hz]
          | inv s _ h =>
            refine ⟨R.inv_mem h.1, fun z hz => ?_⟩
            have h' := h.2 (z * s⁻¹) (R.mul_mem hz (R.inv_mem h.1))
            have e : t * (z * s⁻¹) * s = t * z := by group
            rw [e, ← mul_assoc] at h'
            exact h'.symm
        have h1 := (hall r₁ (hRp.symm ▸ hr₁)).2 1 R.one_mem
        have h2 := (hall r₂ (hRp.symm ▸ hr₂)).2 1 R.one_mem
        rw [mul_one] at h1 h2
        exact hne (h1.trans h2.symm)
      obtain ⟨z, hz, x, hx, b, hb, hne'⟩ := hex
      refine ⟨z, hz, x, fun l a ha' => ?_, b, hb, hne'⟩
      have hx' : l * x * l⁻¹ ∈ R := hRn.conj_mem x hx l
      have ha'' : l * a * l⁻¹ ∈ π.ker :=
        (inferInstance : π.ker.Normal).conj_mem a ha' l
      have hc1 : ⁅x, l⁆ ∈ R := by
        have e : ⁅x, l⁆ = x * (l * x⁻¹ * l⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [e]
        exact R.mul_mem hx (hRn.conj_mem _ (R.inv_mem hx) l)
      have hc2 : ⁅l * a * l⁻¹, l * x * l⁻¹⁆ ∈ R := by
        rw [commutatorElement_def]
        exact R.mul_mem (hRn.conj_mem _ hx' _) (R.inv_mem hx')
      have h := ha (z * ⁅x, l⁆ * ⁅l * a * l⁻¹, l * x * l⁻¹⁆⁻¹)
        (R.mul_mem (R.mul_mem hz hc1) (R.inv_mem hc2)) (l * x * l⁻¹) hx' (l * a * l⁻¹) ha''
      have e1 : t * (z * ⁅x, l⁆ * ⁅l * a * l⁻¹, l * x * l⁻¹⁆⁻¹) * ⁅l * a * l⁻¹, l * x * l⁻¹⁆ =
          t * z * ⁅x, l⁆ := by group
      have e2 : t * (z * ⁅x, l⁆ * ⁅l * a * l⁻¹, l * x * l⁻¹⁆⁻¹) = t * z * ⁅x, l * a⁆ := by
        simp only [commutatorElement_def]; group
      rw [e1, e2] at h
      exact h.symm
  obtain ⟨z, hz, x, hinv, b, hb, hne'⟩ := key
  have hσ : ∀ q, π (Function.surjInv hπ q) = q := Function.surjInv_eq hπ
  have hfac : ∀ l, f (t * z * ⁅x, Function.surjInv hπ (π l)⁆) = f (t * z * ⁅x, l⁆) := by
    intro l
    have hk : l⁻¹ * Function.surjInv hπ (π l) ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, inv_mul_cancel]
    have h := hinv l _ hk
    rwa [mul_inv_cancel_left] at h
  refine ⟨t * z, x, fun q => f (t * z * ⁅x, Function.surjInv hπ q⁆), ?_, fun l => (hfac l).symm⟩
  refine ⟨R.map π, hRn.map π hπ, ?_, 1, π b, Subgroup.mem_map_of_mem π hb, 1, one_mem _, ?_⟩
  · rw [← Subgroup.map_commutator, hRp]
  · show f (t * z * ⁅x, Function.surjInv hπ (1 * π b)⁆) ≠
      f (t * z * ⁅x, Function.surjInv hπ (1 * 1)⁆)
    rw [one_mul, one_mul, hfac b]
    have h1 := hfac 1
    rw [map_one, commutatorElement_one_right, mul_one] at h1
    rw [h1]
    exact hne'

/-- The word `c·x, σ q₀, …, σ q_{k-1}, x⁻¹, (σ q_{k-1})⁻¹, …, (σ q₀)⁻¹, 1, …, 1`. -/
def commWord {G Q : Type} [Group G] (c x : G) (σ : Q → G) (k pad : ℕ) (w : Fin k → Q) :
    Fin (1 + k + 1 + k + pad) → G :=
  Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => c * x) (fun i => σ (w i)))
    (fun _ : Fin 1 => x⁻¹)) (fun i => (σ (w i.rev))⁻¹)) (fun _ : Fin pad => 1)

theorem commWord_oneDep {G Q : Type} [Group G] (c x : G) (σ : Q → G) (k pad : ℕ) :
    OneDep (commWord c x σ k pad) := by
  unfold commWord
  exact OneDep.append (OneDep.append (OneDep.append (OneDep.append (oneDep_const _)
    (oneDep_read (fun _ q => σ q) id)) (oneDep_const _))
    (oneDep_read (fun _ q => (σ q)⁻¹) Fin.rev)) (oneDep_const _)

theorem commWord_prod {G Q : Type} [Group G] (c x : G) (σ : Q → G) (k pad : ℕ)
    (w : Fin k → Q) :
    (List.ofFn (commWord c x σ k pad w)).prod = c * ⁅x, (List.ofFn (fun i => σ (w i))).prod⁆ := by
  unfold commWord
  rw [List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_fin_append]
  simp only [List.prod_append]
  have h1 := prod_ofFn_inv_rev k (fun i => σ (w i))
  have h2 : (List.ofFn (fun _ : Fin pad => (1:G))).prod = 1 := by simp
  have h3 : ∀ a : G, (List.ofFn (fun _ : Fin 1 => a)).prod = a := by intro a; simp
  rw [h1, h2, h3, h3, commutatorElement_def]
  group

/-- **`Hard` lifts along a surjection with abelian kernel.** -/
theorem Hard.of_abelian_kernel {m d : ℕ} {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (hπ : Function.Surjective π) (hab : ∀ a ∈ π.ker, ∀ b ∈ π.ker, a * b = b * a)
    (hQ : Hard m d Q) : Hard m d G := by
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
  exact (bound_transfer hc (by omega) (by omega) (by omega)).trans hres

/-! ### Item 5: solvable kernel -/

/-- The derived series of a subgroup `K` of `G`, as subgroups of `G`. -/
def dser {G : Type} [Group G] (K : Subgroup G) : ℕ → Subgroup G
  | 0 => K
  | i + 1 => ⁅dser K i, dser K i⁆

theorem dser_normal {G : Type} [Group G] (K : Subgroup G) [hK : K.Normal] :
    ∀ i, (dser K i).Normal
  | 0 => hK
  | i + 1 => by
    have := dser_normal K i
    show (⁅dser K i, dser K i⁆).Normal
    infer_instance

theorem dser_succ_le {G : Type} [Group G] (K : Subgroup G) (i : ℕ) :
    dser K (i + 1) ≤ dser K i :=
  Subgroup.commutator_le.2 (fun a ha b hb => by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb))

theorem dser_le {G : Type} [Group G] (K : Subgroup G) : ∀ i, dser K i ≤ K
  | 0 => le_rfl
  | i + 1 => (dser_succ_le K i).trans (dser_le K i)

theorem dser_map {G G' : Type} [Group G] [Group G'] (φ : G →* G') (K : Subgroup G) :
    ∀ i, dser (K.map φ) i = (dser K i).map φ
  | 0 => rfl
  | i + 1 => by
    show ⁅dser (K.map φ) i, dser (K.map φ) i⁆ = (⁅dser K i, dser K i⁆).map φ
    rw [dser_map φ K i, Subgroup.map_commutator]

theorem dser_eq_bot_of_isSolvable {G : Type} [Group G] (K : Subgroup G) [Group.IsSolvable K] :
    ∃ ℓ, dser K ℓ = ⊥ := by
  obtain ⟨ℓ, hℓ⟩ := (Group.isSolvable_def K).1 inferInstance
  refine ⟨ℓ, ?_⟩
  have h : ∀ i, (Subgroup.derivedSeries K i).map K.subtype = dser K i := by
    intro i
    induction i with
    | zero =>
      rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      rfl
    | succ i ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]
      rfl
  rw [← h ℓ, hℓ, Subgroup.map_bot]

/-- `Hard` lifts along a surjection whose kernel has a derived series reaching the trivial
group. -/
theorem Hard.of_dser_ker {m d : ℕ} (ℓ : ℕ) : ∀ {G Q : Type} [Group G] [Group Q] (π : G →* Q),
    Function.Surjective π → dser π.ker ℓ = ⊥ → Hard m d Q → Hard m d G := by
  induction ℓ with
  | zero =>
    intro G Q _ _ π hπ hℓ hQ
    refine Hard.of_abelian_kernel π hπ (fun a ha b hb => ?_) hQ
    have hk : π.ker = ⊥ := hℓ
    rw [hk, Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  | succ ℓ ih =>
    intro G Q _ _ π hπ hℓ hQ
    have hN : (dser π.ker ℓ).Normal := dser_normal π.ker ℓ
    have hNle : dser π.ker ℓ ≤ π.ker := dser_le π.ker ℓ
    have hcomm : ⁅dser π.ker ℓ, dser π.ker ℓ⁆ = ⊥ := hℓ
    have hQ' : Hard m d (G ⧸ dser π.ker ℓ) := by
      refine ih (QuotientGroup.lift (dser π.ker ℓ) π hNle)
        (QuotientGroup.lift_surjective_of_surjective _ π hπ hNle) ?_ hQ
      rw [QuotientGroup.ker_lift, dser_map, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    refine Hard.of_abelian_kernel (QuotientGroup.mk' (dser π.ker ℓ))
      (QuotientGroup.mk'_surjective _) (fun a ha b hb => ?_) hQ'
    rw [QuotientGroup.ker_mk'] at ha hb
    have h1 : ⁅a, b⁆ ∈ ⁅dser π.ker ℓ, dser π.ker ℓ⁆ := Subgroup.commutator_mem_commutator ha hb
    rw [hcomm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1

/-- **`Hard` lifts along a surjection with solvable kernel.** -/
theorem Hard.of_solvable_kernel {m d : ℕ} {G Q : Type} [Group G] [Group Q] (π : G →* Q)
    (hπ : Function.Surjective π) [Group.IsSolvable π.ker] (hQ : Hard m d Q) : Hard m d G := by
  obtain ⟨ℓ, hℓ⟩ := dser_eq_bot_of_isSolvable π.ker
  exact Hard.of_dser_ker ℓ π hπ hℓ hQ

/-! ### Item 6: solvable groups -/

/-- A perfect normal subgroup of a solvable group is trivial, so no predicate of a solvable
group is seen and `Hard` holds vacuously. -/
theorem not_sees_of_isSolvable {G : Type} [Group G] [Group.IsSolvable G] (f : G → Bool) :
    ¬ Sees f := by
  rintro ⟨R, -, hRp, t, r, hr, r', hr', hne⟩
  obtain ⟨ℓ, hℓ⟩ := (Group.isSolvable_def G).1 inferInstance
  have h : ∀ i, R ≤ Subgroup.derivedSeries G i := by
    intro i
    induction i with
    | zero => exact le_top
    | succ i ih =>
      rw [Subgroup.derivedSeries_succ]
      exact hRp.ge.trans (Subgroup.commutator_mono ih ih)
  have hbot : R = ⊥ := by
    rw [eq_bot_iff, ← hℓ]
    exact h ℓ
  rw [hbot, Subgroup.mem_bot] at hr hr'
  exact hne (by rw [hr, hr'])

theorem hard_of_isSolvable {m d : ℕ} {G : Type} [Group G] [Group.IsSolvable G] : Hard m d G :=
  ⟨1, one_pos, 0, fun _ _ f hf => absurd hf (not_sees_of_isSolvable f)⟩

/-! ### Item 7: normal closure -/

/-- **`Hard` passes from a perfect group `H` to any group `G` in which the normal closure of
the image of `H` contains every perfect normal subgroup.** -/
theorem Hard.of_normalClosure {m d : ℕ} {H G : Type} [Group H] [Group G] (hH : Hard m d H)
    (hperf : ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ = ⊤) (φ : H →* G)
    (hφ : ∀ R : Subgroup G, R.Normal → ⁅R, R⁆ = R →
      R ≤ Subgroup.normalClosure (φ.range : Set G)) : Hard m d G := by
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

theorem Hard.of_mulEquiv {m d : ℕ} {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (hG : Hard m d G) : Hard m d H :=
  Hard.of_abelian_kernel e.symm.toMonoidHom e.symm.surjective (fun a ha b _ => by
    have ha' : a = 1 := (MulEquiv.map_eq_one_iff e.symm).1 (MonoidHom.mem_ker.1 ha)
    rw [ha', one_mul, mul_one]) hG

/-! ### Item 9: extensions of finite groups -/

/-- In a finite group the derived series of a subgroup stabilises. -/
theorem exists_dser_stable {G : Type} [Group G] [Finite G] (N : Subgroup G) :
    ∃ i, dser N (i + 1) = dser N i := by
  have anti : Antitone (dser N) := antitone_nat_of_succ_le (dser_succ_le N)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (dser N)
  wlog h : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)
  exact ⟨i, le_antisymm (dser_succ_le N i) (heq.le.trans (anti h))⟩

/-- **`Hard` for an extension of finite groups.** -/
theorem Hard.of_extension {m d : ℕ} {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : Hard m d N) (hQ : Hard m d (G ⧸ N)) : Hard m d G := by
  obtain ⟨i, hi⟩ := exists_dser_stable N
  obtain ⟨P, hPdef⟩ : ∃ P, P = dser N i := ⟨_, rfl⟩
  have hPp : ⁅P, P⁆ = P := by rw [hPdef]; exact hi
  have hPN : P ≤ N := by rw [hPdef]; exact dser_le N i
  have hPn : P.Normal := by rw [hPdef]; exact dser_normal N i
  have hGP : Hard m d (G ⧸ P) := by
    have hle : P ≤ (QuotientGroup.mk' N).ker := by rw [QuotientGroup.ker_mk']; exact hPN
    refine Hard.of_dser_ker i (QuotientGroup.lift P (QuotientGroup.mk' N) hle)
      (QuotientGroup.lift_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective N) hle) ?_ hQ
    rw [QuotientGroup.ker_lift, dser_map, QuotientGroup.ker_mk', ← hPdef,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  obtain ⟨c₁, hc₁, n₁, h₁⟩ := hN.bound_of_hom
  obtain ⟨c₂, hc₂, n₂, h₂⟩ := hGP.bound_of_factor
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max n₁ n₂, fun n hn f hf Γ hloc hΓ => ?_⟩
  have hmono : ∀ c' : ℝ, min c₁ c₂ ≤ c' →
      min c₁ c₂ * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤
        c' * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha := by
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
theorem Hard.prod {m d : ℕ} {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (hG : Hard m d G) (hH : Hard m d H) : Hard m d (G × H) := by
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
  exact Hard.of_extension (MonoidHom.snd G H).ker (hG.of_mulEquiv e1) (hH.of_mulEquiv e2)

end DepthThree

#print axioms DepthThree.bound_of_goodClass
#print axioms DepthThree.hard_A5
#print axioms DepthThree.Hard.bound_of_hom
#print axioms DepthThree.Hard.bound_of_factor
#print axioms DepthThree.Hard.of_abelian_kernel
#print axioms DepthThree.Hard.of_solvable_kernel
#print axioms DepthThree.hard_of_isSolvable
#print axioms DepthThree.Hard.of_normalClosure
#print axioms DepthThree.Hard.of_mulEquiv
#print axioms DepthThree.Hard.of_extension
#print axioms DepthThree.Hard.prod
