import Mathlib
import Rectangle
import Cylinder
import Local

/-!
# The engine

`engine` is the circuit argument in its general form.  A circuit of depth at most three over
`ZMod m` is run on a family of inputs `w x z`, indexed by a label `x` of `k` bits and by `h`
parties `z l` of `k * q` buffer bits each.  Every input wire is either a *row wire*, whose value
does not depend on the buffers, or does not depend on `x` and misses one whole party.  If the top
residue is nonzero exactly when `x` is the masked generalized-inner-product label of the buffers,
and there are few row wires, then `2 ^ k` is small compared with the number of wires entering the
top gate.
-/

namespace DepthThree

open Finset

/-! ### Arithmetic -/

theorem two_mul_pow_le (M : ℕ) (hM : 1 ≤ M) : 2 * M ^ M ≤ (M + 1) ^ M := by
  have key : ∀ n, M ^ (n + 1) + (n + 1) * M ^ n ≤ (M + 1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : (M + 1) * (M ^ (n + 1) + (n + 1) * M ^ n) =
          M ^ (n + 1 + 1) + (n + 1 + 1) * M ^ (n + 1) + (n + 1) * M ^ n := by ring
      calc M ^ (n + 1 + 1) + (n + 1 + 1) * M ^ (n + 1)
          ≤ (M + 1) * (M ^ (n + 1) + (n + 1) * M ^ n) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (M + 1) * (M + 1) ^ (n + 1) := Nat.mul_le_mul_left _ ih
        _ = (M + 1) ^ (n + 1 + 1) := by ring
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have h := key n
  have e : (n + 1) ^ (n + 1) + (n + 1) * (n + 1) ^ n = 2 * (n + 1) ^ (n + 1) := by ring
  rw [e] at h
  exact h

/-- With `N = 2 ^ (h - 1) ≥ 2`: if `X ≤ 2 ^ s` and `N (N - 1) s ≤ A` then
`X ^ N (N - 1) ^ A ≤ N ^ A`. -/
theorem engine_arith {N s A X : ℕ} (hN : 2 ≤ N) (hX : X ≤ 2 ^ s) (hA : N * (N - 1) * s ≤ A) :
    X ^ N * (N - 1) ^ A ≤ N ^ A := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [Nat.add_sub_cancel] at hA ⊢
  obtain ⟨r, rfl⟩ : ∃ r, A = (M + 1) * M * s + r := ⟨A - (M + 1) * M * s, by omega⟩
  have hb := two_mul_pow_le M hM
  calc X ^ (M + 1) * M ^ ((M + 1) * M * s + r)
      ≤ (2 ^ s) ^ (M + 1) * M ^ ((M + 1) * M * s + r) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
    _ = (2 * M ^ M) ^ ((M + 1) * s) * M ^ r := by ring
    _ ≤ ((M + 1) ^ M) ^ ((M + 1) * s) * (M + 1) ^ r :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left (by omega) _)
    _ = (M + 1) ^ ((M + 1) * M * s + r) := by ring

/-! ### Additive splittings -/

section Split

variable {𝒳 𝒵 R : Type} [CommRing R]

/-- On `E`, `f x z` is a function of `x` plus a function of `z`. -/
def GSplit (x₀ : 𝒳) (z₁ : 𝒵) (E : Finset 𝒵) (f : 𝒳 → 𝒵 → R) : Prop :=
  ∀ x, ∀ z ∈ E, f x z + f x₀ z₁ = f x z₁ + f x₀ z

theorem GSplit.ofX {x₀ : 𝒳} {z₁ : 𝒵} {E : Finset 𝒵} {f : 𝒳 → 𝒵 → R}
    (H : ∀ x, ∀ z ∈ E, f x z = f x z₁) : GSplit x₀ z₁ E f := by
  intro x z hz
  rw [H x z hz, H x₀ z hz]

theorem GSplit.ofZ {x₀ : 𝒳} {z₁ : 𝒵} {E : Finset 𝒵} {f : 𝒳 → 𝒵 → R}
    (H : ∀ x z, f x z = f x₀ z) : GSplit x₀ z₁ E f := by
  intro x z _
  rw [H x z, H x z₁]
  ring

theorem GSplit.const {x₀ : 𝒳} {z₁ : 𝒵} {E : Finset 𝒵} (c : R) :
    GSplit x₀ z₁ E (fun _ _ => c) := by
  intro x z _
  rfl

theorem GSplit.add {x₀ : 𝒳} {z₁ : 𝒵} {E : Finset 𝒵} {f f' : 𝒳 → 𝒵 → R}
    (H : GSplit x₀ z₁ E f) (H' : GSplit x₀ z₁ E f') :
    GSplit x₀ z₁ E (fun x z => f x z + f' x z) := by
  intro x z hz
  have a1 := H x z hz
  have a2 := H' x z hz
  linear_combination a1 + a2

theorem GSplit.sum {x₀ : 𝒳} {z₁ : 𝒵} {E : Finset 𝒵} {ι : Type} (S : Finset ι)
    (F : ι → 𝒳 → 𝒵 → R) (hF : ∀ e ∈ S, GSplit x₀ z₁ E (F e)) :
    GSplit x₀ z₁ E (fun x z => ∑ e ∈ S, F e x z) := by
  intro x z hz
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e he => hF e he x z hz)

theorem GSplit.eq {x₀ : 𝒳} {z₁ : 𝒵} {E : Finset 𝒵} {f : 𝒳 → 𝒵 → R} (H : GSplit x₀ z₁ E f)
    (x : 𝒳) {z : 𝒵} (hz : z ∈ E) : f x z = (f x z₁ - f x₀ z₁) + f x₀ z := by
  have a1 := H x z hz
  linear_combination a1

end Split

/-! ### The diagonal matrix -/

/-- A diagonal matrix that is a sum of a row term, a column term and `nMW` functions of sums of a
row residue and a column residue has few rows. -/
theorem diag_of_gsplit {m : ℕ} [NeZero m] {X : Type} [Fintype X] {nM nMW : ℕ}
    (mwSrc : Fin nMW → Fin nM) (mwFn : Fin nMW → ZMod m → ZMod m)
    (ma mb : Fin nM → X → ZMod m) (TA TB : X → ZMod m) (top : X → X → ZMod m)
    (htop : ∀ x y, top x y =
      TA x + TB y + ∑ e : Fin nMW, mwFn e (ma (mwSrc e) x + mb (mwSrc e) y))
    (hdiag : ∀ x y, top x y ≠ 0 ↔ x = y) :
    2 ^ Fintype.card X ≤ m ^ (nMW * m + 2) := by
  classical
  let u : (Fin nMW × ZMod m) ⊕ Bool → X → ZMod m := fun i x =>
    match i with
    | Sum.inl (e, ρ) => if ma (mwSrc e) x = ρ then 1 else 0
    | Sum.inr false => TA x
    | Sum.inr true => 1
  let v : (Fin nMW × ZMod m) ⊕ Bool → X → ZMod m := fun i y =>
    match i with
    | Sum.inl (e, ρ) => mwFn e (ρ + mb (mwSrc e) y)
    | Sum.inr false => 1
    | Sum.inr true => TB y
  have huv : ∀ x y, ∑ i, u i x * v i y = top x y := by
    intro x y
    rw [htop, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    have h1 : ∀ e : Fin nMW, ∑ ρ : ZMod m, u (Sum.inl (e, ρ)) x * v (Sum.inl (e, ρ)) y =
        mwFn e (ma (mwSrc e) x + mb (mwSrc e) y) := by
      intro e
      simp only [u, v, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl (fun e _ => h1 e)]
    simp only [u, v]
    ring
  have key := diagonal_bound u v
    (fun x y hxy => by
      rw [huv]
      by_contra h
      exact hxy ((hdiag x y).1 h))
    (fun x => by
      rw [huv]
      exact (hdiag x x).2 rfl)
  have hcard : Fintype.card ((Fin nMW × ZMod m) ⊕ Bool) = nMW * m + 2 := by
    simp [ZMod.card]
  rwa [hcard, ZMod.card] at key

theorem exists_large_fiber_fin {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
    (f : α → β) :
    ∃ a₀ : α, Fintype.card α ≤ Fintype.card β * (univ.filter (fun a => f a = f a₀)).card := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a₁⟩ := ‹Nonempty α›
  have hsum : Fintype.card α = ∑ y : β, (univ.filter (fun a => f a = y)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hle : ∀ y ∈ (univ : Finset β),
      Fintype.card β * (univ.filter (fun a => f a = y)).card ≤ Fintype.card α := by
    intro y _
    by_cases hy : ∃ a, f a = y
    · obtain ⟨a, rfl⟩ := hy
      exact (hcon a).le
    · have : (univ.filter (fun a => f a = y)) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro a _ ha
        exact hy ⟨a, ha⟩
      simp [this]
  have hlt : ∑ y : β, Fintype.card β * (univ.filter (fun a => f a = y)).card <
      ∑ _y : β, Fintype.card α :=
    Finset.sum_lt_sum hle ⟨f a₁, Finset.mem_univ _, hcon a₁⟩
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-! ### The engine -/

/-- **Engine.**  `Γ` is a circuit of depth at most three over `ZMod m` whose input wires carry
arbitrary functions of the input.  On the family `w x z` (label `x`, `h ≥ 2` parties `z l`), the
wires in `R` do not depend on `z`, every other input wire depends neither on `x` nor on one whole
party, and the top residue is nonzero exactly when `x` is the masked label of `z`.  If

`2 ^ (h-1) (2 ^ (h-1) - 1) (⌈log₂ m⌉ h |R| + k) + #dead ≤ (a + 1) q`

then `2 ^ k ≤ (#{S ⊆ [k] : |S| ≤ a} + 1) ⌈log₂ m⌉ (m · nMW + 2)`. -/
theorem engine {m : ℕ} (hm : 2 ≤ m) {Ω : Type} (Γ : GCircuit m Ω) {h k q a : ℕ} (hh : 2 ≤ h)
    (alive : Fin k → Fin q → Bool)
    (w : (Fin k → Bool) → (Fin h → Fin k → Fin q → Bool) → Ω)
    (R : Finset (Fin Γ.nIW))
    (hrow : ∀ e ∈ R, ∀ x z z', Γ.iwFn e (w x z) = Γ.iwFn e (w x z'))
    (hcol : ∀ e, e ∉ R → ∃ l : Fin h, ∀ x x' z u,
      Γ.iwFn e (w x (Function.update z l u)) = Γ.iwFn e (w x' z))
    (hdiag : ∀ x z, Γ.topRes (w x z) ≠ 0 ↔ x = glabel alive z)
    (hE : 2 ^ (h - 1) * (2 ^ (h - 1) - 1) * (Nat.clog 2 m * (h * R.card) + k) + deadCount alive
      ≤ (a + 1) * q) :
    2 ^ k ≤ (smallSets k a + 1) * (Nat.clog 2 m * (m * Γ.nMW + 2)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hmℓ : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  let x₀ : Fin k → Bool := fun _ => false
  -- the party missed by a column wire
  have hcol' : ∀ e : Fin Γ.nIW, ∃ l : Fin h, e ∉ R → ∀ x x' z u,
      Γ.iwFn e (w x (Function.update z l u)) = Γ.iwFn e (w x' z) := by
    intro e
    by_cases he : e ∈ R
    · exact ⟨⟨0, by omega⟩, fun h' => absurd he h'⟩
    · obtain ⟨l, hl⟩ := hcol e he
      exact ⟨l, fun _ => hl⟩
  choose pe hpe using hcol'
  have hcx : ∀ e, e ∉ R → ∀ x z, Γ.iwFn e (w x z) = Γ.iwFn e (w x₀ z) := by
    intro e he x z
    have := hpe e he x x₀ z (z (pe e))
    rwa [Function.update_eq_self] at this
  -- touched bottom gates
  let T : Finset (Fin Γ.nB) := univ.filter (fun j => ∃ e ∈ R, Γ.iwDst e = Sum.inl j)
  have hT : T.card ≤ R.card := by
    rw [← Finset.card_image_of_injective T
      (Sum.inl_injective : Function.Injective (Sum.inl : Fin Γ.nB → Fin Γ.nB ⊕ Fin Γ.nM ⊕ Unit))]
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := R) (f := Γ.iwDst))
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨e, he1, he2⟩ := (Finset.mem_filter.1 hj).2
    exact Finset.mem_image.2 ⟨e, he1, he2⟩
  -- the column part of a bottom residue, party by party
  let F : Fin Γ.nB → Fin h → (Fin h → Fin k → Fin q → Bool) → ZMod m := fun j l z =>
    ∑ e : Fin Γ.nIW,
      if Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l then Γ.iwFn e (w x₀ z) else 0
  have hFupd : ∀ j l z u, F j l (Function.update z l u) = F j l z := by
    intro j l z u
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hc : Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l
    · rw [ite_eq_left hc, ite_eq_left hc]
      obtain ⟨-, heR, rfl⟩ := hc
      exact hpe e heR x₀ x₀ z u
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hbot : ∀ j x z, Γ.botRes (w x z) j =
      (∑ e : Fin Γ.nIW, if Γ.iwDst e = Sum.inl j ∧ e ∈ R then Γ.iwFn e (w x z) else 0) +
        ∑ l, F j l z := by
    intro j x z
    have h1 : ∑ l, F j l z = ∑ e : Fin Γ.nIW,
        if Γ.iwDst e = Sum.inl j ∧ e ∉ R then Γ.iwFn e (w x₀ z) else 0 := by
      show ∑ l, ∑ e : Fin Γ.nIW,
        (if Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l then Γ.iwFn e (w x₀ z) else 0) = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hA : Γ.iwDst e = Sum.inl j ∧ e ∉ R
      · rw [ite_eq_left hA]
        have : ∀ l, (Γ.iwDst e = Sum.inl j ∧ e ∉ R ∧ pe e = l) ↔ pe e = l :=
          fun l => ⟨fun hl => hl.2.2, fun hl => ⟨hA.1, hA.2, hl⟩⟩
        simp only [this]
        rw [Finset.sum_ite_eq]
        simp
      · rw [ite_eq_right hA]
        refine Finset.sum_eq_zero (fun l _ => ?_)
        rw [ite_eq_right (fun hl => hA ⟨hl.1, hl.2.1⟩)]
    rw [h1, ← Finset.sum_add_distrib]
    unfold GCircuit.botRes
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hd : Γ.iwDst e = Sum.inl j
    · by_cases hR : e ∈ R
      · simp [hd, hR]
      · simp [hd, hR, hcx e hR x z]
    · simp [hd]
  -- the popular fibre
  have : Nonempty (Fin h → Fin k → Fin q → Bool) := ⟨fun _ _ _ => false⟩
  obtain ⟨z₁, hz₁⟩ := exists_large_fiber_fin
    (fun (z : Fin h → Fin k → Fin q → Bool) (p : {j // j ∈ T} × Fin h) => F p.1.1 p.2 z)
  let c : Fin h → (Fin h → Fin k → Fin q → Bool) → Prop :=
    fun l z => ∀ j ∈ T, F j l z = F j l z₁
  have hc : ∀ l z u, c l (Function.update z l u) ↔ c l z := by
    intro l z u
    simp only [c, hFupd]
  have hEeq : (univ.filter (fun z : Fin h → Fin k → Fin q → Bool =>
      (fun (p : {j // j ∈ T} × Fin h) => F p.1.1 p.2 z) =
        (fun (p : {j // j ∈ T} × Fin h) => F p.1.1 p.2 z₁))) =
      univ.filter (fun z => ∀ l, c l z) := by
    refine Finset.filter_congr (fun z _ => ?_)
    constructor
    · intro hz l j hj
      exact congrFun hz (⟨j, hj⟩, l)
    · intro hz
      funext p
      exact hz p.2 p.1.1 p.1.2
  rw [hEeq] at hz₁
  have hcardZ : Fintype.card (Fin h → Fin k → Fin q → Bool) = 2 ^ (h * (k * q)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← pow_mul, ← pow_mul]
    ring_nf
  have hcardT : Fintype.card ({j // j ∈ T} × Fin h → ZMod m) = m ^ (T.card * h) := by
    simp [ZMod.card]
  rw [hcardZ, hcardT] at hz₁
  -- many labels on the fibre
  have hN : 2 ≤ 2 ^ (h - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : m ^ (T.card * h) * 2 ^ k ≤ 2 ^ (Nat.clog 2 m * (h * R.card) + k) := by
    calc m ^ (T.card * h) * 2 ^ k ≤ (2 ^ Nat.clog 2 m) ^ (T.card * h) * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmℓ _)
      _ = 2 ^ (Nat.clog 2 m * (T.card * h) + k) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _
            (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hT)) _)
  have hD : (m ^ (T.card * h) * 2 ^ k) ^ 2 ^ (h - 1) *
      (2 ^ (h - 1) - 1) ^ ((a + 1) * q - deadCount alive) ≤
        (2 ^ (h - 1)) ^ ((a + 1) * q - deadCount alive) :=
    engine_arith hN hX (by omega)
  have hcyl := cylinder_labels (a := a) (by omega : 1 ≤ h) alive c hc hz₁ hD
  -- the diagonal matrix
  set E : Finset (Fin h → Fin k → Fin q → Bool) := univ.filter (fun z => ∀ l, c l z) with hEdef
  set Tset : Finset (Fin k → Bool) := E.image (glabel alive) with hTdef
  have hch : ∀ y : {y // y ∈ Tset}, ∃ z, z ∈ E ∧ glabel alive z = y.1 := by
    intro y
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 y.2
    exact ⟨z, hz, hzy⟩
  choose zσ hzσ using hch
  have hcE : ∀ z ∈ E, ∀ l, c l z := fun z hz => (Finset.mem_filter.1 hz).2
  have hbotT : ∀ j ∈ T, ∀ x, ∀ z ∈ E, Γ.botRes (w x z) j = Γ.botRes (w x z₁) j := by
    intro j hj x z hz
    rw [hbot, hbot]
    congr 1
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases hA : Γ.iwDst e = Sum.inl j ∧ e ∈ R
      · rw [ite_eq_left hA, ite_eq_left hA]
        exact hrow e hA.2 x z z₁
      · rw [ite_eq_right hA, ite_eq_right hA]
    · exact Finset.sum_congr rfl (fun l _ => hcE z hz l j hj)
  have hbotU : ∀ j, j ∉ T → ∀ x z, Γ.botRes (w x z) j = Γ.botRes (w x₀ z) j := by
    intro j hj x z
    unfold GCircuit.botRes
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hd : Γ.iwDst e = Sum.inl j
    · rw [ite_eq_left hd, ite_eq_left hd]
      refine hcx e (fun heR => hj ?_) x z
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, heR, hd⟩
    · rw [ite_eq_right hd, ite_eq_right hd]
  have hsIW : ∀ (D : Fin Γ.nIW → Prop) [DecidablePred D], GSplit x₀ z₁ E
      (fun x z => ∑ e : Fin Γ.nIW, if D e then Γ.iwFn e (w x z) else 0) := by
    intro D _
    refine GSplit.sum _ _ (fun e _ => ?_)
    by_cases hDe : D e
    · simp only [ite_eq_left hDe]
      by_cases heR : e ∈ R
      · exact GSplit.ofX (fun x z _ => hrow e heR x z z₁)
      · exact GSplit.ofZ (fun x z => hcx e heR x z)
    · simp only [ite_eq_right hDe]
      exact GSplit.const 0
  have hsBW : ∀ (D : Fin Γ.nBW → Prop) [DecidablePred D], GSplit x₀ z₁ E
      (fun x z => ∑ e : Fin Γ.nBW,
        if D e then Γ.bwFn e (Γ.botRes (w x z) (Γ.bwSrc e)) else 0) := by
    intro D _
    refine GSplit.sum _ _ (fun e _ => ?_)
    by_cases hDe : D e
    · simp only [ite_eq_left hDe]
      by_cases hj : Γ.bwSrc e ∈ T
      · exact GSplit.ofX (fun x z hz => by rw [hbotT _ hj x z hz])
      · exact GSplit.ofZ (fun x z => by rw [hbotU _ hj x z])
    · simp only [ite_eq_right hDe]
      exact GSplit.const 0
  have hmid : ∀ v, GSplit x₀ z₁ E (fun x z => Γ.midRes (w x z) v) := by
    intro v
    unfold GCircuit.midRes
    exact (hsIW _).add (hsBW _)
  have htopL : GSplit x₀ z₁ E (fun x z => Γ.topLow (w x z)) := by
    unfold GCircuit.topLow
    exact ((hsIW _).add (hsBW _)).add (GSplit.const _)
  have hfin := diag_of_gsplit (X := {y // y ∈ Tset}) Γ.mwSrc Γ.mwFn
    (fun v x => Γ.midRes (w x.1 z₁) v - Γ.midRes (w x₀ z₁) v)
    (fun v y => Γ.midRes (w x₀ (zσ y)) v)
    (fun x => Γ.topLow (w x.1 z₁) - Γ.topLow (w x₀ z₁))
    (fun y => Γ.topLow (w x₀ (zσ y)))
    (fun x y => Γ.topRes (w x.1 (zσ y)))
    (fun x y => by
      have e1 : Γ.topLow (w x.1 (zσ y)) =
          (Γ.topLow (w x.1 z₁) - Γ.topLow (w x₀ z₁)) + Γ.topLow (w x₀ (zσ y)) :=
        htopL.eq x.1 (hzσ y).1
      have e2 : ∀ v, Γ.midRes (w x.1 (zσ y)) v =
          (Γ.midRes (w x.1 z₁) v - Γ.midRes (w x₀ z₁) v) + Γ.midRes (w x₀ (zσ y)) v :=
        fun v => (hmid v).eq x.1 (hzσ y).1
      unfold GCircuit.topRes
      rw [e1]
      congr 1
      exact Finset.sum_congr rfl (fun e _ => by rw [e2]))
    (fun x y => by
      rw [hdiag, (hzσ y).2]
      exact ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩)
  rw [Fintype.card_coe] at hfin
  have h2 : 2 ^ Tset.card ≤ 2 ^ (Nat.clog 2 m * (m * Γ.nMW + 2)) := by
    calc 2 ^ Tset.card ≤ m ^ (Γ.nMW * m + 2) := hfin
      _ ≤ (2 ^ Nat.clog 2 m) ^ (Γ.nMW * m + 2) := Nat.pow_le_pow_left hmℓ _
      _ = 2 ^ (Nat.clog 2 m * (Γ.nMW * m + 2)) := (pow_mul _ _ _).symm
      _ = _ := by rw [Nat.mul_comm Γ.nMW m]
  have h3 : Tset.card ≤ Nat.clog 2 m * (m * Γ.nMW + 2) :=
    (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  exact hcyl.trans (Nat.mul_le_mul_left _ h3)

end DepthThree

#print axioms DepthThree.engine
