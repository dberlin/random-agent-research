module

public import Thm12_Rank
public import Thm12_Anti

/-!
# Theorem 12: the polar form and its kernel

For `k = 2` the derivative form `Thm6S.Zf` is the polar form
`Z(x,y) = ∑_l (a_l·x)(b_l·y) + (a_l·y)(b_l·x)` of the quadratic part
(`Thm12.zf_two`), its uniform bias is the relative size of its kernel
(`Thm12.bias_eq_ker`), and the characters of the coordinates
`(i,k) ↦ Z(u_i, e_k)` are the bilinear forms `Thm12.bilU u w`
(`Thm12.char_X`), whose vanishing locus is small (`Thm12.card_ker_bil`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6S

variable {d : ℕ}

/-! ### Pairs -/

/-- A pair of vectors as a tuple. -/
def pv (x y : Vec d) : Fin 2 → Vec d := Fin.cons x (Fin.cons y Fin.elim0)

@[simp] theorem pv_zero (x y : Vec d) : pv x y 0 = x := rfl

@[simp] theorem pv_one (x y : Vec d) : pv x y 1 = y := rfl

theorem pv_eta (h : Fin 2 → Vec d) : pv (h 0) (h 1) = h := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => j.elim0) j

theorem sum_perm_two {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  have h : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [h, sum_pair (by decide)]

/-- The polar form of a product of two linear forms. -/
def pol (a b x y : Vec d) : ZMod 2 := (a ⬝ᵥ x) * (b ⬝ᵥ y) + (a ⬝ᵥ y) * (b ⬝ᵥ x)

theorem pol_comm (a b x y : Vec d) : pol a b x y = pol x y a b := by
  unfold pol
  rw [dotProduct_comm a x, dotProduct_comm b y, dotProduct_comm a y, dotProduct_comm b x]
  ring

/-- The derivative form in two slots is the polar form. -/
theorem zf_two {w' : ℕ} (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) (x y : Vec d) :
    Zf μ Act (pv x y) = ∑ l ∈ Act, pol (μ l 0) (μ l 1) x y := by
  unfold Zf
  refine sum_congr rfl fun l _ => ?_
  rw [sum_perm_two]
  unfold pol
  congr 1
  · rw [Fin.prod_univ_two]
    simp
  · rw [Fin.prod_univ_two]
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-! ### The kernel -/

variable {w' : ℕ}

/-- The kernel of the polar form. -/
def kerZ (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) : Finset (Vec d) :=
  univ.filter fun x => ∀ y, Zf μ Act (pv x y) = 0

/-- The row of the polar form at `x`. -/
def rowZ (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) (x : Vec d) : Vec d :=
  coef1 (contr (Zf μ Act) x)

theorem rowZ_dot (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) (x y : Vec d) :
    rowZ μ Act x ⬝ᵥ y = Zf μ Act (pv x y) := by
  have hB : IsML (contr (Zf μ Act) x) := (isML_Zf μ Act).contr x
  have := hB.eval1 (Fin.cons y Fin.elim0)
  simp only [Fin.cons_zero] at this
  rw [rowZ, ← this]
  rfl

/-- Membership in the kernel is tested on the basis. -/
theorem mem_kerZ_iff (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) (x : Vec d) :
    x ∈ kerZ μ Act ↔ ∀ k : Fin d, Zf μ Act (pv x (Pi.single k 1)) = 0 := by
  constructor
  · intro hx k
    exact (mem_filter.mp hx).2 _
  · intro hk
    refine mem_filter.mpr ⟨mem_univ _, fun y => ?_⟩
    have hz : rowZ μ Act x = 0 := by
      funext k
      have := hk k
      rw [← rowZ_dot, dotProduct_single, mul_one] at this
      exact this
    rw [← rowZ_dot, hz, zero_dotProduct]

/-- **The uniform bias of the polar form is the relative size of its kernel.** -/
theorem bias_eq_ker (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) :
    bias (fun v : Vec d => v) (Zf μ Act) = (kerZ μ Act).card / 2 ^ d := by
  rw [bias_succ]
  have key : ∀ x : Vec d, bias (fun v : Vec d => v) (contr (Zf μ Act) x) =
      if x ∈ kerZ μ Act then (1 : ℝ) else 0 := by
    intro x
    have hB : IsML (contr (Zf μ Act) x) := (isML_Zf μ Act).contr x
    rw [bias_one _ hB]
    show (avg fun y : Vec d => sgn (rowZ μ Act x ⬝ᵥ y)) = if x ∈ kerZ μ Act then (1 : ℝ) else 0
    set cB : Vec d := rowZ μ Act x with hcB
    have hval : ∀ y : Vec d, cB ⬝ᵥ y = Zf μ Act (pv x y) := rowZ_dot μ Act x
    by_cases hz : cB = 0
    · have hmem : x ∈ kerZ μ Act := by
        refine mem_filter.mpr ⟨mem_univ _, fun y => ?_⟩
        rw [← hval y, hz, zero_dotProduct]
      simp only [hmem, ↓reduceIte]
      have : ∀ y : Vec d, sgn (cB ⬝ᵥ y) = 1 := by
        intro y; rw [hz, zero_dotProduct, sgn_zero]
      rw [avg_congr this]
      exact avg_const 1
    · have hnm : x ∉ kerZ μ Act := by
        intro hx
        apply hz
        refine dot_eq_zero_of_all fun y => ?_
        rw [dotProduct_comm]
        rw [hval y]
        exact (mem_filter.mp hx).2 y
      simp only [hnm, ↓reduceIte]
      have h0 := fs_uniform d cB hz
      have : |avg fun y : Vec d => sgn (cB ⬝ᵥ y)| ≤ 0 := h0
      have h1 : avg (fun y : Vec d => sgn (cB ⬝ᵥ y)) = 0 := abs_nonpos_iff.mp this
      exact h1
  rw [avg_congr key]
  unfold avg
  rw [sum_boole, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hfil : (univ.filter fun x : Vec d => x ∈ kerZ μ Act) = kerZ μ Act := by
    ext x; simp
  rw [hfil]
  push_cast
  ring

/-! ### The characters of the kernel coordinates -/

variable {j : ℕ}

/-- The bilinear form attached to two tuples. -/
def bilU (u w : Fin j → Vec d) : Form d 2 := fun h => ∑ i, pol (u i) (w i) (h 0) (h 1)

theorem isML_bilU (u w : Fin j → Vec d) : IsML (bilU u w) := by
  have e : bilU u w = fun h : Fin 2 → Vec d =>
      ∑ i, ((dotAdd (u i) (h 0)) * (dotAdd (w i) (h 1)) +
        (dotAdd (u i) (h 1)) * (dotAdd (w i) (h 0))) := by
    funext h
    unfold bilU pol dotAdd
    simp
  rw [e]
  refine isML_sum _ _ fun i _ => ?_
  intro h l a b
  simp only [dotAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have hl : l = 0 ∨ l = 1 := by revert l; decide
  rcases hl with rfl | rfl
  · have e0 : ∀ z : Vec d, (Function.update h 0 z) 0 = z := fun z => by
      rw [Function.update_self]
    have e1 : ∀ z : Vec d, (Function.update h 0 z) 1 = h 1 := fun z => by
      rw [Function.update_of_ne (by decide)]
    simp only [e0, e1]
    rw [dotProduct_add, dotProduct_add]
    ring
  · have e0 : ∀ z : Vec d, (Function.update h 1 z) 0 = h 0 := fun z => by
      rw [Function.update_of_ne (by decide)]
    have e1 : ∀ z : Vec d, (Function.update h 1 z) 1 = z := fun z => by
      rw [Function.update_self]
    simp only [e0, e1]
    rw [dotProduct_add, dotProduct_add]
    ring

/-- The tuple of vectors coded by a character. -/
def wOf (c : Fin j × Fin d → ZMod 2) : Fin j → Vec d := fun i k => c (i, k)

theorem wOf_add (c c' : Fin j × Fin d → ZMod 2) (i : Fin j) :
    wOf (c + c') i = wOf c i + wOf c' i := rfl

/-- The coordinates of the polar form along a tuple `u`. -/
def Xu (u : Fin j → Vec d) (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) :
    Fin j × Fin d → ZMod 2 :=
  fun p => Zf μ Act (pv (u p.1) (Pi.single p.2 1))

theorem Xu_eq_zero_iff (u : Fin j → Vec d) (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w')) :
    Xu u μ Act = 0 ↔ ∀ i, u i ∈ kerZ μ Act := by
  constructor
  · intro h i
    refine (mem_kerZ_iff μ Act (u i)).mpr fun k => ?_
    have := congrFun h (i, k)
    simpa [Xu] using this
  · intro h
    funext p
    have := (mem_filter.mp (h p.1)).2 (Pi.single p.2 1)
    simpa [Xu] using this

/-- **The characters of the kernel coordinates are the bilinear forms `bilU`.** -/
theorem char_X (u : Fin j → Vec d) (μ : Fin w' → Fin 2 → Vec d) (Act : Finset (Fin w'))
    (c : Fin j × Fin d → ZMod 2) :
    c ⬝ᵥ Xu u μ Act = ∑ l ∈ Act, bilU u (wOf c) (pv (μ l 0) (μ l 1)) := by
  have key : ∀ (l : Fin w') (i : Fin j),
      (∑ k, c (i, k) * pol (μ l 0) (μ l 1) (u i) (Pi.single k 1)) =
        pol (u i) (wOf c i) (μ l 0) (μ l 1) := by
    intro l i
    have e : ∀ k : Fin d, c (i, k) * pol (μ l 0) (μ l 1) (u i) (Pi.single k 1) =
        (μ l 0 ⬝ᵥ u i) * (c (i, k) * μ l 1 k) + (μ l 1 ⬝ᵥ u i) * (c (i, k) * μ l 0 k) := by
      intro k
      unfold pol
      rw [dotProduct_single, dotProduct_single, mul_one, mul_one]
      ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold pol
    rw [dotProduct_comm (μ l 0) (u i), dotProduct_comm (μ l 1) (u i)]
    rfl
  unfold dotProduct Xu
  simp only [zf_two]
  rw [Fintype.sum_prod_type]
  have e2 : ∀ i : Fin j, (∑ k, c (i, k) * ∑ l ∈ Act, pol (μ l 0) (μ l 1) (u i) (Pi.single k 1)) =
      ∑ l ∈ Act, pol (u i) (wOf c i) (μ l 0) (μ l 1) := by
    intro i
    have e3 : ∀ k : Fin d, (c (i, k) * ∑ l ∈ Act, pol (μ l 0) (μ l 1) (u i) (Pi.single k 1)) =
        ∑ l ∈ Act, c (i, k) * pol (μ l 0) (μ l 1) (u i) (Pi.single k 1) :=
      fun k => mul_sum _ _ _
    rw [sum_congr rfl fun k _ => e3 k, sum_comm]
    exact sum_congr rfl fun l _ => key l i
  rw [sum_congr rfl fun i _ => e2 i, sum_comm]
  exact sum_congr rfl fun l _ => rfl

/-! ### The fibres of the character map -/

/-- The upper triangle. -/
def ut (j : ℕ) : Finset (Fin j × Fin j) := univ.filter fun p => p.1 ≤ p.2

theorem card_ut_two (j : ℕ) : 2 * (ut j).card = j * (j + 1) := by
  have h1 : ut j = (univ : Finset (Fin j)).biUnion
      fun i => (Finset.Ici i).image fun k => (i, k) := by
    ext p
    constructor
    · intro hp
      have h : p.1 ≤ p.2 := by simpa [ut] using hp
      exact mem_biUnion.mpr ⟨p.1, mem_univ _,
        mem_image.mpr ⟨p.2, Finset.mem_Ici.mpr h, rfl⟩⟩
    · intro hp
      obtain ⟨i, -, hp⟩ := mem_biUnion.mp hp
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
      simp only [ut, mem_filter, mem_univ, true_and]
      exact Finset.mem_Ici.mp hk
  have hdisj : ∀ i ∈ (univ : Finset (Fin j)), ∀ i' ∈ (univ : Finset (Fin j)), i ≠ i' →
      Disjoint ((Finset.Ici i).image fun k => (i, k))
        ((Finset.Ici i').image fun k => (i', k)) := by
    intro i _ i' _ hne
    refine disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨k, -, rfl⟩ := mem_image.mp hp
    obtain ⟨k', -, he⟩ := mem_image.mp hp'
    exact hne (congrArg Prod.fst he).symm
  have h2 : (ut j).card = ∑ i : Fin j, (j - i.val) := by
    rw [h1, card_biUnion hdisj]
    refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injective _ (fun k k' h => by simpa using congrArg Prod.snd h)]
    exact Fin.card_Ici i
  have h3 : ∑ m ∈ range j, (m + 1) = ∑ m ∈ range j, (j - m) := by
    rw [← Finset.sum_range_reflect (fun m => j - m) j]
    refine sum_congr rfl fun m hm => ?_
    have := mem_range.mp hm
    omega
  have h4 : ∑ m ∈ range j, (m + 1) = (∑ m ∈ range j, m) + j := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  have h5 := Finset.sum_range_id_mul_two j
  rw [h2, Fin.sum_univ_eq_sum_range (fun m => j - m) j, ← h3, h4]
  cases j with
  | zero => simp
  | succ n =>
    have h6 : (∑ m ∈ range (n + 1), m) * 2 = (n + 1) * n := by simpa using h5
    calc 2 * ((∑ m ∈ range (n + 1), m) + (n + 1))
        = (∑ m ∈ range (n + 1), m) * 2 + 2 * (n + 1) := by ring
      _ = (n + 1) * n + 2 * (n + 1) := by rw [h6]
      _ = (n + 1) * (n + 1 + 1) := by ring
/-- In the kernel of the character map, every `w k` is a combination of the
`u i` with the coefficients read off by the duals. -/
theorem ker_bil_eq {u w x : Fin j → Vec d}
    (hx : ∀ i k : Fin j, (x k) ⬝ᵥ (u i) = if i = k then 1 else 0)
    (h0 : bilU u w = 0) (k : Fin j) : w k = ∑ i, (x k ⬝ᵥ w i) • u i := by
  have hzero : (w k + ∑ i, (x k ⬝ᵥ w i) • u i) = 0 := by
    refine dot_eq_zero_of_all fun a => ?_
    have hb : bilU u w (pv a (x k)) = 0 := by rw [h0]; rfl
    have he : ∑ i, ((u i ⬝ᵥ a) * (w i ⬝ᵥ x k) + (u i ⬝ᵥ x k) * (w i ⬝ᵥ a)) = 0 := by
      rw [← hb]
      unfold bilU pol
      rfl
    have hsplit : (∑ i, (u i ⬝ᵥ a) * (w i ⬝ᵥ x k)) + (∑ i, (u i ⬝ᵥ x k) * (w i ⬝ᵥ a)) = 0 := by
      rw [← sum_add_distrib]; exact he
    have hsec : (∑ i, (u i ⬝ᵥ x k) * (w i ⬝ᵥ a)) = w k ⬝ᵥ a := by
      have e : ∀ i, (u i ⬝ᵥ x k) * (w i ⬝ᵥ a) = if i = k then w i ⬝ᵥ a else 0 := by
        intro i
        rw [dotProduct_comm (u i) (x k), hx i k]
        by_cases h : i = k <;> simp [h]
      rw [sum_congr rfl fun i _ => e i, sum_ite_eq' univ k fun i => w i ⬝ᵥ a]
      simp
    have hfst : (∑ i, (u i ⬝ᵥ a) * (w i ⬝ᵥ x k)) = (∑ i, (x k ⬝ᵥ w i) • u i) ⬝ᵥ a := by
      rw [sum_dotProduct]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (w i) (x k), dotProduct_comm (u i) a,
        dotProduct_comm a (u i)]
      ring
    rw [hfst, hsec] at hsplit
    rw [dotProduct_add]
    rw [dotProduct_comm a (w k), dotProduct_comm a (∑ i, (x k ⬝ᵥ w i) • u i)]
    linear_combination (norm := ring_nf) hsplit
  have hneg : ∀ z : Vec d, z + z = 0 := by
    intro z
    funext a
    rcases Thm6S.zmod2_cases (z a) with h' | h'
    · simp [h']
    · simp only [Pi.add_apply, h', Pi.zero_apply]
      decide
  calc w k = w k + (∑ i, (x k ⬝ᵥ w i) • u i + ∑ i, (x k ⬝ᵥ w i) • u i) := by
        rw [hneg, add_zero]
    _ = (w k + ∑ i, (x k ⬝ᵥ w i) • u i) + ∑ i, (x k ⬝ᵥ w i) • u i := by rw [add_assoc]
    _ = ∑ i, (x k ⬝ᵥ w i) • u i := by rw [hzero, zero_add]

theorem ker_bil_symm {u w x : Fin j → Vec d}
    (hx : ∀ i k : Fin j, (x k) ⬝ᵥ (u i) = if i = k then 1 else 0)
    (h0 : bilU u w = 0) (i k : Fin j) : x k ⬝ᵥ w i = x i ⬝ᵥ w k := by
  have hw := ker_bil_eq hx h0 i
  rw [hw, dotProduct_sum]
  have e : ∀ l, x k ⬝ᵥ ((x i ⬝ᵥ w l) • u l) = if l = k then x i ⬝ᵥ w l else 0 := by
    intro l
    rw [dotProduct_smul, smul_eq_mul, hx l k]
    by_cases h : l = k <;> simp [h]
  rw [sum_congr rfl fun l _ => e l, sum_ite_eq' univ k fun l => x i ⬝ᵥ w l]
  simp

/-- **The character map has small fibres.** -/
theorem card_ker_bil {u : Fin j → Vec d} (hu : Indep u) :
    (univ.filter fun c : Fin j × Fin d → ZMod 2 => bilU u (wOf c) = 0).card ≤
      2 ^ (ut j).card := by
  obtain ⟨x, hx⟩ := exists_duals hu
  set F : (Fin j × Fin d → ZMod 2) → ({p : Fin j × Fin j // p ∈ ut j} → ZMod 2) :=
    fun c p => x p.1.1 ⬝ᵥ wOf c p.1.2 with hF
  have hcard : Fintype.card ({p : Fin j × Fin j // p ∈ ut j} → ZMod 2) = 2 ^ (ut j).card := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn F (fun c _ => mem_univ _) ?_
  intro c hc c' hc' hFF
  have h0 : bilU u (wOf c) = 0 := (mem_filter.mp hc).2
  have h0' : bilU u (wOf c') = 0 := (mem_filter.mp hc').2
  have hall : ∀ k i : Fin j, x k ⬝ᵥ wOf c i = x k ⬝ᵥ wOf c' i := by
    intro k i
    by_cases hki : k ≤ i
    · have := congrFun hFF ⟨(k, i), mem_filter.mpr ⟨mem_univ _, hki⟩⟩
      simpa [hF] using this
    · have hik : i ≤ k := le_of_lt (lt_of_not_ge hki)
      have := congrFun hFF ⟨(i, k), mem_filter.mpr ⟨mem_univ _, hik⟩⟩
      simp only [hF] at this
      rw [ker_bil_symm hx h0 i k, ker_bil_symm hx h0' i k]
      exact this
  have hw : ∀ k, wOf c k = wOf c' k := by
    intro k
    rw [ker_bil_eq hx h0 k, ker_bil_eq hx h0' k]
    exact sum_congr rfl fun i _ => by rw [hall k i]
  funext p
  have := congrFun (hw p.1) p.2
  exact this

end Thm12

end

end SelectiveLookup
