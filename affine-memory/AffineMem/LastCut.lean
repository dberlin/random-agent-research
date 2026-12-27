module

public import AffineMem.EntRV

/-! # Chains with one positive budget, at the last cut

If every budget except the last vanishes, a chain law is a product of independent laws of the
first `n` blocks and a mixture of at most `2^w` product laws on the last two blocks.  When the
last two blocks of the source determine one another, eliminating the state gives the lower
bound of equations (6), (7) and (10) of the paper, with a deterministic label `f`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## Eliminating a single state (equation (6)) -/

/-- Equation (6), lower bound: the cross-entropy of the diagonal law of `(U,U)` against a mixture of
`M` products is at least `2 H(U) - H(f(U))` for some map `f` to the `M` labels. -/
theorem pair_cost {𝒰 : Type*} [Fintype 𝒰] {M : ℕ} {P : 𝒰 → ℝ} (hP : IsLaw P)
    (A B : Fin M → 𝒰 → ℝ) (hA : ∀ g u, 0 ≤ A g u) (hB : ∀ g u, 0 ≤ B g u)
    (sA : ∑ g, ∑ u, A g u ≤ 1) (sB : ∀ g, ∑ u, B g u ≤ 1)
    (hpos : ∀ u, 0 < P u → 0 < ∑ g, A g u * B g u) :
    ∃ f : 𝒰 → Fin M, 2 * entropyBits P - entropyBits (pushLaw f P) ≤
      -(∑ u, P u * Real.log (∑ g, A g u * B g u)) / Real.log 2 := by
  classical
  obtain ⟨u0, hu0⟩ := exists_pos_of_isLaw hP
  have : Nonempty (Fin M) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hpos u0 hu0
    simp at this
  have hmax : ∀ u, ∃ g, ∀ g', B g' u ≤ B g u := fun u => Finite.exists_max fun g => B g u
  choose f hf using hmax
  refine ⟨f, ?_⟩
  have hle : ∀ u, ∑ g, A g u * B g u ≤ (∑ g, A g u) * B (f u) u := fun u => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hf u g) (hA g u)
  have hAn : ∀ u, 0 ≤ ∑ g, A g u := fun u => Finset.sum_nonneg fun g _ => hA g u
  have hApos : ∀ u, 0 < P u → 0 < ∑ g, A g u := fun u hu => by
    refine (hAn u).lt_of_ne' fun h => ?_
    have h1 := (hpos u hu).trans_le (hle u)
    rw [h, zero_mul] at h1
    exact lt_irrefl _ h1
  have hBpos : ∀ u, 0 < P u → 0 < B (f u) u := fun u hu => by
    refine (hB _ u).lt_of_ne' fun h => ?_
    have h1 := (hpos u hu).trans_le (hle u)
    rw [h, mul_zero] at h1
    exact lt_irrefl _ h1
  have hLpos : ∀ u, 0 < P u → 0 < pushLaw f P (f u) := fun u hu =>
    lt_of_lt_of_le hu (le_pushLaw f hP.nonneg u)
  have g1 := gibbs hP hAn (by rw [Finset.sum_comm]; exact sA) hApos
  have g2 := gibbs (P := P) (q := fun u => pushLaw f P (f u) * B (f u) u) hP
    (fun u => mul_nonneg (pushLaw_nonneg f hP.nonneg _) (hB _ _)) (by
      have h1 : ∑ u, pushLaw f P (f u) * B (f u) u ≤ ∑ u, ∑ g, pushLaw f P g * B g u :=
        Finset.sum_le_sum fun u _ => Finset.single_le_sum
          (f := fun g => pushLaw f P g * B g u)
          (fun g _ => mul_nonneg (pushLaw_nonneg f hP.nonneg _) (hB _ _)) (mem_univ (f u))
      refine h1.trans ?_
      rw [Finset.sum_comm]
      calc ∑ g, ∑ u, pushLaw f P g * B g u ≤ ∑ g, pushLaw f P g := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [← Finset.mul_sum]
            exact mul_le_of_le_one_right (pushLaw_nonneg f hP.nonneg _) (sB g)
        _ ≤ 1 := by rw [sum_pushLaw, hP.sum_one])
    (fun u hu => mul_pos (hLpos u hu) (hBpos u hu))
  have g3 := Hr_eq (R := P) f
  unfold Hr at g3
  have g4 : ∑ u, P u * Real.log (∑ g, A g u * B g u) ≤
      ∑ u, P u * Real.log (∑ g, A g u) + ∑ u, P u * Real.log (pushLaw f P (f u) * B (f u) u) -
        ∑ u, P u * Real.log (pushLaw f P (f u)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rcases (hP.nonneg u).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_mul (hLpos u h).ne' (hBpos u h).ne']
      have := Real.log_le_log (hpos u h) (hle u)
      rw [Real.log_mul (hApos u h).ne' (hBpos u h).ne'] at this
      nlinarith [mul_le_mul_of_nonneg_left this h.le]
  have hl := log_two_pos'
  rw [g3]
  rw [le_div_iff₀ hl] at g1 g2 ⊢
  have : (-∑ u, P u * Real.log (pushLaw f P (f u))) / Real.log 2 * Real.log 2 =
      -∑ u, P u * Real.log (pushLaw f P (f u)) := by field_simp
  nlinarith

/-! ## Structure of the chain law -/

section Struct

variable {n : ℕ} {Z : Fin (n + 2) → Type} [∀ i, Fintype (Z i)] {w : ℕ → ℕ}

/-- The last boundary with a state. -/
def lastB (n : ℕ) : Fin (n + 2 + 1) := ⟨n + 1, by omega⟩

/-- With all states trivial except at the last cut, the path sum is a sum over that state. -/
theorem Chain.law_eq_sum_last (c : Chain Z w) (h1 : ∀ j, j ≠ lastB n → c.m j = 1)
    (τ0 : ∀ j, Fin (c.m j)) (y : ∀ i, Z i) :
    c.law y = (∏ i : Fin n, c.K i.castSucc.castSucc (τ0 _) (y _) (τ0 _)) *
      ∑ g : Fin (c.m (lastB n)),
        c.K (Fin.last n).castSucc (τ0 _) (y _) g * c.K (Fin.last (n + 1)) g (y _) (τ0 _) := by
  classical
  have hsub : ∀ j, j ≠ lastB n → Subsingleton (Fin (c.m j)) := fun j hj => by
    rw [h1 j hj]; infer_instance
  have hbij : Function.Bijective (fun g : Fin (c.m (lastB n)) => Function.update τ0 (lastB n) g) := by
    constructor
    · intro g g' h
      have := congrFun h (lastB n)
      simpa using this
    · intro τ
      refine ⟨τ (lastB n), ?_⟩
      funext j
      by_cases hj : j = lastB n
      · subst hj; simp
      · have := hsub j hj
        exact Subsingleton.elim _ _
  unfold Chain.law
  rw [← Function.Bijective.sum_comp hbij, Finset.mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
  have e1 : ∀ j, j ≠ lastB n → Function.update τ0 (lastB n) g j = τ0 j :=
    fun j hj => Function.update_of_ne hj _ _
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [e1 _ (by intro h; have := congrArg Fin.val h; simp [lastB] at this; omega),
      e1 _ (by intro h; have := congrArg Fin.val h; simp [lastB] at this; omega)]
  · congr 1
    · rw [e1 _ (by intro h; have := congrArg Fin.val h; simp [lastB] at this)]
      congr 1
      exact Function.update_self (lastB n) g τ0
    · rw [e1 (Fin.last (n + 1)).succ
        (by intro h; have := congrArg Fin.val h; simp [lastB] at this)]
      have : Function.update τ0 (lastB n) g (Fin.last (n + 1)).castSucc = g :=
        Function.update_self (lastB n) g τ0
      rw [this]

/-- Zero budgets make the states trivial. -/
theorem Chain.m_eq_one (hw : ∀ j, 0 < j → j < n + 1 → w j = 0) (c : Chain Z w)
    (j : Fin (n + 2 + 1)) (hj : j ≠ lastB n) : c.m j = 1 := by
  by_cases h0 : j = 0
  · rw [h0]; exact c.m_zero
  by_cases hl : j = Fin.last (n + 2)
  · rw [hl]; exact c.m_last
  have a0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
  have a1 : (j : ℕ) < n + 2 := by
    have := j.isLt
    have : (j : ℕ) ≠ n + 2 := fun h => hl (Fin.ext h)
    omega
  have a2 : (j : ℕ) ≠ n + 1 := fun h => hj (Fin.ext h)
  have := c.m_le j a0 a1
  rw [hw j a0 (by omega), pow_zero] at this
  have := c.m_pos j
  omega

/-- The entropy lower bound behind equations (7) and (10): with zero budgets except at the last
cut and last two blocks determining each other on the support of `R`. -/
theorem last_cut_bound (hw : ∀ j, 0 < j → j < n + 1 → w j = 0) (c : Chain Z w)
    {R : (∀ i, Z i) → ℝ} (hR : IsLaw R) (hac : AbsCont R c.law)
    (ψ : Z (Fin.last n).castSucc → Z (Fin.last (n + 1))) (hψ : Function.Injective ψ)
    (hd : ∀ y, R y ≠ 0 → y (Fin.last (n + 1)) = ψ (y (Fin.last n).castSucc)) :
    ∃ f : Z (Fin.last n).castSucc → Fin (2 ^ w (n + 1)),
      (∑ i : Fin n, Hr R (fun y => y i.castSucc.castSucc)) +
        2 * Hr R (fun y => y (Fin.last n).castSucc) -
        Hr R (fun y => f (y (Fin.last n).castSucc)) - entropyBits R ≤ finiteKL R c.law := by
  classical
  have h1 := Chain.m_eq_one hw c
  let τ0 : ∀ j, Fin (c.m j) := fun j => ⟨0, c.m_pos j⟩
  have hsub : ∀ j, j ≠ lastB n → Subsingleton (Fin (c.m j)) := fun j hj => by
    rw [h1 j hj]; infer_instance
  have hlaw := Chain.law_eq_sum_last c h1 τ0
  set q : ∀ i : Fin n, Z i.castSucc.castSucc → ℝ :=
    fun i z => c.K i.castSucc.castSucc (τ0 _) z (τ0 _) with hqdef
  set A : Fin (c.m (lastB n)) → Z (Fin.last n).castSucc → ℝ :=
    fun g z => c.K (Fin.last n).castSucc (τ0 _) z g with hAdef
  set B : Fin (c.m (lastB n)) → Z (Fin.last (n + 1)) → ℝ :=
    fun g z => c.K (Fin.last (n + 1)) g z (τ0 _) with hBdef
  have hq0 : ∀ i z, 0 ≤ q i z := fun i z => c.K_nonneg _ _ _ _
  have hA0 : ∀ g z, 0 ≤ A g z := fun i z => c.K_nonneg _ _ _ _
  have hB0 : ∀ g z, 0 ≤ B g z := fun i z => c.K_nonneg _ _ _ _
  have hq1 : ∀ i, ∑ z, q i z ≤ 1 := fun i => by
    rw [← c.K_sum i.castSucc.castSucc (τ0 _)]
    exact Finset.sum_le_sum fun z _ =>
      Finset.single_le_sum (fun t _ => c.K_nonneg _ _ _ t) (mem_univ _)
  have hA1 : ∑ g, ∑ z, A g z ≤ 1 := by
    rw [Finset.sum_comm]
    exact (c.K_sum (Fin.last n).castSucc (τ0 _)).le
  have hB1 : ∀ g, ∑ z, B g z ≤ 1 := fun g => by
    rw [← c.K_sum (Fin.last (n + 1)) g]
    exact Finset.sum_le_sum fun z _ =>
      Finset.single_le_sum (fun t _ => c.K_nonneg _ _ _ t) (mem_univ _)
  have hlaw' : ∀ y, R y ≠ 0 → c.law y = (∏ i, q i (y i.castSucc.castSucc)) *
      ∑ g, A g (y (Fin.last n).castSucc) * B g (ψ (y (Fin.last n).castSucc)) := by
    intro y hy
    rw [← hd y hy]
    exact hlaw y
  have hpos : ∀ y, 0 < R y → (∀ i, 0 < q i (y i.castSucc.castSucc)) ∧
      0 < ∑ g, A g (y (Fin.last n).castSucc) * B g (ψ (y (Fin.last n).castSucc)) := by
    intro y hy
    have h := hac y hy
    rw [hlaw' y hy.ne'] at h
    have hp : 0 ≤ ∏ i, q i (y i.castSucc.castSucc) := Finset.prod_nonneg fun i _ => hq0 i _
    have hs : 0 ≤ ∑ g, A g (y (Fin.last n).castSucc) * B g (ψ (y (Fin.last n).castSucc)) :=
      Finset.sum_nonneg fun g _ => mul_nonneg (hA0 _ _) (hB0 _ _)
    have hp' : 0 < ∏ i, q i (y i.castSucc.castSucc) :=
      hp.lt_of_ne' fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
    refine ⟨fun i => (hq0 i _).lt_of_ne' fun h0 => hp'.ne' (Finset.prod_eq_zero (mem_univ i) h0),
      hs.lt_of_ne' fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h⟩
  obtain ⟨f, hf⟩ := pair_cost (pushLaw_isLaw (fun y : ∀ i, Z i => y (Fin.last n).castSucc) hR)
    A (fun g u => B g (ψ u)) hA0 (fun g u => hB0 _ _) hA1
    (fun g => le_trans (by
      rw [← Finset.sum_image (s := univ) (g := ψ) (f := fun z => B g z) (fun x _ y _ h => hψ h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hB0 g z) (hB1 g))
    (fun u hu => by
      obtain ⟨y, rfl, hy⟩ := ent_pos_of_pushLaw_pos _ hR.nonneg hu
      exact (hpos y hy).2)
  have hM : c.m (lastB n) ≤ 2 ^ w (n + 1) :=
    c.m_le (lastB n) (by simp [lastB]) (by simp [lastB])
  refine ⟨fun u => Fin.castLE hM (f u), ?_⟩
  rw [Hr_injective (R := R) (fun y => f (y (Fin.last n).castSucc)) (Fin.castLE_injective hM)]
  rw [sum_pushLaw_mul (fun y : ∀ i, Z i => y (Fin.last n).castSucc) R
    (fun u => Real.log (∑ g, A g u * B g (ψ u))), ent_pushLaw_comp] at hf
  have hg : ∀ i : Fin n, Hr R (fun y => y i.castSucc.castSucc) ≤
      -(∑ y, R y * Real.log (q i (y i.castSucc.castSucc))) / Real.log 2 := fun i =>
    gibbs_rv hR _ (hq0 i) (hq1 i) fun y hy => (hpos y hy).1 i
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => hg i
  have hkl := finiteKL_add_entropy hR.nonneg hac
  have hexp : ∑ y, R y * Real.log (c.law y) =
      ∑ i : Fin n, ∑ y, R y * Real.log (q i (y i.castSucc.castSucc)) +
      ∑ y, R y * Real.log
        (∑ g, A g (y (Fin.last n).castSucc) * B g (ψ (y (Fin.last n).castSucc))) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases (hR.nonneg y).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [hlaw' y h.ne', Real.log_mul (Finset.prod_pos fun i _ => (hpos y h).1 i).ne'
        (hpos y h).2.ne', Real.log_prod (fun i _ => ((hpos y h).1 i).ne'), mul_add, Finset.mul_sum]
  rw [hexp, neg_add, add_div] at hkl
  rw [← Finset.sum_div, Finset.sum_neg_distrib] at hsum
  unfold Hr at hsum ⊢
  linarith

/-- Conversely every product of laws of the first `n` blocks and a mixture of `M ≤ 2^w` products on
the last two is a chain law. -/
theorem mem_chainLaws_last {M : ℕ} (hM : M ≤ 2 ^ w (n + 1))
    (q : ∀ i : Fin n, Z i.castSucc.castSucc → ℝ) (hq0 : ∀ i z, 0 ≤ q i z)
    (hq1 : ∀ i, ∑ z, q i z = 1)
    (A : Fin M → Z (Fin.last n).castSucc → ℝ) (hA0 : ∀ g z, 0 ≤ A g z)
    (hA1 : ∑ z, ∑ g, A g z = 1)
    (B : Fin M → Z (Fin.last (n + 1)) → ℝ) (hB0 : ∀ g z, 0 ≤ B g z)
    (hB1 : ∀ g, ∑ z, B g z = 1) :
    (fun y : ∀ i, Z i => (∏ i : Fin n, q i (y i.castSucc.castSucc)) *
      ∑ g, A g (y (Fin.last n).castSucc) * B g (y (Fin.last (n + 1)))) ∈ chainLaws Z w := by
  classical
  let m : Fin (n + 2 + 1) → ℕ := fun j => if j = lastB n then M else 1
  have hml : m (lastB n) = M := ite_eq_left rfl
  have hm1 : ∀ j, j ≠ lastB n → m j = 1 := fun j hj => ite_eq_right hj
  have hlt : ∀ g : Fin (m (lastB n)), (g : ℕ) < M := fun g => hml ▸ g.isLt
  let K : ∀ i : Fin (n + 2), Fin (m i.castSucc) → Z i → Fin (m i.succ) → ℝ :=
    Fin.lastCases (fun u y _ => B ⟨u, hlt u⟩ y)
      (Fin.lastCases (fun _ y t => A ⟨t, hlt t⟩ y) (fun i _ y _ => q i y))
  have hKb : ∀ u y t, K (Fin.last (n + 1)) u y t = B ⟨u, hlt u⟩ y := fun u y t => by
    simp only [K, Fin.lastCases_last]
  have hKa : ∀ u y t, K (Fin.last n).castSucc u y t = A ⟨t, hlt t⟩ y := fun u y t => by
    simp only [K, Fin.lastCases_castSucc, Fin.lastCases_last]
  have hKq : ∀ (i : Fin n) u y t, K i.castSucc.castSucc u y t = q i y := fun i u y t => by
    simp only [K, Fin.lastCases_castSucc]
  have hcard : ∀ (j : Fin (n + 2 + 1)) (x : ℝ), j ≠ lastB n → ∑ _t : Fin (m j), x = x := by
    intro j x hj
    simp [hm1 j hj]
  have hne1 : (Fin.last (n + 1)).succ ≠ lastB n := by
    intro h; have := congrArg Fin.val h; simp [lastB] at this
  have hne2 : ∀ i : Fin n, i.castSucc.castSucc.succ ≠ lastB n := by
    intro i h; have := congrArg Fin.val h; simp [lastB] at this; omega
  let e : Fin (m (lastB n)) ≃ Fin M := finCongr hml
  let c : Chain Z w :=
    { m := m
      m_zero := hm1 _ (by intro h; have := congrArg Fin.val h; simp [lastB] at this)
      m_last := hm1 _ (by intro h; have := congrArg Fin.val h; simp [lastB] at this)
      m_le := by
        intro j _ _
        by_cases hj : j = lastB n
        · subst hj; rw [hml]; exact hM
        · rw [hm1 j hj]; exact Nat.one_le_two_pow
      K := K
      K_nonneg := by
        intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro u y t; rw [hKb]; exact hB0 _ _
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · intro u y t; rw [hKa]; exact hA0 _ _
          · intro u y t; rw [hKq]; exact hq0 _ _
      K_sum := by
        intro i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · intro u
          simp only [hKb]
          rw [← hB1 ⟨u, hlt u⟩]
          exact sum_congr rfl fun y _ => hcard _ _ hne1
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · intro u
            simp only [hKa]
            rw [← hA1]
            exact sum_congr rfl fun y _ => Equiv.sum_comp e (fun g => A g y)
          · intro u
            simp only [hKq]
            rw [← hq1 i]
            exact sum_congr rfl fun y _ => hcard _ _ (hne2 i) }
  refine ⟨c, ?_⟩
  funext y
  have h := Chain.law_eq_sum_last c hm1 (fun j => ⟨0, c.m_pos j⟩) y
  refine h.trans ?_
  congr 1
  · exact Finset.prod_congr rfl fun i _ => hKq i _ _ _
  · rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun g _ => ?_
    exact congrArg₂ (· * ·) (hKa _ _ _) (hKb _ _ _)

end Struct

/-! ## The Rényi divergence -/

section Div

variable {n : ℕ} {κ : Fin (n + 2) → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- Equations (7) and (10), lower bound: a number below the entropy expression for every
variational law and every label map is below the divergence of every chain. -/
theorem renyi_last_cut (C : Submodule (ZMod 2) (Blocks κ)) {w : ℕ → ℕ}
    (hw : ∀ j, 0 < j → j < n + 1 → w j = 0)
    (ψ : Blk κ (Fin.last n).castSucc → Blk κ (Fin.last (n + 1))) (hψ : Function.Injective ψ)
    (hd : ∀ y ∈ C, y (Fin.last (n + 1)) = ψ (y (Fin.last n).castSucc))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {Q : Blocks κ → ℝ} (hQ : Q ∈ chainLaws (Blk κ) w) {d : ℝ}
    (h : ∀ R : Blocks κ → ℝ, IsLaw R → (∀ y, R y ≠ 0 → y ∈ C) →
      ∀ f : Blk κ (Fin.last n).castSucc → Fin (2 ^ w (n + 1)),
        d ≤ a / (1 - a) * ((finrank (ZMod 2) C : ℝ) - entropyBits R) +
          ((∑ i : Fin n, Hr R (fun y => y i.castSucc.castSucc)) +
            2 * Hr R (fun y => y (Fin.last n).castSucc) -
            Hr R (fun y => f (y (Fin.last n).castSucc)) - entropyBits R)) :
    ((d : ℝ) : EReal) ≤ renyiDiv (ENNReal.ofReal a) (srcLaw C) Q := by
  obtain ⟨c, rfl⟩ := hQ
  by_cases hz : 0 < renyiAffinity a (srcLaw C) c.law
  · obtain ⟨R, hR, hRF, hRQ, he⟩ := exists_variational_eq ha0 ha1 (srcLaw_isLaw C) c.law_isLaw hz
    have hsupp : ∀ y, R y ≠ 0 → y ∈ C := fun y hy =>
      mem_of_srcLaw_pos C (hRF y ((hR.nonneg y).lt_of_ne' hy))
    obtain ⟨f, hf⟩ := last_cut_bound hw c hR hRQ ψ hψ fun y hy => hd y (hsupp y hy)
    simp only [he, EReal.coe_le_coe_iff, finiteKL_srcLaw C hR hRF]
    exact (h R hR hsupp f).trans (by linarith)
  · rw [renyiDiv_of_lt_one_of_not_pos (ofReal_lt_one_of ha1)
      (by rwa [ENNReal.toReal_ofReal ha0.le])]
    exact le_top

/-- The same statement for `N` grouped copies. -/
theorem costA_last_cut (C : Submodule (ZMod 2) (Blocks κ)) {w : ℕ → ℕ}
    (hw : ∀ j, 0 < j → j < n + 1 → w j = 0)
    (ψ : Blk κ (Fin.last n).castSucc → Blk κ (Fin.last (n + 1))) (hψ : Function.Injective ψ)
    (hd : ∀ y ∈ C, y (Fin.last (n + 1)) = ψ (y (Fin.last n).castSucc))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) {d : ℝ}
    (h : ∀ R : Blocks (κN N κ) → ℝ, IsLaw R → (∀ y, R y ≠ 0 → y ∈ powN N C) →
      ∀ f : Blk (κN N κ) (Fin.last n).castSucc → Fin (2 ^ (N * w (n + 1))),
        d ≤ a / (1 - a) * ((N : ℝ) * (finrank (ZMod 2) C : ℝ) - entropyBits R) +
          ((∑ i : Fin n, Hr R (fun y => y i.castSucc.castSucc)) +
            2 * Hr R (fun y => y (Fin.last n).castSucc) -
            Hr R (fun y => f (y (Fin.last n).castSucc)) - entropyBits R)) :
    ((d : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N := by
  unfold costA
  apply le_sInf
  rintro _ ⟨Q, hQ, rfl⟩
  refine renyi_last_cut (powN N C) (w := wN N w)
    (fun j h0 h1 => by simp [wN, hw j h0 h1])
    (fun z k => ψ (fun k' => z (k.1, k')) k.2) ?_ ?_ ha0 ha1 hQ ?_
  · intro z z' hz
    funext k
    have : ψ (fun k' => z (k.1, k')) = ψ (fun k' => z' (k.1, k')) := by
      funext k'
      exact congrFun hz (k.1, k')
    exact congrFun (hψ this) k.2
  · intro y hy
    funext k
    have hy' : copyMap N κ k.1 y ∈ C := by
      have := (Submodule.mem_iInf _).1 hy k.1
      exact this
    exact congrFun (hd _ hy') k.2
  · intro R hR hs f
    have hf : (finrank (ZMod 2) (powN N C) : ℝ) = N * finrank (ZMod 2) C := by
      rw [powN_eq_prodN, finrank_prodN]; simp
    rw [hf]
    exact h R hR hs f

end Div

end AffineMemory
