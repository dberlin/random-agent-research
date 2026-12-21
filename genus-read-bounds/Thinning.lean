import Mathlib

/-!
# Thinning a family of letters with `d` reads each to a sweep-structured subfamily
-/

namespace GenusReadBounds

/-! ### A capped height function -/

/-- For a family of predicates `P v : ℕ → Prop` with `P v 0`, the largest `k ≤ K` with `P v k`. -/
theorem thin_exists_height {β : Type} (P : β → ℕ → Prop) (K : ℕ) (h0 : ∀ v, P v 0) :
    ∃ h : β → ℕ, (∀ v, h v ≤ K) ∧ (∀ v, P v (h v)) ∧ (∀ v k, k ≤ K → P v k → k ≤ h v) := by
  classical
  exact ⟨fun v => Nat.findGreatest (P v) K, fun v => Nat.findGreatest_le K,
    fun v => Nat.findGreatest_spec (P := P v) (Nat.zero_le K) (h0 v),
    fun v k hk hP => Nat.le_findGreatest hk hP⟩

/-! ### Chains and antichains -/

/-- There is an `R`-chain of at least `k` elements of `V`, all of them `R`-below `v`. -/
def ChainBelow {ι : Type} (R : ι → ι → Prop) (V : Finset ι) (v : ι) (k : ℕ) : Prop :=
  ∃ C : Finset ι, C ⊆ V ∧ k ≤ C.card ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∧
    ∀ x ∈ C, R x v

theorem chainBelow_zero {ι : Type} (R : ι → ι → Prop) (V : Finset ι) (v : ι) :
    ChainBelow R V v 0 :=
  ⟨∅, Finset.empty_subset V, Nat.zero_le _, fun x hx => absurd hx (Finset.notMem_empty x),
    fun x hx => absurd hx (Finset.notMem_empty x)⟩

/-- Mirsky-type dichotomy: a set with more than `K * n` elements carrying a strict partial
order has a chain of `K + 1` elements or an antichain of `n + 1` elements. -/
theorem chain_or_antichain {ι : Type} (R : ι → ι → Prop) (hirr : ∀ x, ¬ R x x)
    (htr : ∀ x y z, R x y → R y z → R x z) (K n : ℕ) (V : Finset ι)
    (hV : K * n < V.card) :
    (∃ C : Finset ι, C ⊆ V ∧ K + 1 ≤ C.card ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∨
    (∃ A : Finset ι, A ⊆ V ∧ n + 1 ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ R x y) := by
  classical
  obtain ⟨h, hle, hspec, hmax⟩ := thin_exists_height (fun v k => ChainBelow R V v k) K
    (fun v => chainBelow_zero R V v)
  have hspec' : ∀ v, ChainBelow R V v (h v) := hspec
  have hmax' : ∀ v k, k ≤ K → ChainBelow R V v k → k ≤ h v := hmax
  have hins : ∀ (u : ι) (C : Finset ι), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) →
      (∀ x ∈ C, R x u) → ∀ x ∈ insert u C, ∀ y ∈ insert u C, x ≠ y → R x y ∨ R y x := by
    intro u C hCch hCu x hx y hy hxy
    rcases Finset.mem_insert.1 hx with hxu | hxC
    · rcases Finset.mem_insert.1 hy with hyu | hyC
      · exact absurd (hxu.trans hyu.symm) hxy
      · rw [hxu]; exact Or.inr (hCu y hyC)
    · rcases Finset.mem_insert.1 hy with hyu | hyC
      · rw [hyu]; exact Or.inl (hCu x hxC)
      · exact hCch x hxC y hyC hxy
  have hext : ∀ u ∈ V, ∀ v, R u v → ∀ k, ChainBelow R V u k → ChainBelow R V v (k + 1) := by
    intro u hu v huv k hk
    obtain ⟨C, hCV, hCc, hCch, hCu⟩ := hk
    have huC : u ∉ C := fun huC => hirr u (hCu u huC)
    refine ⟨insert u C, Finset.insert_subset hu hCV, ?_, hins u C hCch hCu, ?_⟩
    · rw [Finset.card_insert_of_notMem huC]; omega
    · intro x hx
      rcases Finset.mem_insert.1 hx with hxu | hxC
      · rw [hxu]; exact huv
      · exact htr _ _ _ (hCu x hxC) huv
  by_cases hex : ∃ v ∈ V, h v = K
  · left
    obtain ⟨v, hv, hvK⟩ := hex
    obtain ⟨C, hCV, hCc, hCch, hCv⟩ := hspec' v
    have hvC : v ∉ C := fun hvC => hirr v (hCv v hvC)
    refine ⟨insert v C, Finset.insert_subset hv hCV, ?_, hins v C hCch hCv⟩
    rw [Finset.card_insert_of_notMem hvC]; omega
  · right
    have hlt : ∀ v ∈ V, h v < K :=
      fun v hv => lt_of_le_of_ne (hle v) (fun heq => hex ⟨v, hv, heq⟩)
    have hstep : ∀ u ∈ V, ∀ v ∈ V, R u v → h u < h v := by
      intro u hu v _ huv
      have h1 : h u + 1 ≤ K := hlt u hu
      have h2 := hmax' v (h u + 1) h1 (hext u hu v huv (h u) (hspec' u))
      omega
    have hcardK : (Finset.range K).card * n < V.card := by
      rw [Finset.card_range]; exact hV
    obtain ⟨y, -, hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := V) (t := Finset.range K) (f := h) (n := n)
      (fun v hv => Finset.mem_range.2 (hlt v hv)) hcardK
    refine ⟨_, ?_, hcard, ?_⟩
    · exact Finset.filter_subset _ _
    · intro x hx z hz hxz
      have hx' := Finset.mem_filter.1 hx
      have hz' := Finset.mem_filter.1 hz
      have h3 := hstep x hx'.1 z hz'.1 hxz
      have h4 : h x = y := hx'.2
      have h5 : h z = y := hz'.2
      omega

/-- Squaring form of `chain_or_antichain`. -/
theorem thin_sq {ι : Type} (R : ι → ι → Prop) (hirr : ∀ x, ¬ R x x)
    (htr : ∀ x y z, R x y → R y z → R x z) (N : ℕ) (hN : 0 < N) (V : Finset ι)
    (hV : N * N ≤ V.card) :
    (∃ C : Finset ι, C ⊆ V ∧ N ≤ C.card ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y ∨ R y x) ∨
    (∃ A : Finset ι, A ⊆ V ∧ N + 1 ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ R x y) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have h1 : (K + 1) * (K + 1) = K * (K + 1) + (K + 1) := by ring
  have h2 : K * (K + 1) < V.card := by omega
  exact chain_or_antichain R hirr htr K (K + 1) V h2

/-! ### Phase 1: clusters -/

/-- Invariant of the cluster phase after the occurrences `0, …, k` have been handled.
`c b` is the first occurrence of the cluster containing `b`. -/
structure SweepInv {ι α : Type} [LinearOrder α] (p : ι → ℕ → α) (W : Finset ι) (k : ℕ)
    (c : ℕ → ℕ) : Prop where
  le_self : ∀ b, b ≤ k → c b ≤ b
  mono : ∀ b₁ b₂, b₁ ≤ b₂ → b₂ ≤ k → c b₁ ≤ c b₂
  idem : c (c k) = c k
  cut : ∀ b₁ b₂, b₁ ≤ k → b₂ ≤ k → c b₁ < c b₂ → ∀ i ∈ W, ∀ l ∈ W, p i b₁ < p l b₂
  block : ∀ i ∈ W, ∀ l ∈ W, i ≠ l → ∀ γ,
    (∀ b₁ b₂, b₁ ≤ k → b₂ ≤ k → c b₁ = γ → c b₂ = γ → p i b₁ < p l b₂) ∨
    (∀ b₁ b₂, b₁ ≤ k → b₂ ≤ k → c b₁ = γ → c b₂ = γ → p l b₁ < p i b₂)

theorem sweep_step {ι α : Type} [LinearOrder α] (d : ℕ) (p : ι → ℕ → α)
    (hmono : ∀ i b₁ b₂, b₁ < b₂ → b₂ < d → p i b₁ < p i b₂)
    (hinj : ∀ i l b₁ b₂, b₁ < d → b₂ < d → p i b₁ = p l b₂ → i = l)
    {k : ℕ} (hk : k + 1 < d) {W : Finset ι} {c : ℕ → ℕ} (hInv : SweepInv p W k c)
    {N : ℕ} (hN : 0 < N) (hW : N * N ≤ W.card) :
    ∃ W' : Finset ι, W' ⊆ W ∧ N ≤ W'.card ∧ ∃ c' : ℕ → ℕ, SweepInv p W' (k + 1) c' := by
  classical
  have hle : ∀ i b₁ b₂, b₁ ≤ b₂ → b₂ < d → p i b₁ ≤ p i b₂ := by
    intro i b₁ b₂ h12 h2
    rcases Nat.eq_or_lt_of_le h12 with h | h
    · rw [h]
    · exact le_of_lt (hmono i b₁ b₂ h h2)
  obtain ⟨h_self, h_mono, h_idem, h_cut, h_block⟩ := hInv
  have hak : c k ≤ k := h_self k le_rfl
  have had : c k < d := by omega
  have hkd : k < d := by omega
  have hcase : ∀ b, b ≤ k + 1 → b ≤ k ∨ b = k + 1 := fun b hb => by omega
  have hirr : ∀ x : ι, ¬ (p x (k + 1) < p x (c k)) :=
    fun x => not_lt.2 (hle x (c k) (k + 1) (by omega) hk)
  have htr : ∀ x y z : ι, p x (k + 1) < p y (c k) → p y (k + 1) < p z (c k) →
      p x (k + 1) < p z (c k) :=
    fun x y z h1 h2 => lt_trans (lt_of_lt_of_le h1 (hle y (c k) (k + 1) (by omega) hk)) h2
  rcases thin_sq (fun i l : ι => p i (k + 1) < p l (c k)) hirr htr N hN W hW with
    ⟨C, hCW, hCcard, hC⟩ | ⟨A, hAW, hAcard, hA⟩
  · -- chain: occurrence `k + 1` joins the open cluster
    have hC' : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        p x (k + 1) < p y (c k) ∨ p y (k + 1) < p x (c k) := hC
    obtain ⟨c', e1, e2⟩ : ∃ c' : ℕ → ℕ, (∀ b, b ≤ k → c' b = c b) ∧ c' (k + 1) = c k :=
      ⟨fun b => if b ≤ k then c b else c k, fun b hb => ite_eq_left hb, ite_eq_right (by omega)⟩
    have s' : ∀ b, b ≤ k + 1 → c' b ≤ b := by
      intro b hb
      rcases hcase b hb with h | h
      · rw [e1 b h]; exact h_self b h
      · rw [h, e2]; omega
    refine ⟨C, hCW, hCcard, c', s', ?_, ?_, ?_, ?_⟩
    · -- mono
      intro b₁ b₂ h12 h2
      rcases hcase b₂ h2 with g2 | g2
      · rw [e1 b₁ (by omega), e1 b₂ g2]; exact h_mono b₁ b₂ h12 g2
      · rcases hcase b₁ (le_trans h12 h2) with g1 | g1
        · rw [g2, e2, e1 b₁ g1]; exact h_mono b₁ k g1 le_rfl
        · rw [g1, g2]
    · -- idem
      rw [e2, e1 (c k) hak]; exact h_idem
    · -- cut
      intro b₁ b₂ h1 h2 hlt i hi l hl
      rcases hcase b₁ h1 with g1 | g1
      · rcases hcase b₂ h2 with g2 | g2
        · rw [e1 b₁ g1, e1 b₂ g2] at hlt
          exact h_cut b₁ b₂ g1 g2 hlt i (hCW hi) l (hCW hl)
        · rw [e1 b₁ g1, g2, e2] at hlt
          rw [g2]
          exact lt_of_lt_of_le (h_cut b₁ k g1 le_rfl hlt i (hCW hi) l (hCW hl))
            (hle l k (k + 1) (by omega) hk)
      · rcases hcase b₂ h2 with g2 | g2
        · rw [g1, e2, e1 b₂ g2] at hlt
          exact absurd (h_mono b₂ k g2 le_rfl) (not_le.2 hlt)
        · rw [g1, g2] at hlt
          exact absurd hlt (lt_irrefl _)
    · -- block
      intro i hi l hl hil γ
      by_cases hγ : γ = c k
      · rcases hC' i hi l hl hil with hR | hR
        · left
          intro b₁ b₂ h1 h2 _ hc2
          have h3 := s' b₂ h2
          have hb2 : c k ≤ b₂ := by omega
          exact lt_of_le_of_lt (hle i b₁ (k + 1) h1 hk)
            (lt_of_lt_of_le hR (hle l (c k) b₂ hb2 (by omega)))
        · right
          intro b₁ b₂ h1 h2 _ hc2
          have h3 := s' b₂ h2
          have hb2 : c k ≤ b₂ := by omega
          exact lt_of_le_of_lt (hle l b₁ (k + 1) h1 hk)
            (lt_of_lt_of_le hR (hle i (c k) b₂ hb2 (by omega)))
      · have hb : ∀ b, b ≤ k + 1 → c' b = γ → b ≤ k ∧ c b = γ := by
          intro b hb hcb
          rcases hcase b hb with g | g
          · exact ⟨g, (e1 b g).symm.trans hcb⟩
          · rw [g, e2] at hcb
            exact absurd hcb.symm hγ
        rcases h_block i (hCW hi) l (hCW hl) hil γ with hold | hold
        · left
          intro b₁ b₂ h1 h2 hc1 hc2
          exact hold b₁ b₂ (hb b₁ h1 hc1).1 (hb b₂ h2 hc2).1 (hb b₁ h1 hc1).2 (hb b₂ h2 hc2).2
        · right
          intro b₁ b₂ h1 h2 hc1 hc2
          exact hold b₁ b₂ (hb b₁ h1 hc1).1 (hb b₂ h2 hc2).1 (hb b₁ h1 hc1).2 (hb b₂ h2 hc2).2
  · -- antichain: a global cut before occurrence `k + 1`, which opens a new cluster
    have hA' : ∀ x ∈ A, ∀ y ∈ A, p y (c k) ≤ p x (k + 1) :=
      fun x hx y hy => not_lt.1 (hA x hx y hy)
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨t, htA, htmax⟩ := Finset.exists_max_image A (fun i => p i (c k)) hAne
    have htmax' : ∀ x ∈ A, p x (c k) ≤ p t (c k) := htmax
    have hsub : A.erase t ⊆ W := fun x hx => hAW (Finset.mem_of_mem_erase hx)
    have hcutnew : ∀ i ∈ A.erase t, ∀ l ∈ A.erase t, p i k < p l (k + 1) := by
      intro i hi l hl
      have hit : i ≠ t := (Finset.mem_erase.1 hi).1
      have hiA : i ∈ A := (Finset.mem_erase.1 hi).2
      have hlA : l ∈ A := Finset.mem_of_mem_erase hl
      have h1 : p i (c k) < p t (c k) :=
        lt_of_le_of_ne (htmax' i hiA) (fun h => hit (hinj i t (c k) (c k) had had h))
      have h2 : p i k < p t (c k) := by
        rcases h_block i (hAW hiA) t (hAW htA) hit (c k) with hb | hb
        · exact hb k (c k) le_rfl hak rfl h_idem
        · exact absurd (hb (c k) (c k) hak hak h_idem h_idem) (not_lt.2 (le_of_lt h1))
      exact lt_of_lt_of_le h2 (hA' l hlA t htA)
    obtain ⟨c', e1, e2⟩ : ∃ c' : ℕ → ℕ, (∀ b, b ≤ k → c' b = c b) ∧ c' (k + 1) = k + 1 :=
      ⟨fun b => if b ≤ k then c b else k + 1, fun b hb => ite_eq_left hb, ite_eq_right (by omega)⟩
    have s' : ∀ b, b ≤ k + 1 → c' b ≤ b := by
      intro b hb
      rcases hcase b hb with h | h
      · rw [e1 b h]; exact h_self b h
      · rw [h, e2]
    refine ⟨A.erase t, hsub, ?_, c', s', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem htA]; omega
    · -- mono
      intro b₁ b₂ h12 h2
      rcases hcase b₂ h2 with g2 | g2
      · rw [e1 b₁ (by omega), e1 b₂ g2]; exact h_mono b₁ b₂ h12 g2
      · have h3 := s' b₁ (le_trans h12 h2)
        rw [g2, e2]; omega
    · -- idem
      exact congrArg c' e2
    · -- cut
      intro b₁ b₂ h1 h2 hlt i hi l hl
      rcases hcase b₁ h1 with g1 | g1
      · rcases hcase b₂ h2 with g2 | g2
        · rw [e1 b₁ g1, e1 b₂ g2] at hlt
          exact h_cut b₁ b₂ g1 g2 hlt i (hsub hi) l (hsub hl)
        · rw [g2]
          exact lt_of_le_of_lt (hle i b₁ k g1 hkd) (hcutnew i hi l hl)
      · rcases hcase b₂ h2 with g2 | g2
        · rw [g1, e2, e1 b₂ g2] at hlt
          have h3 := h_self b₂ g2
          omega
        · rw [g1, g2] at hlt
          exact absurd hlt (lt_irrefl _)
    · -- block
      intro i hi l hl hil γ
      by_cases hγ : γ = k + 1
      · have hb : ∀ b, b ≤ k + 1 → c' b = γ → b = k + 1 := by
          intro b hb hcb
          rcases hcase b hb with g | g
          · rw [e1 b g] at hcb
            have h3 := h_self b g
            omega
          · exact g
        rcases lt_or_gt_of_ne (fun h => hil (hinj i l (k + 1) (k + 1) hk hk h)) with h | h
        · left
          intro b₁ b₂ h1 h2 hc1 hc2
          rw [hb b₁ h1 hc1, hb b₂ h2 hc2]; exact h
        · right
          intro b₁ b₂ h1 h2 hc1 hc2
          rw [hb b₁ h1 hc1, hb b₂ h2 hc2]; exact h
      · have hb : ∀ b, b ≤ k + 1 → c' b = γ → b ≤ k ∧ c b = γ := by
          intro b hb hcb
          rcases hcase b hb with g | g
          · exact ⟨g, (e1 b g).symm.trans hcb⟩
          · rw [g, e2] at hcb
            exact absurd hcb.symm hγ
        rcases h_block i (hsub hi) l (hsub hl) hil γ with hold | hold
        · left
          intro b₁ b₂ h1 h2 hc1 hc2
          exact hold b₁ b₂ (hb b₁ h1 hc1).1 (hb b₂ h2 hc2).1 (hb b₁ h1 hc1).2 (hb b₂ h2 hc2).2
        · right
          intro b₁ b₂ h1 h2 hc1 hc2
          exact hold b₁ b₂ (hb b₁ h1 hc1).1 (hb b₂ h2 hc2).1 (hb b₁ h1 hc1).2 (hb b₂ h2 hc2).2

theorem thin_pow_sq (M e : ℕ) : M ^ 2 ^ e * M ^ 2 ^ e = M ^ 2 ^ (e + 1) := by
  rw [← pow_add, ← two_mul, ← pow_succ']

theorem sweep_phase {ι α : Type} [LinearOrder α] (d : ℕ) (p : ι → ℕ → α)
    (hmono : ∀ i b₁ b₂, b₁ < b₂ → b₂ < d → p i b₁ < p i b₂)
    (hinj : ∀ i l b₁ b₂, b₁ < d → b₂ < d → p i b₁ = p l b₂ → i = l)
    (M : ℕ) (hM : 0 < M) :
    ∀ k, k < d → ∀ (e : ℕ) (V : Finset ι), M ^ 2 ^ (e + k) ≤ V.card →
      ∃ W : Finset ι, W ⊆ V ∧ M ^ 2 ^ e ≤ W.card ∧ ∃ c : ℕ → ℕ, SweepInv p W k c := by
  intro k
  induction k with
  | zero =>
    intro hk e V hV
    refine ⟨V, Finset.Subset.refl V, hV, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro b _; exact Nat.zero_le b
    · intro b₁ b₂ _ _; exact le_rfl
    · rfl
    · intro b₁ b₂ _ _ h; exact absurd h (Nat.lt_irrefl 0)
    · intro i _ l _ hil γ
      rcases lt_or_gt_of_ne (fun h => hil (hinj i l 0 0 hk hk h)) with h | h
      · left
        intro b₁ b₂ h1 h2 _ _
        have g1 : b₁ = 0 := by omega
        have g2 : b₂ = 0 := by omega
        rw [g1, g2]; exact h
      · right
        intro b₁ b₂ h1 h2 _ _
        have g1 : b₁ = 0 := by omega
        have g2 : b₂ = 0 := by omega
        rw [g1, g2]; exact h
  | succ k ih =>
    intro hk e V hV
    have e' : e + 1 + k = e + (k + 1) := by omega
    have hV' : M ^ 2 ^ (e + 1 + k) ≤ V.card := by rw [e']; exact hV
    obtain ⟨W₁, hW₁V, hW₁c, c, hInv⟩ := ih (by omega) (e + 1) V hV'
    have hW₁c' : M ^ 2 ^ e * M ^ 2 ^ e ≤ W₁.card := by rw [thin_pow_sq]; exact hW₁c
    obtain ⟨W₂, hW₂, hW₂c, c', hInv'⟩ :=
      sweep_step d p hmono hinj hk hInv (N := M ^ 2 ^ e) (Nat.pow_pos hM) hW₁c'
    exact ⟨W₂, fun x hx => hW₁V (hW₂ hx), hW₂c, c', hInv'⟩

/-! ### Phase 2: directions -/

/-- Inside cluster `γ`, all reads of `i` precede all reads of `l`. -/
def BlockBefore {ι α : Type} [LT α] (d : ℕ) (p : ι → ℕ → α) (c : ℕ → ℕ) (γ : ℕ)
    (i l : ι) : Prop :=
  ∀ b₁ b₂, b₁ < d → b₂ < d → c b₁ = γ → c b₂ = γ → p i b₁ < p l b₂

theorem dir_step {ι α : Type} [LinearOrder ι] [LinearOrder α] (d : ℕ) (p : ι → ℕ → α)
    (c : ℕ → ℕ) (γ : ℕ) (W : Finset ι)
    (hblock : ∀ i ∈ W, ∀ l ∈ W, i ≠ l → BlockBefore d p c γ i l ∨ BlockBefore d p c γ l i)
    (N : ℕ) (hN : 0 < N) (hW : N * N ≤ W.card) :
    ∃ W' : Finset ι, W' ⊆ W ∧ N ≤ W'.card ∧ ∃ t : Bool, ∀ i ∈ W', ∀ l ∈ W', i < l →
      (t = true → BlockBefore d p c γ i l) ∧ (t = false → BlockBefore d p c γ l i) := by
  have hirr : ∀ x : ι, ¬ (x < x ∧ BlockBefore d p c γ x x) := fun x h => lt_irrefl x h.1
  have htr : ∀ x y z : ι, (x < y ∧ BlockBefore d p c γ x y) →
      (y < z ∧ BlockBefore d p c γ y z) → (x < z ∧ BlockBefore d p c γ x z) := by
    intro x y z h1 h2
    refine ⟨lt_trans h1.1 h2.1, ?_⟩
    intro b₁ b₂ hb₁ hb₂ hc₁ hc₂
    exact lt_trans (h1.2 b₁ b₁ hb₁ hb₁ hc₁ hc₁) (h2.2 b₁ b₂ hb₁ hb₂ hc₁ hc₂)
  rcases thin_sq (fun i l : ι => i < l ∧ BlockBefore d p c γ i l) hirr htr N hN W hW with
    ⟨C, hCW, hCcard, hC⟩ | ⟨A, hAW, hAcard, hA⟩
  · have hC' : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        (x < y ∧ BlockBefore d p c γ x y) ∨ (y < x ∧ BlockBefore d p c γ y x) := hC
    refine ⟨C, hCW, hCcard, true, ?_⟩
    intro i hi l hl hil
    refine ⟨fun _ => ?_, fun h => by cases h⟩
    rcases hC' i hi l hl (ne_of_lt hil) with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 (le_of_lt hil))
  · have hA' : ∀ x ∈ A, ∀ y ∈ A, ¬ (x < y ∧ BlockBefore d p c γ x y) := hA
    refine ⟨A, hAW, by omega, false, ?_⟩
    intro i hi l hl hil
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    rcases hblock i (hAW hi) l (hAW hl) (ne_of_lt hil) with h | h
    · exact absurd ⟨hil, h⟩ (hA' i hi l hl)
    · exact h

theorem dir_phase {ι α : Type} [LinearOrder ι] [LinearOrder α] (d : ℕ) (p : ι → ℕ → α)
    (c : ℕ → ℕ) (W₀ : Finset ι)
    (hblock : ∀ i ∈ W₀, ∀ l ∈ W₀, i ≠ l → ∀ γ,
      BlockBefore d p c γ i l ∨ BlockBefore d p c γ l i)
    (M : ℕ) (hM : 0 < M) :
    ∀ g e : ℕ, M ^ 2 ^ (e + g) ≤ W₀.card →
      ∃ W : Finset ι, W ⊆ W₀ ∧ M ^ 2 ^ e ≤ W.card ∧ ∃ dir : ℕ → Bool, ∀ γ, γ < g →
        ∀ i ∈ W, ∀ l ∈ W, i < l →
          (dir γ = true → BlockBefore d p c γ i l) ∧
          (dir γ = false → BlockBefore d p c γ l i) := by
  intro g
  induction g with
  | zero =>
    intro e hW
    exact ⟨W₀, Finset.Subset.refl W₀, hW, fun _ => true,
      fun γ hγ => absurd hγ (Nat.not_lt_zero γ)⟩
  | succ g ih =>
    intro e hW
    have e' : e + 1 + g = e + (g + 1) := by omega
    have hW' : M ^ 2 ^ (e + 1 + g) ≤ W₀.card := by rw [e']; exact hW
    obtain ⟨W₁, hW₁, hW₁c, dir, hdir⟩ := ih (e + 1) hW'
    have hW₁c' : M ^ 2 ^ e * M ^ 2 ^ e ≤ W₁.card := by rw [thin_pow_sq]; exact hW₁c
    obtain ⟨W₂, hW₂, hW₂c, t, ht⟩ := dir_step d p c g W₁
      (fun i hi l hl hil => hblock i (hW₁ hi) l (hW₁ hl) hil g) (M ^ 2 ^ e)
      (Nat.pow_pos hM) hW₁c'
    obtain ⟨dir', d1, d2⟩ : ∃ dir' : ℕ → Bool, dir' g = t ∧ ∀ γ, γ ≠ g → dir' γ = dir γ :=
      ⟨fun γ => if γ = g then t else dir γ, ite_eq_left rfl, fun γ h => ite_eq_right h⟩
    refine ⟨W₂, fun x hx => hW₁ (hW₂ hx), hW₂c, dir', ?_⟩
    intro γ hγ i hi l hl hil
    by_cases hγg : γ = g
    · rw [hγg, d1]; exact ht i hi l hl hil
    · rw [d2 γ hγg]
      exact hdir γ (by omega) i (hW₂ hi) l (hW₂ hl) hil

/-- **Thinning theorem** (P2-Proof §2, "Multiplicity thinning", in a pairwise form).

`p i b` is the position of the `b`-th read (`b < d`) of letter `i`; positions of one letter
increase with `b`, and distinct letters never share a position.  From any set `V` of at least
`(m+1)^(2^(2d))` letters one can keep `m` letters `W` and group the occurrence numbers
`0, …, d-1` into consecutive clusters (`c b` is the cluster of occurrence `b`) such that
* reads in an earlier cluster precede all reads in a later cluster (global cuts), and
* inside one cluster the letters of `W` appear as blocks, in increasing letter order
  (`dir = true`) or in decreasing letter order (`dir = false`). -/
theorem exists_sweep_structure {ι α : Type} [LinearOrder ι] [LinearOrder α] (d : ℕ)
    (p : ι → ℕ → α)
    (hmono : ∀ i b₁ b₂, b₁ < b₂ → b₂ < d → p i b₁ < p i b₂)
    (hinj : ∀ i l b₁ b₂, b₁ < d → b₂ < d → p i b₁ = p l b₂ → i = l)
    (m : ℕ) (V : Finset ι) (hV : (m + 1) ^ (2 ^ (2 * d)) ≤ V.card) :
    ∃ W : Finset ι, W ⊆ V ∧ m ≤ W.card ∧ ∃ (c : ℕ → ℕ) (dir : ℕ → Bool),
      (∀ b₁ b₂, b₁ ≤ b₂ → b₂ < d → c b₁ ≤ c b₂) ∧
      (∀ b, b < d → c b < d) ∧
      (∀ b₁ b₂, b₁ < d → b₂ < d → c b₁ < c b₂ → ∀ i ∈ W, ∀ l ∈ W, p i b₁ < p l b₂) ∧
      (∀ b₁ b₂, b₁ < d → b₂ < d → c b₁ = c b₂ → ∀ i ∈ W, ∀ l ∈ W, i < l →
        (if dir (c b₁) then p i b₁ < p l b₂ else p l b₂ < p i b₁)) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · refine ⟨V, Finset.Subset.refl V, ?_, fun _ => 0, fun _ => true, ?_, ?_, ?_, ?_⟩
    · have h := hV
      rw [hd] at h
      simp at h
      omega
    · intro b₁ b₂ _ h; omega
    · intro b h; omega
    · intro b₁ b₂ h; omega
    · intro b₁ b₂ h; omega
  · have hM : 0 < m + 1 := Nat.succ_pos m
    have h1 : 2 ^ (d + (d - 1)) ≤ 2 ^ (2 * d) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsize : (m + 1) ^ 2 ^ (d + (d - 1)) ≤ V.card :=
      le_trans (Nat.pow_le_pow_right hM h1) hV
    obtain ⟨W₁, hW₁V, hW₁c, c, hInv⟩ :=
      sweep_phase d p hmono hinj (m + 1) hM (d - 1) (by omega) d V hsize
    obtain ⟨h_self, h_mono, h_idem, h_cut, h_block⟩ := hInv
    have hblock : ∀ i ∈ W₁, ∀ l ∈ W₁, i ≠ l → ∀ γ,
        BlockBefore d p c γ i l ∨ BlockBefore d p c γ l i := by
      intro i hi l hl hil γ
      rcases h_block i hi l hl hil γ with h | h
      · left
        intro b₁ b₂ g1 g2 hc1 hc2
        exact h b₁ b₂ (by omega) (by omega) hc1 hc2
      · right
        intro b₁ b₂ g1 g2 hc1 hc2
        exact h b₁ b₂ (by omega) (by omega) hc1 hc2
    have hW₁c' : (m + 1) ^ 2 ^ (0 + d) ≤ W₁.card := by rw [Nat.zero_add]; exact hW₁c
    obtain ⟨W, hWW₁, hWc, dir, hdir⟩ := dir_phase d p c W₁ hblock (m + 1) hM d 0 hW₁c'
    refine ⟨W, fun x hx => hW₁V (hWW₁ hx), ?_, c, dir, ?_, ?_, ?_, ?_⟩
    · have h := hWc
      simp at h
      omega
    · intro b₁ b₂ h12 h2
      exact h_mono b₁ b₂ h12 (by omega)
    · intro b hb
      have h3 := h_self b (by omega)
      omega
    · intro b₁ b₂ g1 g2 hlt i hi l hl
      exact h_cut b₁ b₂ (by omega) (by omega) hlt i (hWW₁ hi) l (hWW₁ hl)
    · intro b₁ b₂ g1 g2 hceq i hi l hl hil
      have h3 := h_self b₁ (by omega)
      have h4 := hdir (c b₁) (by omega) i hi l hl hil
      by_cases ht : dir (c b₁) = true
      · rw [ite_eq_left ht]
        exact h4.1 ht b₁ b₂ g1 g2 rfl hceq.symm
      · rw [ite_eq_right ht]
        have hf : dir (c b₁) = false := by simpa using ht
        exact h4.2 hf b₂ b₁ g2 g1 hceq.symm rfl

/-! ### Monochromatic increasing paths -/

/-- There is an increasing `χ`-monochromatic path in `W` with `k` edges ending at `v`. -/
def MonoPathTo {ι κ : Type} [LT ι] (col : ι → ι → κ) (W : Finset ι) (χ : κ) (v : ι)
    (k : ℕ) : Prop :=
  ∃ f : ℕ → ι, f k = v ∧ (∀ j, j ≤ k → f j ∈ W) ∧ (∀ j, j < k → f j < f (j + 1)) ∧
    (∀ j, j < k → col (f j) (f (j + 1)) = χ)

theorem monoPathTo_zero {ι κ : Type} [LT ι] (col : ι → ι → κ) (W : Finset ι) (χ : κ)
    (v : ι) (hv : v ∈ W) : MonoPathTo col W χ v 0 :=
  ⟨fun _ => v, rfl, fun _ _ => hv, fun j hj => absurd hj (Nat.not_lt_zero j),
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩

theorem monoPathTo_extend {ι κ : Type} [LT ι] (col : ι → ι → κ) (W : Finset ι) (χ : κ)
    (u v : ι) (hv : v ∈ W) (huv : u < v) (hcol : col u v = χ) (k : ℕ)
    (h : MonoPathTo col W χ u k) : MonoPathTo col W χ v (k + 1) := by
  obtain ⟨f, hfk, h1, h2, h3⟩ := h
  obtain ⟨g, g1, g2⟩ : ∃ g : ℕ → ι, (∀ j, j ≤ k → g j = f j) ∧ g (k + 1) = v :=
    ⟨fun j => if j ≤ k then f j else v, fun j hj => ite_eq_left hj, ite_eq_right (by omega)⟩
  refine ⟨g, g2, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge k j with hjk | hjk
    · have hj' : j = k + 1 := by omega
      rw [hj', g2]; exact hv
    · rw [g1 j hjk]; exact h1 j hjk
  · intro j hj
    have hj' : j ≤ k := by omega
    rw [g1 j hj']
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [g1 (j + 1) (by omega)]; exact h2 j hjk
    · have hj'' : j = k := by omega
      rw [hj'', g2, hfk]; exact huv
  · intro j hj
    have hj' : j ≤ k := by omega
    rw [g1 j hj']
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [g1 (j + 1) (by omega)]; exact h3 j hjk
    · have hj'' : j = k := by omega
      rw [hj'', g2, hfk]; exact hcol

/-- **Monochromatic increasing path** (P2-Proof §2, "simultaneous collision"): if the pairs
of a linearly ordered finite set `W` are coloured with `κ` colours and `|W| > r ^ κ`, then
there is an increasing sequence `i₀ < i₁ < ⋯ < i_r` in `W` all of whose consecutive pairs
have the same colour. -/
theorem exists_mono_path {ι κ : Type} [LinearOrder ι] [Fintype κ] (col : ι → ι → κ)
    (r : ℕ) (W : Finset ι) (hW : r ^ Fintype.card κ < W.card) :
    ∃ (f : ℕ → ι) (χ : κ), (∀ j, j ≤ r → f j ∈ W) ∧
      (∀ j, j < r → f j < f (j + 1)) ∧ (∀ j, j < r → col (f j) (f (j + 1)) = χ) := by
  classical
  by_contra hcon
  obtain ⟨ℓ, hℓle, hℓspec, hℓmax⟩ := thin_exists_height
    (fun (x : κ × ι) k => x.2 ∈ W → MonoPathTo col W x.1 x.2 k) r
    (fun x hx => monoPathTo_zero col W x.1 x.2 hx)
  have hspec' : ∀ χ, ∀ v ∈ W, MonoPathTo col W χ v (ℓ (χ, v)) :=
    fun χ v hv => hℓspec (χ, v) hv
  have hmax' : ∀ χ v k, k ≤ r → MonoPathTo col W χ v k → k ≤ ℓ (χ, v) :=
    fun χ v k hk hP => hℓmax (χ, v) k hk (fun _ => hP)
  have hlt : ∀ χ, ∀ v ∈ W, ℓ (χ, v) < r := by
    intro χ v hv
    refine lt_of_le_of_ne (hℓle (χ, v)) (fun heq => hcon ?_)
    obtain ⟨f, -, h1, h2, h3⟩ := hspec' χ v hv
    rw [heq] at h1 h2 h3
    exact ⟨f, χ, h1, h2, h3⟩
  have hstep : ∀ u ∈ W, ∀ v ∈ W, u < v → ℓ (col u v, u) < ℓ (col u v, v) := by
    intro u hu v hv huv
    have h1 : ℓ (col u v, u) + 1 ≤ r := hlt (col u v) u hu
    have h2 := hmax' (col u v) v (ℓ (col u v, u) + 1) h1
      (monoPathTo_extend col W (col u v) u v hv huv rfl _ (hspec' (col u v) u hu))
    omega
  have hcard : W.card ≤ (Fintype.piFinset (fun _ : κ => Finset.range r)).card := by
    refine Finset.card_le_card_of_injOn (fun v χ => ℓ (χ, v)) ?_ ?_
    · intro v hv
      have hv' : v ∈ W := Finset.mem_coe.1 hv
      exact Finset.mem_coe.2
        (Fintype.mem_piFinset.2 (fun χ => Finset.mem_range.2 (hlt χ v hv')))
    · intro u hu v hv huv
      have hu' : u ∈ W := Finset.mem_coe.1 hu
      have hv' : v ∈ W := Finset.mem_coe.1 hv
      have huv' : ∀ χ, ℓ (χ, u) = ℓ (χ, v) := fun χ => congrFun huv χ
      rcases lt_trichotomy u v with h | h | h
      · have h1 := hstep u hu' v hv' h
        have h2 := huv' (col u v)
        omega
      · exact h
      · have h1 := hstep v hv' u hu' h
        have h2 := huv' (col v u)
        omega
  have hpi : (Fintype.piFinset (fun _ : κ => Finset.range r)).card = r ^ Fintype.card κ := by
    simp [Fintype.card_piFinset]
  rw [hpi] at hcard
  exact absurd hW (not_lt.2 hcard)

end GenusReadBounds
