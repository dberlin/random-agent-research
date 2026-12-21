import Mathlib
import Basic
import Thinning

/-!
# The uniform stretch bound (P2-Proof §2)
-/

namespace GenusReadBounds

/-! ### Chains of inequalities -/

theorem col_chain_le_aux {α : Type} [Preorder α] (t : ℕ → α) (r : ℕ)
    (h : ∀ j, j < r → t j ≤ t (j + 1)) : ∀ e i, i + e ≤ r → t i ≤ t (i + e) := by
  intro e
  induction e with
  | zero => intro i _; exact le_rfl
  | succ e ih =>
    intro i hi
    exact le_trans (ih i (by omega)) (h (i + e) (by omega))

theorem col_chain_le {α : Type} [Preorder α] (t : ℕ → α) (r : ℕ)
    (h : ∀ j, j < r → t j ≤ t (j + 1)) : ∀ i j, i ≤ j → j ≤ r → t i ≤ t j := by
  intro i j hij hj
  have h1 := col_chain_le_aux t r h (j - i) i (by omega)
  have e : i + (j - i) = j := by omega
  rw [e] at h1
  exact h1

theorem col_chain_lt {α : Type} [Preorder α] (t : ℕ → α) (r : ℕ)
    (h : ∀ j, j < r → t j < t (j + 1)) : ∀ i j, i < j → j ≤ r → t i < t j := by
  intro i j hij hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact lt_of_le_of_lt
    (col_chain_le t r (fun j' hj' => le_of_lt (h j' hj')) i k (by omega) (by omega))
    (h k (by omega))

/-! ### Ordered products over intervals of positions -/

section ProdRange

variable {G : Type} [Monoid G]

/-- The ordered product `F a * F (a+1) * ⋯ * F (b-1)`. -/
def col_prodRange (F : ℕ → G) (a b : ℕ) : G := ((List.Ico a b).map F).prod

theorem col_prodRange_split (F : ℕ → G) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    col_prodRange F a c = col_prodRange F a b * col_prodRange F b c := by
  unfold col_prodRange
  rw [← List.Ico.append_consecutive hab hbc, List.map_append, List.prod_append]

theorem col_prodRange_congr {F F' : ℕ → G} {a b : ℕ}
    (h : ∀ u, a ≤ u → u < b → F u = F' u) : col_prodRange F a b = col_prodRange F' a b := by
  unfold col_prodRange
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [List.Ico.mem] at hu
  exact h u hu.1 hu.2

theorem col_prodRange_one {F : ℕ → G} {a b : ℕ} (h : ∀ u, a ≤ u → u < b → F u = 1) :
    col_prodRange F a b = 1 := by
  unfold col_prodRange
  apply List.prod_eq_one
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [List.Ico.mem] at hu
  exact h u hu.1 hu.2

theorem col_prodRange_self (F : ℕ → G) (a : ℕ) : col_prodRange F a a = 1 :=
  col_prodRange_one (fun _ h1 h2 => absurd h2 (not_lt.2 h1))

theorem col_prodRange_succ_left (F : ℕ → G) {a b : ℕ} (h : a < b) :
    col_prodRange F a b = F a * col_prodRange F (a + 1) b := by
  unfold col_prodRange
  rw [List.Ico.eq_cons h, List.map_cons, List.prod_cons]

/-- Telescoping along increasing breakpoints. -/
theorem col_prodRange_telescope (F : ℕ → G) (t : ℕ → ℕ) :
    ∀ r, (∀ j, j < r → t j ≤ t (j + 1)) →
      col_prodRange F (t 0) (t r) =
        ((List.range r).map fun j => col_prodRange F (t j) (t (j + 1))).prod := by
  intro r
  induction r with
  | zero => intro _; simp [col_prodRange_self]
  | succ r ih =>
    intro h
    have hmono : t 0 ≤ t r :=
      col_chain_le t r (fun j hj => h j (by omega)) 0 r (Nat.zero_le r) le_rfl
    rw [col_prodRange_split F hmono (h r (Nat.lt_succ_self r)), ih (fun j hj => h j (by omega)),
      List.range_succ, List.map_append, List.prod_append]
    simp

/-- Telescoping along decreasing breakpoints. -/
theorem col_prodRange_telescope_rev (F : ℕ → G) (e : ℕ → ℕ) :
    ∀ r, (∀ j, j < r → e (j + 1) ≤ e j) →
      col_prodRange F (e r) (e 0) =
        ((List.range r).reverse.map fun j => col_prodRange F (e (j + 1)) (e j)).prod := by
  intro r
  induction r with
  | zero => intro _; simp [col_prodRange_self]
  | succ r ih =>
    intro h
    have hmono : ∀ j, j ≤ r → e j ≤ e 0 := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ j ihj => intro hj; exact le_trans (h j (by omega)) (ihj (by omega))
    rw [col_prodRange_split F (h r (Nat.lt_succ_self r)) (hmono r le_rfl),
      ih (fun j hj => h j (by omega)), List.range_succ, List.reverse_append, List.map_append,
      List.prod_append]
    simp

/-- A block of positions carrying a list (padded with ones) multiplies to the list product. -/
theorem col_prodRange_block {β : Type} (g : β → G) :
    ∀ (l : List β) (F : ℕ → G) (a Λ : ℕ), l.length ≤ Λ →
      (∀ t, t < Λ → F (a + t) = (l[t]?).elim 1 g) →
      col_prodRange F a (a + Λ) = (l.map g).prod := by
  intro l
  induction l with
  | nil =>
    intro F a Λ _ hF
    rw [List.map_nil, List.prod_nil]
    apply col_prodRange_one
    intro u h1 h2
    have h3 := hF (u - a) (by omega)
    have e : a + (u - a) = u := by omega
    rw [e] at h3
    rw [h3]
    simp
  | cons I l ih =>
    intro F a Λ hl hF
    obtain ⟨Λ', rfl⟩ : ∃ Λ', Λ = Λ' + 1 := ⟨Λ - 1, by simp at hl; omega⟩
    have hl' : l.length ≤ Λ' := by simpa using hl
    have h0 := hF 0 (by omega)
    simp at h0
    have hF' : ∀ t, t < Λ' → F (a + 1 + t) = (l[t]?).elim 1 g := by
      intro t ht
      have h3 := hF (t + 1) (by omega)
      have e : a + (t + 1) = a + 1 + t := by omega
      rw [e] at h3
      rw [h3]
      simp
    have h4 := ih F (a + 1) Λ' hl' hF'
    have e : a + (Λ' + 1) = a + 1 + Λ' := by omega
    rw [col_prodRange_succ_left F (show a < a + (Λ' + 1) by omega), List.map_cons,
      List.prod_cons, h0, e, h4]

theorem col_ofFn_prod (n : ℕ) (x : ℕ → G) :
    (List.ofFn fun v : Fin n => x v).prod = col_prodRange x 0 n := by
  unfold col_prodRange
  rw [List.Ico.zero_bot]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

end ProdRange

/-! ### Lists as functions of the index -/

theorem col_range_getD {α : Type} (a : α) (l : List α) (r : ℕ) (h : l.length = r) :
    (List.range r).map (fun j => l.getD j a) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem col_map_getD {α β : Type} (τ : α → β) (a : α) (l : List α) (r : ℕ) (h : l.length = r) :
    (List.range r).map (fun j => τ (l.getD j a)) = l.map τ := by
  have h1 := congrArg (List.map τ) (col_range_getD a l r h)
  rw [List.map_map] at h1
  exact h1

theorem col_map_getD_rev {α β : Type} (τ : α → β) (a : α) (l : List α) (r : ℕ)
    (h : l.length = r) :
    (List.range r).reverse.map (fun j => τ (l.getD j a)) = l.reverse.map τ := by
  rw [List.map_reverse, col_map_getD τ a l r h, List.map_reverse]

/-! ### Inputs supported on an increasing sequence of positions -/

open Classical in
/-- The word (indexed by `ℕ`) having the letter `a j` at position `t j` (`j < r`) and `1`
elsewhere. -/
noncomputable def col_xN {G : Type} [One G] (r : ℕ) (t : ℕ → ℕ) (a : ℕ → G) (u : ℕ) : G :=
  if h : ∃ j, j < r ∧ t j = u then a (Classical.choose h) else 1

theorem col_xN_hit {G : Type} [One G] (r : ℕ) (t : ℕ → ℕ) (a : ℕ → G)
    (hinj : ∀ i j, i < r → j < r → t i = t j → i = j) (j : ℕ) (hj : j < r) :
    col_xN r t a (t j) = a j := by
  have h : ∃ i, i < r ∧ t i = t j := ⟨j, hj, rfl⟩
  unfold col_xN
  rw [dite_eq_left h]
  have hs := Classical.choose_spec h
  rw [hinj _ _ hs.1 hj hs.2]

theorem col_xN_miss {G : Type} [One G] (r : ℕ) (t : ℕ → ℕ) (a : ℕ → G) (u : ℕ)
    (h : ∀ j, j < r → t j ≠ u) : col_xN r t a u = 1 := by
  unfold col_xN
  exact dite_eq_right (fun ⟨j, hj, e⟩ => h j hj e)

theorem col_prod_xN {G : Type} [Monoid G] (n r : ℕ) (t : ℕ → ℕ) (a : ℕ → G)
    (ht : ∀ j, j < r → t j < t (j + 1)) (hn : ∀ j, j < r → t j < n) :
    col_prodRange (col_xN r t a) 0 n = ((List.range r).map a).prod := by
  have hlt := col_chain_lt t r ht
  have hinj : ∀ i j, i < r → j < r → t i = t j → i = j := by
    intro i j hi hj h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · have := hlt i j h' (le_of_lt hj); omega
    · exact h'
    · have := hlt j i h' (le_of_lt hi); omega
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : ℕ → ℕ, (∀ j, j < r → τ j = t j) ∧ τ r = n :=
    ⟨fun j => if j < r then t j else n, fun j hj => ite_eq_left hj,
      ite_eq_right (Nat.lt_irrefl r)⟩
  have hτlt : ∀ j, j < r → τ j < τ (j + 1) := by
    intro j hj
    rw [hτ1 j hj]
    rcases Nat.lt_or_ge (j + 1) r with h | h
    · rw [hτ1 (j + 1) h]; exact ht j hj
    · have e : j + 1 = r := by omega
      rw [e, hτ2]; exact hn j hj
  have hτmono : ∀ j, j < r → τ j ≤ τ (j + 1) := fun j hj => le_of_lt (hτlt j hj)
  have h0 : col_prodRange (col_xN r t a) 0 (τ 0) = 1 := by
    apply col_prodRange_one
    intro u _ hu
    apply col_xN_miss
    intro j hj hju
    have h0r : 0 < r := by omega
    rw [hτ1 0 h0r] at hu
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h] at hju; omega
    · have := hlt 0 j h (le_of_lt hj); omega
  have hfac : ∀ j, j < r → col_prodRange (col_xN r t a) (τ j) (τ (j + 1)) = a j := by
    intro j hj
    have hrest : col_prodRange (col_xN r t a) (τ j + 1) (τ (j + 1)) = 1 := by
      apply col_prodRange_one
      intro u hu1 hu2
      apply col_xN_miss
      intro i hi hiu
      rw [hτ1 j hj] at hu1
      rcases Nat.lt_or_ge j i with h | h
      · have hj1 : j + 1 < r := by omega
        rw [hτ1 (j + 1) hj1] at hu2
        rcases Nat.eq_or_lt_of_le (show j + 1 ≤ i from h) with e | e
        · rw [← e] at hiu; omega
        · have := hlt (j + 1) i e (le_of_lt hi); omega
      · rcases Nat.eq_or_lt_of_le h with e | e
        · rw [e] at hiu; omega
        · have := hlt i j e (le_of_lt hj); omega
    rw [col_prodRange_succ_left _ (hτlt j hj), hrest, mul_one, hτ1 j hj,
      col_xN_hit r t a hinj j hj]
  have hn0 : τ 0 ≤ n := by
    have := col_chain_le τ r hτmono 0 r (Nat.zero_le r) le_rfl
    rw [hτ2] at this
    exact this
  have key := col_prodRange_telescope (col_xN r t a) τ r hτmono
  rw [hτ2] at key
  rw [col_prodRange_split _ (Nat.zero_le (τ 0)) hn0, h0, one_mul, key]
  congr 1
  apply List.map_congr_left
  intro j hj
  exact hfac j (List.mem_range.1 hj)

/-! ### The abstract region lemma -/

/-- If the active positions are covered by finitely many regions which are pairwise ordered
or equal, each of which is `Ind`, and `Ind` holds on intervals without active positions and is
transitive, then `Ind x y` for all `x ≤ y` that do not cut a region. -/
theorem col_regions (Ind : ℕ → ℕ → Prop) (act : ℕ → Prop) (d : ℕ) (A Bd : ℕ → ℕ)
    (htrans : ∀ a b c, a ≤ b → b ≤ c → Ind a b → Ind b c → Ind a c)
    (hfree : ∀ x y, x ≤ y → (∀ u, x ≤ u → u < y → ¬ act u) → Ind x y)
    (hcover : ∀ u, act u → ∃ b, b < d ∧ A b ≤ u ∧ u < Bd b)
    (hle : ∀ b, b < d → A b ≤ Bd b)
    (hind : ∀ b, b < d → Ind (A b) (Bd b))
    (hord : ∀ b b', b < b' → b' < d → Bd b ≤ A b' ∨ (A b = A b' ∧ Bd b = Bd b')) :
    ∀ K, K ≤ d → ∀ x y, x ≤ y → (∀ b, b < d → x ≤ A b ∨ Bd b ≤ x) →
      (∀ b, b < d → y ≤ A b ∨ Bd b ≤ y) →
      (∀ b, K ≤ b → b < d → Bd b ≤ x ∨ y ≤ A b) → Ind x y := by
  intro K
  induction K with
  | zero =>
    intro _ x y hxy _ _ hdis
    refine hfree x y hxy ?_
    intro u hxu huy hact
    obtain ⟨b, hb, h1, h2⟩ := hcover u hact
    rcases hdis b (Nat.zero_le b) hb with h | h
    · omega
    · omega
  | succ K ih =>
    intro hK x y hxy hx hy hdis
    have hKd : K < d := hK
    have ih' := ih (le_of_lt hKd)
    by_cases hK' : Bd K ≤ x ∨ y ≤ A K
    · refine ih' x y hxy hx hy ?_
      intro b hb hbd
      rcases Nat.eq_or_lt_of_le hb with h | h
      · rw [← h]; exact hK'
      · exact hdis b h hbd
    · have hK1 : ¬ Bd K ≤ x := fun h => hK' (Or.inl h)
      have hK2 : ¬ y ≤ A K := fun h => hK' (Or.inr h)
      have h1 : x ≤ A K := by
        rcases hx K hKd with h | h
        · exact h
        · exact absurd h hK1
      have h2 : Bd K ≤ y := by
        rcases hy K hKd with h | h
        · exact absurd h hK2
        · exact h
      have h3 := hle K hKd
      have hAK : ∀ b, b < d → A K ≤ A b ∨ Bd b ≤ A K := by
        intro b hb
        rcases Nat.lt_trichotomy b K with h | h | h
        · rcases hord b K h hKd with h' | ⟨h', _⟩
          · right; exact h'
          · left; omega
        · left; rw [h]
        · rcases hord K b h hb with h' | ⟨h', _⟩
          · left; omega
          · left; omega
      have hBK : ∀ b, b < d → Bd K ≤ A b ∨ Bd b ≤ Bd K := by
        intro b hb
        rcases Nat.lt_trichotomy b K with h | h | h
        · rcases hord b K h hKd with h' | ⟨_, h'⟩
          · right; omega
          · right; omega
        · right; rw [h]
        · rcases hord K b h hb with h' | ⟨_, h'⟩
          · left; exact h'
          · right; omega
      have hI1 : Ind x (A K) := by
        refine ih' x (A K) h1 hx hAK ?_
        intro b hb hbd
        right
        rcases Nat.eq_or_lt_of_le hb with h | h
        · rw [← h]
        · rcases hord K b h hbd with h' | ⟨h', _⟩
          · omega
          · omega
      have hI3 : Ind (Bd K) y := by
        refine ih' (Bd K) y h2 hBK hy ?_
        intro b hb hbd
        rcases Nat.eq_or_lt_of_le hb with h | h
        · left; rw [← h]
        · rcases hdis b h hbd with h' | h'
          · left; omega
          · right; exact h'
      exact htrans x (A K) y h1 (le_trans h3 h2) hI1
        (htrans (A K) (Bd K) y h3 h2 (hind K hKd) hI3)

/-! ### Clusters: first and last occurrence -/

theorem col_exists_ends (d : ℕ) (c : ℕ → ℕ) : ∃ lo hi : ℕ → ℕ, ∀ b, b < d →
    lo (c b) < d ∧ c (lo (c b)) = c b ∧ hi (c b) < d ∧ c (hi (c b)) = c b ∧
      ∀ b', b' < d → c b' = c b → lo (c b) ≤ b' ∧ b' ≤ hi (c b) := by
  classical
  refine ⟨fun γ => if h : ∃ b', b' < d ∧ c b' = γ then Nat.find h else 0,
    fun γ => Nat.findGreatest (fun b' => c b' = γ) (d - 1), ?_⟩
  intro b hb
  have h : ∃ b', b' < d ∧ c b' = c b := ⟨b, hb, rfl⟩
  have hs := Nat.find_spec h
  have hg : c (Nat.findGreatest (fun b' => c b' = c b) (d - 1)) = c b :=
    Nat.findGreatest_spec (P := fun b' => c b' = c b) (m := b) (n := d - 1) (by omega) rfl
  have hgle := Nat.findGreatest_le (P := fun b' => c b' = c b) (d - 1)
  beta_reduce
  rw [dite_eq_left h]
  refine ⟨hs.1, hs.2, by omega, hg, ?_⟩
  intro b' hb' hc
  exact ⟨Nat.find_min' h ⟨hb', hc⟩,
    Nat.le_findGreatest (P := fun b' => c b' = c b) (by omega) hc⟩

/-! ### Positions of a family of programs -/

theorem col_divmod {Λ : ℕ} (σ t : ℕ) (ht : t < Λ) :
    (σ * Λ + t) / Λ = σ ∧ (σ * Λ + t) % Λ = t := by
  have hΛ : 0 < Λ := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΛ, Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

theorem col_align {Λ : ℕ} (hΛ : 0 < Λ) (x y σ' : ℕ) (h : x / Λ = y / Λ) :
    σ' * Λ ≤ x ∨ y < σ' * Λ := by
  rcases Nat.lt_or_ge (x / Λ) σ' with h1 | h1
  · right
    rw [h] at h1
    exact (Nat.div_lt_iff_lt_mul hΛ).1 h1
  · left
    exact (Nat.le_div_iff_mul_le hΛ).1 h1

theorem col_sum_blocks_range (g : ℕ → ℕ) (Λ : ℕ) : ∀ s : ℕ,
    ∑ u ∈ Finset.range (s * Λ), g u =
      ∑ σ ∈ Finset.range s, ∑ t ∈ Finset.range Λ, g (σ * Λ + t) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih => rw [add_one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem col_sum_blocks (g : ℕ → ℕ) (Λ s : ℕ) :
    ∑ u ∈ Finset.range (s * Λ), g u =
      ∑ σ : Fin s, ∑ t ∈ Finset.range Λ, g (σ.1 * Λ + t) := by
  rw [col_sum_blocks_range g Λ s]
  exact (Fin.sum_univ_eq_sum_range (fun σ => ∑ t ∈ Finset.range Λ, g (σ * Λ + t)) s).symm

section Programs

variable {n : ℕ} {M : Type}

/-- The single-letter input. -/
def col_single (i : Fin n) (a : A5) : Fin n → A5 := fun v => if v = i then a else 1

theorem col_single_same (i : Fin n) (a : A5) : col_single i a i = a := by
  unfold col_single
  exact ite_eq_left rfl

theorem col_single_ne (i : Fin n) (a : A5) (v : Fin n) (h : v ≠ i) : col_single i a v = 1 := by
  unfold col_single
  exact ite_eq_right h

/-- The instruction at the global position `u = σ * Λ + t` (stretch `σ`, index `t`). -/
def col_at {s : ℕ} (prog : Fin s → Program A5 n M) (Λ u : ℕ) : Option (Instr A5 n M) :=
  if h : u / Λ < s then (prog ⟨u / Λ, h⟩)[u % Λ]? else none

/-- The value contributed by the global position `u` on the input `x`. -/
def col_F [Monoid M] {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ) (x : Fin n → A5)
    (u : ℕ) : M :=
  (col_at prog Λ u).elim 1 (Instr.val x)

/-- The letter read at the global position `u`, if any. -/
def col_lt {s : ℕ} (prog : Fin s → Program A5 n M) (Λ u : ℕ) : Option (Fin n) :=
  (col_at prog Λ u).bind Instr.letter

/-- The global positions reading letter `j`. -/
def col_R {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ) (j : Fin n) : Finset ℕ :=
  (Finset.range (s * Λ)).filter (fun u => col_lt prog Λ u = some j)

theorem col_at_block {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ) (σ : Fin s) (t : ℕ)
    (ht : t < Λ) : col_at prog Λ (σ.1 * Λ + t) = (prog σ)[t]? := by
  obtain ⟨h1, h2⟩ := col_divmod σ.1 t ht
  have h3 : (σ.1 * Λ + t) / Λ < s := by rw [h1]; exact σ.2
  have h4 : (⟨(σ.1 * Λ + t) / Λ, h3⟩ : Fin s) = σ := Fin.ext h1
  unfold col_at
  rw [dite_eq_left h3, h4, h2]

theorem col_at_none {s : ℕ} (prog : Fin s → Program A5 n M) (Λ u : ℕ) (h : ¬ u / Λ < s) :
    col_at prog Λ u = none := by
  unfold col_at
  exact dite_eq_right h

theorem col_F_dep [Monoid M] {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ)
    (x y : Fin n → A5) (u : ℕ) (h : ∀ v, col_lt prog Λ u = some v → x v = y v) :
    col_F prog Λ x u = col_F prog Λ y u := by
  unfold col_F
  unfold col_lt at h
  cases hI : col_at prog Λ u with
  | none => rfl
  | some I =>
    rw [hI] at h
    cases I with
    | const m => rfl
    | read j f =>
      have h1 := h j rfl
      show f (x j) = f (y j)
      rw [h1]

theorem col_eval_link [Monoid M] {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ)
    (hlen : ∀ σ, (prog σ).length ≤ Λ) (x : Fin n → A5) (σ : Fin s) :
    (prog σ).eval x = col_prodRange (col_F prog Λ x) (σ.1 * Λ) (σ.1 * Λ + Λ) := by
  unfold Program.eval
  rw [col_prodRange_block (Instr.val x) (prog σ) (col_F prog Λ x) (σ.1 * Λ) Λ (hlen σ)]
  intro t ht
  unfold col_F
  rw [col_at_block prog Λ σ t ht]

theorem col_R_mem {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ) (hΛ : 0 < Λ) (j : Fin n)
    (u : ℕ) : u ∈ col_R prog Λ j ↔ col_lt prog Λ u = some j := by
  unfold col_R
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hcon
    have h1 : ¬ u / Λ < s := by
      rw [Nat.div_lt_iff_lt_mul hΛ]; exact hcon
    unfold col_lt at h
    rw [col_at_none prog Λ u h1] at h
    simp at h

theorem col_R_div_lt {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ) (hΛ : 0 < Λ) (j : Fin n)
    (u : ℕ) (h : u ∈ col_R prog Λ j) : u / Λ < s := by
  unfold col_R at h
  rw [Finset.mem_filter, Finset.mem_range] at h
  exact (Nat.div_lt_iff_lt_mul hΛ).2 h.1

theorem col_count_list (j : Fin n) : ∀ (l : Program A5 n M) (Λ : ℕ), l.length ≤ Λ →
    (∑ t ∈ Finset.range Λ, if (l[t]?).bind Instr.letter = some j then 1 else 0) =
      Program.reads l j := by
  intro l
  induction l with
  | nil => intro Λ _; simp [Program.reads]
  | cons I l ih =>
    intro Λ h
    obtain ⟨Λ', rfl⟩ : ∃ Λ', Λ = Λ' + 1 := ⟨Λ - 1, by simp at h; omega⟩
    have ih' := ih Λ' (by simpa using h)
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [ih']
    simp [Program.reads, List.countP_cons]

theorem col_R_card {s : ℕ} (prog : Fin s → Program A5 n M) (Λ : ℕ)
    (hlen : ∀ σ, (prog σ).length ≤ Λ) (j : Fin n) :
    (col_R prog Λ j).card = ∑ σ, (prog σ).reads j := by
  unfold col_R
  rw [Finset.card_filter, col_sum_blocks]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← col_count_list j (prog σ) Λ (hlen σ)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  unfold col_lt
  rw [col_at_block prog Λ σ t ht]

/-- Increasing enumeration of a finite set of naturals. -/
theorem col_enum (S : Finset ℕ) : ∃ e : ℕ → ℕ,
    (∀ b₁ b₂, b₁ < b₂ → b₂ < S.card → e b₁ < e b₂) ∧ (∀ b, b < S.card → e b ∈ S) ∧
    (∀ u ∈ S, ∃ b, b < S.card ∧ e b = u) := by
  refine ⟨fun b => if h : b < S.card then S.orderEmbOfFin rfl ⟨b, h⟩ else 0, ?_, ?_, ?_⟩
  · intro b₁ b₂ h12 h2
    have h1 : b₁ < S.card := lt_trans h12 h2
    beta_reduce
    rw [dite_eq_left h1, dite_eq_left h2]
    exact (S.orderEmbOfFin rfl).strictMono h12
  · intro b hb
    beta_reduce
    rw [dite_eq_left hb]
    exact S.orderEmbOfFin_mem rfl _
  · intro u hu
    have hu' : u ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hu
    obtain ⟨⟨b, hb⟩, rfl⟩ := hu'
    exact ⟨b, hb, dite_eq_left hb⟩

/-! ### Essentiality -/

theorem col_eval_congr [Monoid M] (π : Program A5 n M) (j : Fin n) (h : π.reads j = 0)
    (x y : Fin n → A5) (hxy : ∀ v, v ≠ j → x v = y v) : π.eval x = π.eval y := by
  unfold Program.eval
  congr 1
  apply List.map_congr_left
  intro I hI
  unfold Program.reads at h
  rw [List.countP_eq_zero] at h
  have hI' := h I hI
  cases I with
  | const m => rfl
  | read i f =>
    have hij : i ≠ j := by
      intro e
      apply hI'
      simp [Instr.letter, e]
    show f (x i) = f (y i)
    rw [hxy i hij]

theorem col_essential [Monoid M] {s : ℕ} (prog : Fin s → Program A5 n M)
    (dec : (Fin s → M) → Bool) (φ : A5 → Bool) (hφ : ∃ g g', φ g ≠ φ g')
    (hdec : ∀ x : Fin n → A5, dec (fun σ => (prog σ).eval x) = φ (List.ofFn x).prod)
    (j : Fin n) : 1 ≤ ∑ σ, (prog σ).reads j := by
  by_contra hcon
  have h0 : ∑ σ, (prog σ).reads j = 0 := by omega
  have h0' : ∀ σ, (prog σ).reads j = 0 := by simpa using h0
  obtain ⟨g, g', hgg⟩ := hφ
  have hX : ∀ a : A5, ∃ x : Fin n → A5, (List.ofFn x).prod = a ∧ ∀ v, v ≠ j → x v = 1 := by
    intro a
    refine ⟨fun v => col_xN 1 (fun i => j.1 + i) (fun _ => a) v.1, ?_, ?_⟩
    · have h1 := col_ofFn_prod n (col_xN 1 (fun i => j.1 + i) (fun _ => a))
      have h2 := col_prod_xN n 1 (fun i => j.1 + i) (fun _ => a) (fun i _ => by omega)
        (fun i hi => by have := j.2; omega)
      rw [h1, h2]
      simp
    · intro v hv
      apply col_xN_miss
      intro i hi e
      have e' : j.1 + i = v.1 := e
      apply hv
      apply Fin.ext
      omega
  obtain ⟨x, hx1, hx2⟩ := hX g
  obtain ⟨x', hx1', hx2'⟩ := hX g'
  apply hgg
  have e1 := hdec x
  have e2 := hdec x'
  rw [hx1] at e1
  rw [hx1'] at e2
  rw [← e1, ← e2]
  congr 1
  funext σ
  exact col_eval_congr (prog σ) j (h0' σ) x x' (fun v hv => by rw [hx2 v hv, hx2' v hv])

end Programs

/-! ### The collision for a sweep-structured monochromatic path -/

theorem col_factor {n : ℕ} {M : Type} [Monoid M] (F : (Fin n → A5) → ℕ → M)
    (ltr : ℕ → Option (Fin n))
    (hdep : ∀ x y u, (∀ v, ltr u = some v → x v = y v) → F x u = F y u)
    (r : ℕ) (fj : ℕ → Fin n) (x : Fin n → A5) (j : ℕ)
    (hmiss : ∀ v, (∀ j', j' < r → fj j' ≠ v) → x v = 1)
    (lo' hi' : ℕ)
    (honly : ∀ u, lo' ≤ u → u < hi' → ∀ j', j' < r → ltr u = some (fj j') → j' = j) :
    col_prodRange (F x) lo' hi' = col_prodRange (F (col_single (fj j) (x (fj j)))) lo' hi' := by
  apply col_prodRange_congr
  intro u h1 h2
  apply hdep
  intro v hv
  by_cases hvj : v = fj j
  · rw [hvj, col_single_same]
  · rw [col_single_ne _ _ _ hvj]
    apply hmiss
    intro j' hj' e
    apply hvj
    have e' : j' = j := honly u h1 h2 j' hj' (by rw [e]; exact hv)
    rw [← e, e']

theorem col_collision {n : ℕ} {M : Type} [Monoid M]
    (r : ℕ) (U : A5 → List A5) (hlen : ∀ g, (U g).length = r)
    (hU1 : ∀ (τ : A5 → M) (g g' : A5), ((U g).map τ).prod = ((U g').map τ).prod)
    (hU2 : ∀ (τ : A5 → M) (g g' : A5),
      ((U g).reverse.map τ).prod = ((U g').reverse.map τ).prod)
    (F : (Fin n → A5) → ℕ → M) (ltr : ℕ → Option (Fin n))
    (hdep : ∀ x y u, (∀ v, ltr u = some v → x v = y v) → F x u = F y u)
    (Λ : ℕ) (hΛ : 0 < Λ) (d : ℕ) (fj : ℕ → Fin n) (P : ℕ → ℕ → ℕ)
    (c : ℕ → ℕ) (dir : ℕ → Bool) (lo hi : ℕ → ℕ)
    (hsurj : ∀ j, j ≤ r → ∀ u, ltr u = some (fj j) → ∃ b, b < d ∧ P j b = u)
    (hmono : ∀ j, j ≤ r → ∀ b₁ b₂, b₁ < b₂ → b₂ < d → P j b₁ < P j b₂)
    (hstr : ∀ i l, i ≤ r → l ≤ r → ∀ b, b < d → P i b / Λ = P l b / Λ)
    (hcut : ∀ b₁ b₂, b₁ < d → b₂ < d → c b₁ < c b₂ → ∀ i l, i ≤ r → l ≤ r →
      P i b₁ < P l b₂)
    (hblock : ∀ b₁ b₂, b₁ < d → b₂ < d → c b₁ = c b₂ → ∀ i l, i < l → l ≤ r →
      (if dir (c b₁) then P i b₁ < P l b₂ else P l b₂ < P i b₁))
    (hcm : ∀ b₁ b₂, b₁ ≤ b₂ → b₂ < d → c b₁ ≤ c b₂)
    (hends : ∀ b, b < d → lo (c b) < d ∧ c (lo (c b)) = c b ∧ hi (c b) < d ∧
      c (hi (c b)) = c b ∧ ∀ b', b' < d → c b' = c b → lo (c b) ≤ b' ∧ b' ≤ hi (c b))
    (χ : Fin d → A5 → M)
    (hχt : ∀ j, j < r → ∀ b (hb : b < d) (a : A5), dir (c b) = true →
      col_prodRange (F (col_single (fj j) a)) (P j (lo (c b))) (P (j + 1) (lo (c b)))
        = χ ⟨b, hb⟩ a)
    (hχf : ∀ j, j < r → ∀ b (hb : b < d) (a : A5), dir (c b) = false →
      col_prodRange (F (col_single (fj j) a)) (P (j + 1) (hi (c b)) + 1) (P j (hi (c b)) + 1)
        = χ ⟨b, hb⟩ a)
    (X : A5 → Fin n → A5)
    (hXhit : ∀ g j, j < r → X g (fj j) = (U g).getD j 1)
    (hXmiss : ∀ g v, (∀ j, j < r → fj j ≠ v) → X g v = 1) :
    ∀ g g' σ, col_prodRange (F (X g)) (σ * Λ) (σ * Λ + Λ) =
      col_prodRange (F (X g')) (σ * Λ) (σ * Λ + Λ) := by
  intro g g' σ
  have hmono' : ∀ j, j ≤ r → ∀ b₁ b₂, b₁ ≤ b₂ → b₂ < d → P j b₁ ≤ P j b₂ := by
    intro j hj b₁ b₂ h12 h2
    rcases Nat.eq_or_lt_of_le h12 with h | h
    · rw [h]
    · exact le_of_lt (hmono j hj b₁ b₂ h h2)
  have hT : ∀ γ b₁ b₂, b₁ < d → b₂ < d → c b₁ = γ → c b₂ = γ → dir γ = true →
      ∀ i l, i < l → l ≤ r → P i b₁ < P l b₂ := by
    intro γ b₁ b₂ h1 h2 hc1 hc2 hd i l hil hl
    have h := hblock b₁ b₂ h1 h2 (hc1.trans hc2.symm) i l hil hl
    subst hc1
    rw [ite_eq_left hd] at h
    exact h
  have hD : ∀ γ b₁ b₂, b₁ < d → b₂ < d → c b₁ = γ → c b₂ = γ → dir γ = false →
      ∀ i l, i < l → l ≤ r → P l b₂ < P i b₁ := by
    intro γ b₁ b₂ h1 h2 hc1 hc2 hd i l hil hl
    have h := hblock b₁ b₂ h1 h2 (hc1.trans hc2.symm) i l hil hl
    subst hc1
    have hd' : ¬ dir (c b₁) = true := by rw [hd]; exact Bool.false_ne_true
    rw [ite_eq_right hd'] at h
    exact h
  obtain ⟨A, hAt, hAf⟩ : ∃ A : ℕ → ℕ, (∀ b, dir (c b) = true → A b = P 0 (lo (c b))) ∧
      (∀ b, dir (c b) = false → A b = P r (hi (c b)) + 1) :=
    ⟨fun b => if dir (c b) then P 0 (lo (c b)) else P r (hi (c b)) + 1,
      fun b h => by simp [h], fun b h => by simp [h]⟩
  obtain ⟨Bd, hBt, hBf⟩ : ∃ Bd : ℕ → ℕ, (∀ b, dir (c b) = true → Bd b = P r (lo (c b))) ∧
      (∀ b, dir (c b) = false → Bd b = P 0 (hi (c b)) + 1) :=
    ⟨fun b => if dir (c b) then P r (lo (c b)) else P 0 (hi (c b)) + 1,
      fun b h => by simp [h], fun b h => by simp [h]⟩
  have hsame : ∀ b b', c b = c b' → A b = A b' ∧ Bd b = Bd b' := by
    intro b b' h
    cases hd : dir (c b) with
    | false =>
      have hd' : dir (c b') = false := by rw [← h]; exact hd
      rw [hAf b hd, hAf b' hd', hBf b hd, hBf b' hd', h]
      exact ⟨rfl, rfl⟩
    | true =>
      have hd' : dir (c b') = true := by rw [← h]; exact hd
      rw [hAt b hd, hAt b' hd', hBt b hd, hBt b' hd', h]
      exact ⟨rfl, rfl⟩
  have htrans : ∀ a b c' : ℕ, a ≤ b → b ≤ c' →
      (∀ g g', col_prodRange (F (X g)) a b = col_prodRange (F (X g')) a b) →
      (∀ g g', col_prodRange (F (X g)) b c' = col_prodRange (F (X g')) b c') →
      ∀ g g', col_prodRange (F (X g)) a c' = col_prodRange (F (X g')) a c' := by
    intro a b c' hab hbc h1 h2 g g'
    rw [col_prodRange_split (F (X g)) hab hbc, col_prodRange_split (F (X g')) hab hbc,
      h1 g g', h2 g g']
  have hfree : ∀ x y : ℕ, x ≤ y →
      (∀ u, x ≤ u → u < y → ¬ ∃ j, j < r ∧ ltr u = some (fj j)) →
      ∀ g g', col_prodRange (F (X g)) x y = col_prodRange (F (X g')) x y := by
    intro x y _ hna g g'
    apply col_prodRange_congr
    intro u h1 h2
    apply hdep
    intro v hv
    have hv' : ∀ j, j < r → fj j ≠ v :=
      fun j hj e => hna u h1 h2 ⟨j, hj, by rw [e]; exact hv⟩
    rw [hXmiss g v hv', hXmiss g' v hv']
  have hcover : ∀ u, (∃ j, j < r ∧ ltr u = some (fj j)) →
      ∃ b, b < d ∧ A b ≤ u ∧ u < Bd b := by
    rintro u ⟨j, hj, hu⟩
    obtain ⟨b, hb, rfl⟩ := hsurj j (le_of_lt hj) u hu
    obtain ⟨e1, e2, e3, e4, e5⟩ := hends b hb
    obtain ⟨e6, e7⟩ := e5 b hb rfl
    refine ⟨b, hb, ?_⟩
    cases hd : dir (c b) with
    | false =>
      rw [hAf b hd, hBf b hd]
      have k1 := hD (c b) b (hi (c b)) hb e3 rfl e4 hd j r hj le_rfl
      have k2 : P j b ≤ P 0 (hi (c b)) := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h]; exact hmono' 0 (Nat.zero_le r) b (hi (c b)) e7 e3
        · exact le_of_lt (hD (c b) (hi (c b)) b e3 hb e4 rfl hd 0 j h (le_of_lt hj))
      omega
    | true =>
      rw [hAt b hd, hBt b hd]
      have k1 := hT (c b) b (lo (c b)) hb e1 rfl e2 hd j r hj le_rfl
      have k2 : P 0 (lo (c b)) ≤ P j b := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h]; exact hmono' 0 (Nat.zero_le r) (lo (c b)) b e6 hb
        · exact le_of_lt (hT (c b) (lo (c b)) b e1 hb e2 rfl hd 0 j h (le_of_lt hj))
      omega
  have hle : ∀ b, b < d → A b ≤ Bd b := by
    intro b hb
    obtain ⟨e1, e2, e3, e4, -⟩ := hends b hb
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · cases hd : dir (c b) with
      | false =>
        rw [hAf b hd, hBf b hd, h0]
      | true =>
        rw [hAt b hd, hBt b hd, h0]
    · cases hd : dir (c b) with
      | false =>
        rw [hAf b hd, hBf b hd]
        have k := hD (c b) (hi (c b)) (hi (c b)) e3 e3 e4 e4 hd 0 r h0 le_rfl
        omega
      | true =>
        rw [hAt b hd, hBt b hd]
        exact le_of_lt (hT (c b) (lo (c b)) (lo (c b)) e1 e1 e2 e2 hd 0 r h0 le_rfl)
  have hord : ∀ b b', b < b' → b' < d → Bd b ≤ A b' ∨ (A b = A b' ∧ Bd b = Bd b') := by
    intro b b' hbb' hb'
    have hb : b < d := lt_trans hbb' hb'
    rcases Nat.eq_or_lt_of_le (hcm b b' (le_of_lt hbb') hb') with h | h
    · right; exact hsame b b' h
    · left
      obtain ⟨e1, e2, e3, e4, -⟩ := hends b hb
      obtain ⟨e1', e2', e3', e4', -⟩ := hends b' hb'
      have k1 := hcut (lo (c b)) (lo (c b')) e1 e1' (by rw [e2, e2']; exact h) r 0 le_rfl
        (Nat.zero_le r)
      have k2 := hcut (lo (c b)) (hi (c b')) e1 e3' (by rw [e2, e4']; exact h) r r le_rfl
        le_rfl
      have k3 := hcut (hi (c b)) (lo (c b')) e3 e1' (by rw [e4, e2']; exact h) 0 0
        (Nat.zero_le r) (Nat.zero_le r)
      have k4 := hcut (hi (c b)) (hi (c b')) e3 e3' (by rw [e4, e4']; exact h) 0 r
        (Nat.zero_le r) le_rfl
      cases hd : dir (c b) with
      | false =>
        cases hd' : dir (c b') with
        | false => rw [hBf b hd, hAf b' hd']; omega
        | true => rw [hBf b hd, hAt b' hd']; omega
      | true =>
        cases hd' : dir (c b') with
        | false => rw [hBt b hd, hAf b' hd']; omega
        | true => rw [hBt b hd, hAt b' hd']; omega
  have halign : ∀ σ' b, b < d → σ' * Λ ≤ A b ∨ Bd b ≤ σ' * Λ := by
    intro σ' b hb
    obtain ⟨e1, e2, e3, e4, -⟩ := hends b hb
    cases hd : dir (c b) with
    | false =>
      rw [hAf b hd, hBf b hd]
      rcases col_align hΛ (P r (hi (c b))) (P 0 (hi (c b))) σ'
        (hstr r 0 le_rfl (Nat.zero_le r) _ e3) with h | h
      · left; omega
      · right; omega
    | true =>
      rw [hAt b hd, hBt b hd]
      rcases col_align hΛ (P 0 (lo (c b))) (P r (lo (c b))) σ'
        (hstr 0 r (Nat.zero_le r) le_rfl _ e1) with h | h
      · left; exact h
      · right; exact le_of_lt h
  have hind : ∀ b, b < d →
      ∀ g g', col_prodRange (F (X g)) (A b) (Bd b) = col_prodRange (F (X g')) (A b) (Bd b) := by
    intro b hb
    obtain ⟨e1, e2, e3, e4, e5⟩ := hends b hb
    cases hd : dir (c b) with
    | true =>
      have hval : ∀ g, col_prodRange (F (X g)) (A b) (Bd b) =
          ((U g).map (χ ⟨b, hb⟩)).prod := by
        intro g
        rw [hAt b hd, hBt b hd]
        have key : col_prodRange (F (X g)) (P 0 (lo (c b))) (P r (lo (c b))) =
            ((List.range r).map fun j =>
              col_prodRange (F (X g)) (P j (lo (c b))) (P (j + 1) (lo (c b)))).prod :=
          col_prodRange_telescope (F (X g)) (fun j => P j (lo (c b))) r
            (fun j hj => le_of_lt
              (hT (c b) _ _ e1 e1 e2 e2 hd j (j + 1) (Nat.lt_succ_self j) hj))
        rw [key, ← col_map_getD (χ ⟨b, hb⟩) 1 (U g) r (hlen g)]
        congr 1
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range] at hj
        show col_prodRange (F (X g)) (P j (lo (c b))) (P (j + 1) (lo (c b))) =
          χ ⟨b, hb⟩ ((U g).getD j 1)
        refine (col_factor F ltr hdep r fj (X g) j (hXmiss g) _ _ ?_).trans ?_
        · intro u h1 h2 j' hj' hu
          by_contra hne
          obtain ⟨b', hb', hPu⟩ := hsurj j' (le_of_lt hj') u hu
          rcases Nat.lt_trichotomy (c b') (c b) with hc' | hc' | hc'
          · have k := hcut b' (lo (c b)) hb' e1 (by rw [e2]; exact hc') j' j (le_of_lt hj')
              (le_of_lt hj)
            omega
          · rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
            · have k := hT (c b) b' (lo (c b)) hb' e1 hc' e2 hd j' j hlt' (le_of_lt hj)
              omega
            · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ j' from hgt') with e | e
              · subst e
                have k := hmono' (j + 1) hj (lo (c b)) b' (e5 b' hb' hc').1 hb'
                omega
              · have k := hT (c b) (lo (c b)) b' e1 hb' e2 hc' hd (j + 1) j' e (le_of_lt hj')
                omega
          · have k := hcut (lo (c b)) b' e1 hb' (by rw [e2]; exact hc') (j + 1) j' hj
              (le_of_lt hj')
            omega
        · rw [hXhit g j hj]
          exact hχt j hj b hb _ hd
      intro g g'
      rw [hval g, hval g']
      exact hU1 _ g g'
    | false =>
      have hval : ∀ g, col_prodRange (F (X g)) (A b) (Bd b) =
          ((U g).reverse.map (χ ⟨b, hb⟩)).prod := by
        intro g
        rw [hAf b hd, hBf b hd]
        have key : col_prodRange (F (X g)) (P r (hi (c b)) + 1) (P 0 (hi (c b)) + 1) =
            ((List.range r).reverse.map fun j =>
              col_prodRange (F (X g)) (P (j + 1) (hi (c b)) + 1) (P j (hi (c b)) + 1)).prod :=
          col_prodRange_telescope_rev (F (X g)) (fun j => P j (hi (c b)) + 1) r
            (fun j hj => by
              have k := hD (c b) (hi (c b)) (hi (c b)) e3 e3 e4 e4 hd j (j + 1)
                (Nat.lt_succ_self j) hj
              show P (j + 1) (hi (c b)) + 1 ≤ P j (hi (c b)) + 1
              omega)
        rw [key, ← col_map_getD_rev (χ ⟨b, hb⟩) 1 (U g) r (hlen g)]
        congr 1
        apply List.map_congr_left
        intro j hj
        rw [List.mem_reverse, List.mem_range] at hj
        show col_prodRange (F (X g)) (P (j + 1) (hi (c b)) + 1) (P j (hi (c b)) + 1) =
          χ ⟨b, hb⟩ ((U g).getD j 1)
        refine (col_factor F ltr hdep r fj (X g) j (hXmiss g) _ _ ?_).trans ?_
        · intro u h1 h2 j' hj' hu
          by_contra hne
          obtain ⟨b', hb', hPu⟩ := hsurj j' (le_of_lt hj') u hu
          rcases Nat.lt_trichotomy (c b') (c b) with hc' | hc' | hc'
          · have k := hcut b' (hi (c b)) hb' e3 (by rw [e4]; exact hc') j' (j + 1)
              (le_of_lt hj') hj
            omega
          · rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
            · have k := hD (c b) b' (hi (c b)) hb' e3 hc' e4 hd j' j hlt' (le_of_lt hj)
              omega
            · rcases Nat.eq_or_lt_of_le (show j + 1 ≤ j' from hgt') with e | e
              · subst e
                have k := hmono' (j + 1) hj b' (hi (c b)) (e5 b' hb' hc').2 e3
                omega
              · have k := hD (c b) (hi (c b)) b' e3 hb' e4 hc' hd (j + 1) j' e (le_of_lt hj')
                omega
          · have k := hcut (hi (c b)) b' e3 hb' (by rw [e4]; exact hc') j j' (le_of_lt hj)
              (le_of_lt hj')
            omega
        · rw [hXhit g j hj]
          exact hχf j hj b hb _ hd
      intro g g'
      rw [hval g, hval g']
      exact hU2 _ g g'
  have e : σ * Λ + Λ = (σ + 1) * Λ := by ring
  exact col_regions
    (fun x y => ∀ g g', col_prodRange (F (X g)) x y = col_prodRange (F (X g')) x y)
    (fun u => ∃ j, j < r ∧ ltr u = some (fj j)) d A Bd htrans hfree hcover hle hind hord d
    le_rfl (σ * Λ) (σ * Λ + Λ) (Nat.le_add_right _ _) (halign σ)
    (by rw [e]; exact halign (σ + 1)) (fun b h1 h2 => absurd h2 (not_lt.2 h1)) g g'

/-- **Collision for one class** (P2-Proof §2): a large family of letters, all read exactly `d`
times with the `b`-th reads in a common stretch, yields inputs realising every product on which
no stretch value depends on the product. -/
theorem col_core {n : ℕ} {M : Type} [Monoid M] [Fintype M]
    (r : ℕ) (U : A5 → List A5) (hlen : ∀ g, (U g).length = r) (hprod : ∀ g, (U g).prod = g)
    (hU1 : ∀ (τ : A5 → M) (g g' : A5), ((U g).map τ).prod = ((U g').map τ).prod)
    (hU2 : ∀ (τ : A5 → M) (g g' : A5),
      ((U g).reverse.map τ).prod = ((U g').reverse.map τ).prod)
    (F : (Fin n → A5) → ℕ → M) (ltr : ℕ → Option (Fin n))
    (hdep : ∀ x y u, (∀ v, ltr u = some v → x v = y v) → F x u = F y u)
    (Λ : ℕ) (hΛ : 0 < Λ) (d : ℕ) (p : Fin n → ℕ → ℕ) (V : Finset (Fin n))
    (hp_mem : ∀ j ∈ V, ∀ b, b < d → ltr (p j b) = some j)
    (hp_surj : ∀ j ∈ V, ∀ u, ltr u = some j → ∃ b, b < d ∧ p j b = u)
    (hp_mono : ∀ j ∈ V, ∀ b₁ b₂, b₁ < b₂ → b₂ < d → p j b₁ < p j b₂)
    (hstr : ∀ j ∈ V, ∀ l ∈ V, ∀ b, b < d → p j b / Λ = p l b / Λ)
    (hV : (r ^ Fintype.card (Fin d → A5 → M) + 2) ^ (2 ^ (2 * d)) ≤ V.card) :
    ∃ X : A5 → Fin n → A5, (∀ g, (List.ofFn (X g)).prod = g) ∧
      ∀ g g' σ, col_prodRange (F (X g)) (σ * Λ) (σ * Λ + Λ) =
        col_prodRange (F (X g')) (σ * Λ) (σ * Λ + Λ) := by
  have hinj : ∀ (i l : {j : Fin n // j ∈ V}) (b₁ b₂ : ℕ), b₁ < d → b₂ < d →
      p i.1 b₁ = p l.1 b₂ → i = l := by
    intro i l b₁ b₂ h1 h2 h
    have e1 := hp_mem i.1 i.2 b₁ h1
    have e2 := hp_mem l.1 l.2 b₂ h2
    rw [h, e2] at e1
    exact Subtype.ext (Option.some.inj e1).symm
  obtain ⟨W, -, hWc, c, dir, hcm, -, hcut, hblock⟩ :=
    exists_sweep_structure (ι := {j : Fin n // j ∈ V}) (α := ℕ) d (fun i b => p i.1 b)
      (fun i b₁ b₂ h1 h2 => hp_mono i.1 i.2 b₁ b₂ h1 h2) hinj
      (r ^ Fintype.card (Fin d → A5 → M) + 1) V.attach
      (by rw [Finset.card_attach]; exact hV)
  obtain ⟨lo, hi, hends⟩ := col_exists_ends d c
  obtain ⟨f, χ, hfW, hfs, hfc⟩ := exists_mono_path (ι := {j : Fin n // j ∈ V})
    (κ := Fin d → A5 → M)
    (fun i l b a =>
      if dir (c b) then
        col_prodRange (F (col_single i.1 a)) (p i.1 (lo (c b))) (p l.1 (lo (c b)))
      else
        col_prodRange (F (col_single i.1 a)) (p l.1 (hi (c b)) + 1) (p i.1 (hi (c b)) + 1))
    r W (by omega)
  have hfs' : ∀ i j, i < j → j ≤ r → f i < f j := col_chain_lt f r hfs
  have hfv : ∀ j, j < r → (f j).1.1 < (f (j + 1)).1.1 := fun j hj => hfs j hj
  have hfvs : ∀ i j, i < j → j ≤ r → (f i).1.1 < (f j).1.1 :=
    col_chain_lt (fun j => (f j).1.1) r hfv
  have hinjt : ∀ i j, i < r → j < r → (f i).1.1 = (f j).1.1 → i = j := by
    intro i j hi' hj h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · have := hfvs i j h' (le_of_lt hj); omega
    · exact h'
    · have := hfvs j i h' (le_of_lt hi'); omega
  have hχt : ∀ j, j < r → ∀ b (hb : b < d) (a : A5), dir (c b) = true →
      col_prodRange (F (col_single (f j).1 a)) (p (f j).1 (lo (c b)))
        (p (f (j + 1)).1 (lo (c b))) = χ ⟨b, hb⟩ a := by
    intro j hj b hb a hd
    have h : (if dir (c b) then
        col_prodRange (F (col_single (f j).1 a)) (p (f j).1 (lo (c b)))
          (p (f (j + 1)).1 (lo (c b)))
      else
        col_prodRange (F (col_single (f j).1 a)) (p (f (j + 1)).1 (hi (c b)) + 1)
          (p (f j).1 (hi (c b)) + 1)) = χ ⟨b, hb⟩ a :=
      congrFun (congrFun (hfc j hj) ⟨b, hb⟩) a
    rw [ite_eq_left hd] at h
    exact h
  have hχf : ∀ j, j < r → ∀ b (hb : b < d) (a : A5), dir (c b) = false →
      col_prodRange (F (col_single (f j).1 a)) (p (f (j + 1)).1 (hi (c b)) + 1)
        (p (f j).1 (hi (c b)) + 1) = χ ⟨b, hb⟩ a := by
    intro j hj b hb a hd
    have h : (if dir (c b) then
        col_prodRange (F (col_single (f j).1 a)) (p (f j).1 (lo (c b)))
          (p (f (j + 1)).1 (lo (c b)))
      else
        col_prodRange (F (col_single (f j).1 a)) (p (f (j + 1)).1 (hi (c b)) + 1)
          (p (f j).1 (hi (c b)) + 1)) = χ ⟨b, hb⟩ a :=
      congrFun (congrFun (hfc j hj) ⟨b, hb⟩) a
    have hd' : ¬ dir (c b) = true := by rw [hd]; exact Bool.false_ne_true
    rw [ite_eq_right hd'] at h
    exact h
  have hcut' : ∀ b₁ b₂, b₁ < d → b₂ < d → c b₁ < c b₂ → ∀ i l, i ≤ r → l ≤ r →
      p (f i).1 b₁ < p (f l).1 b₂ :=
    fun b₁ b₂ h1 h2 hc i l hi' hl => hcut b₁ b₂ h1 h2 hc (f i) (hfW i hi') (f l) (hfW l hl)
  have hblock' : ∀ b₁ b₂, b₁ < d → b₂ < d → c b₁ = c b₂ → ∀ i l, i < l → l ≤ r →
      (if dir (c b₁) then p (f i).1 b₁ < p (f l).1 b₂ else p (f l).1 b₂ < p (f i).1 b₁) :=
    fun b₁ b₂ h1 h2 hc i l hil hl =>
      hblock b₁ b₂ h1 h2 hc (f i) (hfW i (le_of_lt (lt_of_lt_of_le hil hl))) (f l) (hfW l hl)
        (hfs' i l hil hl)
  refine ⟨fun g v => col_xN r (fun j => (f j).1.1) (fun j => (U g).getD j 1) v.1, ?_, ?_⟩
  · intro g
    have h1 := col_ofFn_prod n (col_xN r (fun j => (f j).1.1) (fun j => (U g).getD j 1))
    have h2 := col_prod_xN n r (fun j => (f j).1.1) (fun j => (U g).getD j 1) hfv
      (fun j _ => (f j).1.2)
    have h3 := col_range_getD (1 : A5) (U g) r (hlen g)
    show (List.ofFn fun v : Fin n =>
      col_xN r (fun j => (f j).1.1) (fun j => (U g).getD j 1) v.1).prod = g
    rw [h1, h2, h3, hprod]
  · exact col_collision r U hlen hU1 hU2 F ltr hdep Λ hΛ d (fun j => (f j).1)
      (fun j b => p (f j).1 b) c dir lo hi
      (fun j _ u hu => hp_surj (f j).1 (f j).2 u hu)
      (fun j _ b₁ b₂ h1 h2 => hp_mono (f j).1 (f j).2 b₁ b₂ h1 h2)
      (fun i l _ _ b hb => hstr (f i).1 (f i).2 (f l).1 (f l).2 b hb)
      hcut' hblock' hcm hends χ hχt hχf
      (fun g v => col_xN r (fun j => (f j).1.1) (fun j => (U g).getD j 1) v.1)
      (fun g j hj => col_xN_hit r (fun j => (f j).1.1) (fun j => (U g).getD j 1) hinjt j hj)
      (fun g v hv => col_xN_miss r (fun j => (f j).1.1) (fun j => (U g).getD j 1) v.1
        (fun j hj e => hv j hj (Fin.ext e)))

/-- No class of letters (same number `d` of reads, `b`-th reads in a common stretch) is
large. -/
theorem col_class {M : Type} [Monoid M] [Fintype M]
    (r : ℕ) (U : A5 → List A5) (hlen : ∀ g, (U g).length = r) (hprod : ∀ g, (U g).prod = g)
    (hU1 : ∀ (τ : A5 → M) (g g' : A5), ((U g).map τ).prod = ((U g').map τ).prod)
    (hU2 : ∀ (τ : A5 → M) (g g' : A5),
      ((U g).reverse.map τ).prod = ((U g').reverse.map τ).prod)
    {n s : ℕ} (prog : Fin s → Program A5 n M) (dec : (Fin s → M) → Bool) (φ : A5 → Bool)
    (hφ : ∃ g g', φ g ≠ φ g')
    (hdec : ∀ x : Fin n → A5, dec (fun σ => (prog σ).eval x) = φ (List.ofFn x).prod)
    (Λ : ℕ) (hΛ : 0 < Λ) (hlenΛ : ∀ σ, (prog σ).length ≤ Λ)
    (d : ℕ) (p : Fin n → ℕ → ℕ) (V : Finset (Fin n))
    (hp_mem : ∀ j ∈ V, ∀ b, b < d → col_lt prog Λ (p j b) = some j)
    (hp_surj : ∀ j ∈ V, ∀ u, col_lt prog Λ u = some j → ∃ b, b < d ∧ p j b = u)
    (hp_mono : ∀ j ∈ V, ∀ b₁ b₂, b₁ < b₂ → b₂ < d → p j b₁ < p j b₂)
    (hstr : ∀ j ∈ V, ∀ l ∈ V, ∀ b, b < d → p j b / Λ = p l b / Λ) :
    V.card < (r ^ Fintype.card (Fin d → A5 → M) + 2) ^ (2 ^ (2 * d)) := by
  by_contra hcon
  obtain ⟨X, hX1, hX2⟩ := col_core r U hlen hprod hU1 hU2 (col_F prog Λ) (col_lt prog Λ)
    (col_F_dep prog Λ) Λ hΛ d p V hp_mem hp_surj hp_mono hstr (not_lt.1 hcon)
  obtain ⟨g, g', hgg⟩ := hφ
  apply hgg
  have e1 := hdec (X g)
  have e2 := hdec (X g')
  rw [hX1 g] at e1
  rw [hX1 g'] at e2
  rw [← e1, ← e2]
  congr 1
  funext σ
  rw [col_eval_link prog Λ hlenΛ (X g) σ, col_eval_link prog Λ hlenΛ (X g') σ]
  exact hX2 g g' σ.1

/-! ### Arithmetic -/

theorem col_arith_base (r : ℕ) : ∀ m : ℕ, r ^ (m + 1) + 2 ≤ (r + 2) ^ (m + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (r ^ (m + 1) + 2) * (r + 2) =
        r ^ (m + 1) * r + 2 + (2 * r ^ (m + 1) + 2 * r + 2) := by ring
    calc r ^ (m + 1 + 1) + 2 = r ^ (m + 1) * r + 2 := by rw [pow_succ r (m + 1)]
      _ ≤ (r ^ (m + 1) + 2) * (r + 2) := by rw [e]; exact Nat.le_add_right _ _
      _ ≤ (r + 2) ^ (m + 1) * (r + 2) := Nat.mul_le_mul_right _ ih
      _ = (r + 2) ^ (m + 1 + 1) := (pow_succ (r + 2) (m + 1)).symm

theorem col_arith (r Q d k : ℕ) (hQ : 0 < Q) (hdk : d ≤ k) :
    (r ^ (Q ^ d) + 2) ^ (2 ^ (2 * d)) ≤ (r + 2) ^ ((4 * Q) ^ k) := by
  have hpos : 0 < Q ^ d := Nat.pow_pos hQ
  obtain ⟨m, hm⟩ : ∃ m, Q ^ d = m + 1 := ⟨Q ^ d - 1, by omega⟩
  have h1 : r ^ (Q ^ d) + 2 ≤ (r + 2) ^ (Q ^ d) := by
    rw [hm]; exact col_arith_base r m
  have h2 : (2 : ℕ) ^ (2 * d) = 4 ^ d := by
    rw [pow_mul]; norm_num
  have h3 : Q ^ d * 2 ^ (2 * d) = (4 * Q) ^ d := by
    rw [h2, mul_pow, Nat.mul_comm]
  calc (r ^ (Q ^ d) + 2) ^ (2 ^ (2 * d)) ≤ ((r + 2) ^ (Q ^ d)) ^ (2 ^ (2 * d)) :=
        Nat.pow_le_pow_left h1 _
    _ = (r + 2) ^ ((4 * Q) ^ d) := by rw [← pow_mul, h3]
    _ ≤ (r + 2) ^ ((4 * Q) ^ k) :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hdk)

/-- **Uniform stretch bound** (P2-Proof §2, with no side letters, and with `(s+1)^k` in place
of the sharper `F_k`; the constants differ from the written proof).

Let `M` be a finite monoid all of whose subgroups are solvable.  There are constants `B, D`
depending only on `M` such that the following holds.  Suppose a "receiver" computes a
nonconstant predicate `φ` of the ordered product of `n` letters of `A₅` from the values of `s`
programs over `M` (arbitrary schedules, repetitions and constants; arbitrary decoder `dec`).
Then every letter is read at least once, and for every `k ≥ 1` at most `B^(D^k) (s+1)^k`
letters are read at most `k` times in total. -/
theorem stretch_bound (M : Type) [Monoid M] [Finite M] (hM : SolvableSubgroups M) :
    ∃ B D : ℕ, 2 ≤ B ∧ 2 ≤ D ∧
      ∀ (n s : ℕ) (prog : Fin s → Program A5 n M) (dec : (Fin s → M) → Bool) (φ : A5 → Bool),
        (∃ g g', φ g ≠ φ g') →
        (∀ x : Fin n → A5, dec (fun σ => (prog σ).eval x) = φ (List.ofFn x).prod) →
        (∀ j : Fin n, 1 ≤ ∑ σ, (prog σ).reads j) ∧
        ∀ k : ℕ, 1 ≤ k →
          (Finset.univ.filter fun j : Fin n => ∑ σ, (prog σ).reads j ≤ k).card
            ≤ B ^ (D ^ k) * (s + 1) ^ k := by
  obtain ⟨_⟩ := nonempty_fintype M
  obtain ⟨r, U, hlen, hprod, hU1, hU2⟩ := exists_framed_words M hM
  have hQ : 0 < Fintype.card (A5 → M) := Fintype.card_pos_iff.2 ⟨fun _ => 1⟩
  refine ⟨r + 2, 4 * Fintype.card (A5 → M), by omega, by omega, ?_⟩
  intro n s prog dec φ hφ hdec
  refine ⟨col_essential prog dec φ hφ hdec, ?_⟩
  intro k hk
  by_contra hcon
  have hcon' := not_le.1 hcon
  obtain ⟨Λ, hΛ, hlenΛ⟩ : ∃ Λ, 0 < Λ ∧ ∀ σ, (prog σ).length ≤ Λ :=
    ⟨Finset.univ.sup (fun σ => (prog σ).length) + 1, Nat.succ_pos _, fun σ =>
      le_trans (Finset.le_sup (f := fun σ => (prog σ).length) (Finset.mem_univ σ))
        (Nat.le_succ _)⟩
  have hcard : ∀ j, (col_R prog Λ j).card = ∑ σ, (prog σ).reads j :=
    col_R_card prog Λ hlenΛ
  choose p hp1 hp2 hp3 using fun j => col_enum (col_R prog Λ j)
  obtain ⟨cls, hcls⟩ : ∃ cls : Fin n → Fin k → ℕ, ∀ j b,
      cls j b = if (b : ℕ) < (col_R prog Λ j).card then p j b / Λ else s :=
    ⟨fun j b => if (b : ℕ) < (col_R prog Λ j).card then p j b / Λ else s, fun _ _ => rfl⟩
  have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin n => ∑ σ, (prog σ).reads j ≤ k),
      cls j ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (s + 1)) := by
    intro j _
    rw [Fintype.mem_piFinset]
    intro b
    rw [Finset.mem_range, hcls]
    by_cases h : (b : ℕ) < (col_R prog Λ j).card
    · rw [ite_eq_left h]
      have := col_R_div_lt prog Λ hΛ j _ (hp2 j b h)
      omega
    · rw [ite_eq_right h]
      omega
  have hpi : (Fintype.piFinset (fun _ : Fin k => Finset.range (s + 1))).card = (s + 1) ^ k := by
    simp [Fintype.card_piFinset]
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n := (r + 2) ^ ((4 * Fintype.card (A5 → M)) ^ k)) hmaps
    (by rw [hpi, Nat.mul_comm ((s + 1) ^ k)]; exact hcon')
  obtain ⟨V, hVdef, hy'⟩ : ∃ V : Finset (Fin n),
      (∀ j, j ∈ V ↔ (∑ σ, (prog σ).reads j ≤ k) ∧ cls j = y) ∧
      (r + 2) ^ ((4 * Fintype.card (A5 → M)) ^ k) < V.card :=
    ⟨_, fun j => by rw [Finset.mem_filter, Finset.mem_filter]; simp, hy⟩
  have hVmem : ∀ j ∈ V, (col_R prog Λ j).card ≤ k ∧ cls j = y := by
    intro j hj
    rw [hVdef] at hj
    exact ⟨by rw [hcard j]; exact hj.1, hj.2⟩
  have hle_all : ∀ j ∈ V, ∀ l ∈ V, (col_R prog Λ l).card ≤ (col_R prog Λ j).card := by
    intro j hj l hl
    by_contra hlt
    have hlt' := not_le.1 hlt
    have hk' : (col_R prog Λ j).card < k := lt_of_lt_of_le hlt' (hVmem l hl).1
    have e1 : cls j ⟨_, hk'⟩ = cls l ⟨_, hk'⟩ := by rw [(hVmem j hj).2, (hVmem l hl).2]
    have e2 : cls j ⟨_, hk'⟩ = s := by
      rw [hcls]; exact ite_eq_right (Nat.lt_irrefl _)
    have e3 : cls l ⟨_, hk'⟩ = p l (col_R prog Λ j).card / Λ := by
      rw [hcls]; exact ite_eq_left hlt'
    have e4 := col_R_div_lt prog Λ hΛ l _ (hp2 l _ hlt')
    omega
  have hVne : V.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hy')
  obtain ⟨j0, hj0⟩ := hVne
  obtain ⟨d, hd⟩ : ∃ d, d = (col_R prog Λ j0).card := ⟨_, rfl⟩
  have hd_all : ∀ j ∈ V, (col_R prog Λ j).card = d := by
    intro j hj
    rw [hd]
    exact Nat.le_antisymm (hle_all j0 hj0 j hj) (hle_all j hj j0 hj0)
  have hdk : d ≤ k := by rw [hd]; exact (hVmem j0 hj0).1
  have hbig := col_class r U hlen hprod hU1 hU2 prog dec φ hφ hdec Λ hΛ hlenΛ d p V
    (fun j hj b hb => (col_R_mem prog Λ hΛ j _).1 (hp2 j b (by rw [hd_all j hj]; exact hb)))
    (fun j hj u hu => by
      obtain ⟨b, hb, e⟩ := hp3 j u ((col_R_mem prog Λ hΛ j u).2 hu)
      exact ⟨b, by rw [← hd_all j hj]; exact hb, e⟩)
    (fun j hj b₁ b₂ h12 h2 => hp1 j b₁ b₂ h12 (by rw [hd_all j hj]; exact h2))
    (fun j hj l hl b hb => by
      have hbk : b < k := lt_of_lt_of_le hb hdk
      have e1 : cls j ⟨b, hbk⟩ = p j b / Λ := by
        rw [hcls]; exact ite_eq_left (by rw [hd_all j hj]; exact hb)
      have e2 : cls l ⟨b, hbk⟩ = p l b / Λ := by
        rw [hcls]; exact ite_eq_left (by rw [hd_all l hl]; exact hb)
      rw [← e1, ← e2, (hVmem j hj).2, (hVmem l hl).2])
  rw [Fintype.card_pi_const] at hbig
  have harith := col_arith r (Fintype.card (A5 → M)) d k hQ hdk
  exact lt_asymm hy' (lt_of_lt_of_le hbig harith)

end GenusReadBounds
