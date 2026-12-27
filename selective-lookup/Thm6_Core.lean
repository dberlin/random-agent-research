module

public import Thm6_Reduce

/-!
# Theorem 6: the two remaining existence statements

`CoreExistence` (see `Thm6_Reduce.lean`) is split into

* `BaseExists`: the linear layers. A net with layers `0..3` only, of linear
  size, with two families of address rows whose pair sums have small bias on
  all address strings of small weight, and a list of table coefficients of
  large weight on every nonzero table (paper: "Proof of Theorem 6: the linear
  layers").
* `ProductsExist`: the products. Above any such base one can choose the ANDs so
  that every affine piece has small bias (paper: "Directions left by the
  probes", "Two counts", "Leading coefficients", "Summing the bounds" and the
  translates of "From translates to paths").

`core_of : BaseExists → ProductsExist → CoreExistence` is proved here.
Neither `BaseExists` nor `ProductsExist` is proved yet.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm6

variable {b B : ℕ}

namespace Net

variable (N : Net b B)

/-- Replace the AND layer. -/
def withAnds (w4 : ℕ) (s4 : ℕ → List ℕ) : Net b B where
  width j := if j = 4 then w4 else N.width j
  var := N.var
  src j i := if j = 4 then s4 i else N.src j i

theorem withAnds_width (w4 : ℕ) (s4 : ℕ → List ℕ) {j : ℕ} (hj : j ≠ 4) :
    (N.withAnds w4 s4).width j = N.width j := by
  simp [withAnds, hj]

theorem withAnds_src (w4 : ℕ) (s4 : ℕ → List ℕ) {j : ℕ} (hj : j ≠ 4) (i : ℕ) :
    (N.withAnds w4 s4).src j i = N.src j i := by
  simp [withAnds, hj]

theorem withAnds_val (w4 : ℕ) (s4 : ℕ → List ℕ) (x : LookupInput b B) :
    ∀ l, l ≤ 3 → ∀ i, (N.withAnds w4 s4).val x l i = N.val x l i := by
  intro l
  induction l with
  | zero => intro _ i; rfl
  | succ j ih =>
    intro hl i
    have h3 : j ≠ 3 := by omega
    rw [val_xor _ x h3, val_xor _ x h3]
    have hs : (N.withAnds w4 s4).srcs (j + 1) i = N.srcs (j + 1) i := by
      unfold srcs
      rw [N.withAnds_src w4 s4 (by omega : j + 1 ≠ 4)]
      simp only [show j + 1 ≠ 5 by omega, ↓reduceIte]
    rw [hs]
    congr 1
    exact List.map_congr_left fun s _ => ih (by omega) s

/-- Wires of the layers `0..3`. -/
def lowWires : ℕ :=
  N.width 0 + ∑ j ∈ Icc 1 3, ∑ i ∈ range (N.width j), (N.src j i).length

/-- The sum over all pairs of rows of the sign of their sum at `x`. -/
def pairSum (rows1 rows2 : List ℕ) (x : Fin B → Word b) : ℝ :=
  (rows1.map fun p => (rows2.map fun q =>
    tableSign (xor (N.val (zeroTable, x) 3 p) (N.val (zeroTable, x) 3 q))).sum).sum

/-- The number of coefficients (with multiplicity) that are one at the table `y`. -/
def coefWeight (coefs : List ℕ) (y : Word b → Bool) : ℕ :=
  coefs.countP fun s => N.val (y, fun _ _ => false) 3 s

end Net

/-- The Hamming weight of an address string. -/
def addrWeight (x : Fin B → Word b) : ℕ :=
  (univ.filter fun p : Fin B × Fin b => x p.1 p.2 = true).card

/-- The Hamming weight of a table. -/
def tableWeight (y : Word b → Bool) : ℕ := (univ.filter fun u => y u = true).card

/-- A base for the products: the layers `0..3` of a net, two lists of address
rows (gates of layer 3) and a list of table coefficients (gates of layer 3).

* `bias`, `biasFine`: for the sum `λ` of a uniform row of each list,
  `|E (-1)^(λ(x))| ≤ b^(-1/8)` for `0 < |x| ≤ H` and `≤ M^(-1/5)` for
  `0 < |x| ≤ M^0.55`.
* `weight8`, `weight32`: the number `w` of coefficients that are one at a
  table `y ≠ 0` satisfies `w ≥ 8 |y|`, and `w ≥ M/32` if `|y| ≤ M / b^0.05`. -/
structure GoodBase (N : Net b B) (rows1 rows2 coefs : List ℕ) (CR : ℝ) : Prop where
  wf : ∀ j, 1 ≤ j → j ≤ 3 → ∀ i < N.width j, ∀ s ∈ N.src j i, s < N.width (j - 1)
  typed : ∀ l ≤ 3, ∀ i < N.width l, N.AddrDep l i ∨ N.TableDep l i
  rows1_ok : ∀ s ∈ rows1, s < N.width 3 ∧ N.AddrDep 3 s
  rows2_ok : ∀ s ∈ rows2, s < N.width 3 ∧ N.AddrDep 3 s
  coefs_ok : ∀ s ∈ coefs, s < N.width 3 ∧ N.TableDep 3 s
  rows1_ne : rows1 ≠ []
  rows2_ne : rows2 ≠ []
  rows1_le : rows1.length ≤ 2 ^ b
  rows2_le : rows2.length ≤ 2 ^ b
  size : ((∑ l ∈ range 4, N.width l : ℕ) : ℝ) ≤ CR * 2 ^ b
  bits : ((B * b : ℕ) : ℝ) ≤ CR * 2 ^ b
  bias : ∀ x : Fin B → Word b, x ≠ (fun _ _ => false) → addrWeight x ≤ capH b →
    |N.pairSum rows1 rows2 x| ≤ (b : ℝ) ^ (-(1 / 8 : ℝ)) * (rows1.length * rows2.length)
  biasFine : ∀ x : Fin B → Word b, x ≠ (fun _ _ => false) →
    (addrWeight x : ℝ) ≤ ((2 : ℝ) ^ b) ^ (0.55 : ℝ) →
    |N.pairSum rows1 rows2 x| ≤ ((2 : ℝ) ^ b) ^ (-(1 / 5 : ℝ)) * (rows1.length * rows2.length)
  weight8 : ∀ y : Word b → Bool, 8 * tableWeight y ≤ N.coefWeight coefs y
  weight32 : ∀ y : Word b → Bool, y ≠ Net.zeroTable →
    (tableWeight y : ℝ) ≤ 2 ^ b / (b : ℝ) ^ (0.05 : ℝ) → (2 : ℝ) ^ b / 32 ≤ N.coefWeight coefs y

/-- **The linear layers.** For every balance constant there are constants such
that for all large `b` and `B ≤ C₀ M / b` there is a good base with `O(M)`
wires and `O(M)` coefficients. -/
def BaseExists : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ CR > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
    (B : ℝ) ≤ C₀ * 2 ^ b / b →
    ∃ (N : Net b B) (rows1 rows2 coefs : List ℕ), GoodBase N rows1 rows2 coefs CR ∧
      (N.lowWires : ℝ) ≤ Cw * 2 ^ b ∧ (coefs.length : ℝ) ≤ CR * 2 ^ b

/-- **The products.** Above every good base there is a layer of at most
`2^k · (number of coefficients)` ANDs, each reading one coefficient and at most
`k` address rows, such that every affine piece has small bias. -/
def ProductsExist : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ CR : ℝ, 0 < CR → ∃ Bk > (0 : ℝ), ∃ ck > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀,
    ∀ (B : ℕ) (N : Net b B) (rows1 rows2 coefs : List ℕ), GoodBase N rows1 rows2 coefs CR →
      ∃ (w4 : ℕ) (s4 : ℕ → List ℕ), w4 ≤ 2 ^ k * coefs.length ∧
        (∀ i < w4, ∃ c ∈ coefs, ∃ rest : List ℕ, s4 i = c :: rest ∧ rest.length ≤ k ∧
          ∀ s ∈ rest, s ∈ rows1 ∨ s ∈ rows2) ∧
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (t : ℕ),
          2 * (t : ℝ) ≤ mOf b free.card →
          x0 k b + Bk * ell k b ≤ min ((mOf b free.card : ℝ) - t) (d1 k b) →
          (N.withAnds w4 s4).AffSep free pin t
            ((2 : ℝ) ^ (-(ck * (min ((mOf b free.card : ℝ) - t) (d1 k b) - x0 k b))))

/-- The two existence statements give `CoreExistence`. -/
theorem core_of (hB : BaseExists) (hP : ProductsExist) : CoreExistence := by
  intro k hk C₀ hC₀
  obtain ⟨CR, hCR, Cw, hCw, b₀, hb₀⟩ := hB C₀ hC₀
  obtain ⟨Bk, hBk, ck, hck, b₁, hb₁⟩ := hP k hk CR hCR
  refine ⟨Bk, hBk, ck, hck, Cw + 2 ^ k * (k + 2) * CR, by positivity, max b₀ b₁, ?_⟩
  intro b hb B hBb
  obtain ⟨N, rows1, rows2, coefs, hG, hW, hcoef⟩ := hb₀ b (le_trans (le_max_left _ _) hb) B hBb
  obtain ⟨w4, s4, hw4, hs4, hsep⟩ :=
    hb₁ b (le_trans (le_max_right _ _) hb) B N rows1 rows2 coefs hG
  set N' := N.withAnds w4 s4 with hN'
  have hw : ∀ j, j ≠ 4 → N'.width j = N.width j := fun j hj => N.withAnds_width w4 s4 hj
  have hw4' : N'.width 4 = w4 := by simp [hN', Net.withAnds]
  have hsrc4 : ∀ i, N'.src 4 i = s4 i := fun i => by simp [hN', Net.withAnds]
  have haddr : ∀ l ≤ 3, ∀ i, N.AddrDep l i → N'.AddrDep l i := by
    intro l hl i h Y Y' x
    rw [N.withAnds_val w4 s4 _ l hl i, N.withAnds_val w4 s4 _ l hl i]
    exact h Y Y' x
  have htab : ∀ l ≤ 3, ∀ i, N.TableDep l i → N'.TableDep l i := by
    intro l hl i h Y x x'
    rw [N.withAnds_val w4 s4 _ l hl i, N.withAnds_val w4 s4 _ l hl i]
    exact h Y x x'
  have hrow : ∀ s, s ∈ rows1 ∨ s ∈ rows2 → s < N.width 3 ∧ N.AddrDep 3 s := by
    intro s hs
    rcases hs with hs | hs
    · exact hG.rows1_ok s hs
    · exact hG.rows2_ok s hs
  have hWF : N'.WF := by
    intro j hj1 hj4 i hi s hs
    by_cases h4 : j = 4
    · subst h4
      rw [hw4'] at hi
      rw [hsrc4] at hs
      rw [hw 3 (by norm_num)]
      obtain ⟨c, hc, rest, heq, -, hrest⟩ := hs4 i hi
      rw [heq] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (hG.coefs_ok s hc).1
      · exact (hrow s (hrest s hs)).1
    · rw [hw j h4] at hi
      rw [N.withAnds_src w4 s4 h4] at hs
      rw [hw (j - 1) (by omega)]
      exact hG.wf j hj1 (by omega) i hi s hs
  have hT : N'.Typed k := by
    refine ⟨fun l hl i hi => ?_, fun i hi => ?_⟩
    · rw [hw l (by omega)] at hi
      rcases hG.typed l hl i hi with h | h
      · exact Or.inl (haddr l hl i h)
      · exact Or.inr (htab l hl i h)
    · rw [hw4'] at hi
      obtain ⟨c, hc, rest, heq, hlen, hrest⟩ := hs4 i hi
      exact ⟨c, rest, by rw [hsrc4, heq], hlen, htab 3 le_rfl c (hG.coefs_ok c hc).2,
        fun s hs => haddr 3 le_rfl s (hrow s (hrest s hs)).2⟩
  have hwires : (N'.wireCount : ℝ) ≤ (Cw + 2 ^ k * (k + 2) * CR) * 2 ^ b := by
    have hI : Icc 1 4 = insert 4 (Icc 1 3) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have h13 : ∀ j ∈ Icc 1 3, (∑ i ∈ range (N'.width j), (N'.src j i).length) =
        ∑ i ∈ range (N.width j), (N.src j i).length := by
      intro j hj
      have hj4 : j ≠ 4 := by
        have := (mem_Icc.mp hj).2
        omega
      rw [hw j hj4]
      exact Finset.sum_congr rfl fun i _ => by rw [N.withAnds_src w4 s4 hj4]
    have h4 : (∑ i ∈ range w4, (N'.src 4 i).length) ≤ w4 * (k + 1) := by
      calc (∑ i ∈ range w4, (N'.src 4 i).length) ≤ ∑ _i ∈ range w4, (k + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            obtain ⟨c, -, rest, heq, hlen, -⟩ := hs4 i (mem_range.mp hi)
            rw [hsrc4, heq, List.length_cons]
            omega
        _ = w4 * (k + 1) := by rw [sum_const, card_range, smul_eq_mul]
    have hcount : N'.wireCount ≤ N.lowWires + w4 * (k + 1) + w4 := by
      unfold Net.wireCount Net.lowWires
      rw [hI, sum_insert (by simp), Finset.sum_congr rfl h13, hw 0 (by norm_num), hw4']
      omega
    have hw4r : (w4 : ℝ) ≤ 2 ^ k * (CR * 2 ^ b) := by
      have : (w4 : ℝ) ≤ 2 ^ k * coefs.length := by exact_mod_cast hw4
      exact this.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
    have hcr : (N'.wireCount : ℝ) ≤ N.lowWires + w4 * (k + 1) + w4 := by exact_mod_cast hcount
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
    calc (N'.wireCount : ℝ) ≤ N.lowWires + w4 * (k + 1) + w4 := hcr
      _ = N.lowWires + w4 * ((k : ℝ) + 2) := by ring
      _ ≤ Cw * 2 ^ b + 2 ^ k * (CR * 2 ^ b) * ((k : ℝ) + 2) :=
        add_le_add hW (mul_le_mul_of_nonneg_right hw4r hk0)
      _ = (Cw + 2 ^ k * (k + 2) * CR) * 2 ^ b := by ring
  exact ⟨N', hWF, hT, hwires, hsep⟩

end Thm6

end

end SelectiveLookup
