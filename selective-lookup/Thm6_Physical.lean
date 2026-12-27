module

public import Thm6_PhysicalModel
public import Thm6_Ands

/-!
# Theorem 6: greedy obstruction on the physical depth-six circuit

An all-ones list in the affine model reads exactly the layer-four circuit
outputs, one probe per index. The pinned chart is injective, so its image
transports the uniform distribution without changing the pair bias.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6.Physical

open Finset Thm6S AffineXor Real
open scoped Classical

noncomputable section

variable {b B k z h : ℕ} {τ : ℝ} {N : Net b B}
  {free : Finset (Fin B × Fin b)} {pin : Fin B → Word b}

/-- Query a physical AND, following its one branch. -/
def probe {n : ℕ} (i : Fin n) : Probe := (4, i.val, true)

theorem valid (p : List (Fin (N.width 4))) : ProbesValid N.circuit (p.map probe) := by
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  exact ⟨show 4 < 5 by decide, i.isLt⟩

theorem ones_iff (hw : N.WF) (ht : N.Typed k) (p : List (Fin (N.width 4)))
    (x : Vec free.card) (y : Vec (2 ^ b)) :
    (layer free pin N k).Ones p x y ↔ ∀ q ∈ p.map probe,
      N.circuit.vals (table b y, ofVA (pins free pin x)) 6 q.1 q.2.1 = q.2.2 := by
  have eq (i : Fin (N.width 4)) := N.circuit_vals hw (table b y, ofVA (pins free pin x))
    4 (by decide) i i.isLt
  constructor
  · intro H q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact (eq i).trans ((gate_one free pin N ht i x y).mp (H i hi))
  · intro H i hi
    exact (gate_one free pin N ht i x y).mpr ((eq i).symm.trans (H _ (List.mem_map.mpr
      ⟨i, hi, rfl⟩)))

/-- Equality as sets of full physical address strings, including the pins. -/
theorem domain (hw : N.WF) (ht : N.Typed k) (p : List (Fin (N.width 4)))
    (y : Vec (2 ^ b)) (D : Vec z →ᵃ[ZMod 2] Vec free.card)
    (hd : ∀ x, x ∈ Set.range D ↔ (layer free pin N k).Ones p x y) :
    pathDomain N.circuit free pin (table b y) (p.map probe) =
      univ.image (fun u => ofVA (pins free pin (D u))) := by
  ext X
  rw [pathDomain, mem_filter, cube_iff]
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨u, rfl⟩ := (hd x).mpr ((ones_iff hw ht p x y).mpr hx)
    exact mem_image.mpr ⟨u, mem_univ _, rfl⟩
  · intro hx
    obtain ⟨u, -, rfl⟩ := mem_image.mp hx
    exact ⟨⟨D u, rfl⟩, (ones_iff hw ht p (D u) y).mp ((hd _).mp ⟨u, rfl⟩)⟩

/-- Both comparison tables are arbitrary, even if neither realizes the path. -/
theorem bias_eq (hw : N.WF) (ht : N.Typed k) (D : Vec z →ᵃ[ZMod 2] Vec free.card)
    (hi : Function.Injective D) (y y' : Vec (2 ^ b)) :
    pairBias N.circuit (univ.image (fun u => ofVA (pins free pin (D u))))
      (table b y) (table b y') =
      |avg fun u => sgn ((layer free pin N k).network.bit (D u) y +
        (layer free pin N k).network.bit (D u) y')| := by
  have hinj : Function.Injective (fun u => ofVA (pins free pin (D u))) :=
    ofVA_injective.comp ((pins_injective free pin).comp hi)
  rw [pairBias, expect_eq_sum_div_card, card_image_of_injective _ hinj, card_univ,
    sum_image hinj.injOn]
  simp only [tableSign_eq, output free pin N hw ht, avg, sgn_add]

/-- Physical path separation supplies the entire hypothesis of the greedy lemma. -/
theorem pathSeparated (hw : N.WF) (ht : N.Typed k)
    (hs : Separated N.circuit free pin h τ) : (layer free pin N k).PathSeparated h τ := by
  intro p hp y z D hi hd u v huv
  change List (Fin (N.width 4)) at p
  have H := hs (table b y) (p.map probe) (valid p) (by rw [List.length_map]; exact hp)
    (table b u) (table b v)
    ((table b).injective.ne huv)
  rw [domain hw ht p y D hd, bias_eq hw ht D hi] at H
  exact H

/-- Exact dimensions on both sides of the branch. The realizing tables form
an affine subspace of codimension `h`, and every one has the very same
physical address domain. -/
theorem greedy_rectangle (hw : N.WF) (ht : N.Typed k)
    (hs : Separated N.circuit free pin h τ) (hlt : τ < 1)
    (hm : L (k - 1) free.card < 2 ^ b - h) :
    k * h ≤ free.card ∧ h < 2 ^ b ∧
    ∃ (p : List (Fin (N.width 4))) (D : Vec (free.card - k * h) →ᵃ[ZMod 2] VA B b)
      (T : Vec (2 ^ b - h) →ᵃ[ZMod 2] Vec (2 ^ b)),
      p.length = h ∧ p.Nodup ∧ ProbesValid N.circuit (p.map probe) ∧
      Function.Injective D ∧ Function.Injective T ∧
      ∀ X Y, X ∈ pathDomain N.circuit free pin Y (p.map probe) ↔
        X ∈ Set.range (fun u => ofVA (D u)) ∧ Y ∈ Set.range (fun v => table b (T v)) := by
  obtain ⟨hk, p, D, T, hp, hn, R⟩ := AndLayer.greedy (pathSeparated hw ht hs) hlt hm
  change List (Fin (N.width 4)) at p
  refine ⟨hk, by omega, p, (pins free pin).comp D, T, hp, hn, valid p,
    (pins_injective free pin).comp R.address, R.table, fun X Y => ?_⟩
  rw [pathDomain, mem_filter, cube_iff]
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨y, rfl⟩ := (table b).surjective Y
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := (R.exact_domain x y).mp ((ones_iff hw ht p x y).mpr hx)
    exact ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    exact ⟨⟨D u, rfl⟩, (ones_iff hw ht p (D u) (T v)).mp
      ((R.exact_domain _ _).mpr ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩)⟩

/-- The same physical domain witnesses the exact dimension, separation, and
both necessary bounds. The chart takes values in *all* address coordinates. -/
def Obstruction (C : Circuit b B 6) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (k h : ℕ) (τ : ℝ) : Prop :=
  let M := 2 ^ b
  let z := free.card - k * h
  k * h ≤ free.card ∧ ∃ (ps : List Probe) (Y : Word b → Bool) (D : Vec z →ᵃ[ZMod 2] VA B b),
    let A := pathDomain C free pin Y ps
    ProbesValid C ps ∧ ps.length = h ∧ ps.Nodup ∧ (∀ q ∈ ps, q.1 = 4 ∧ q.2.2 = true) ∧
    Function.Injective D ∧ A = univ.image (fun u => ofVA (D u)) ∧ A.Nonempty ∧ A.card = 2 ^ z ∧
    (∀ Y₁ Y₂, Y₁ ≠ Y₂ → pairBias C A Y₁ Y₂ ≤ τ) ∧ M ≤ L k z ∧ a₀ k M ≤ z ∧
    (∀ s ≤ z, τ < 1 / (2 : ℝ) ^ s →
      (M : ℝ) ≤ L k (z - s) + logb 2 ((1 - τ) / (1 / (2 : ℝ) ^ s - τ))) ∧
    (∀ s ≤ z, L k (z - s) + (s + 1) < M →
      1 / (2 : ℝ) ^ (s + 1) < τ ∧ logb 2 (1 / τ) < (s : ℝ) + 1)

/-- Why actual probes cost dimension (Paper, Theorem 6). -/
theorem greedy_obstruction (hw : N.WF) (ht : N.Typed k)
    (hs : Separated N.circuit free pin h τ) (hlt : τ < 1)
    (hm : L (k - 1) free.card < 2 ^ b - h) : Obstruction N.circuit free pin k h τ := by
  obtain ⟨hk, p, y, D, hp, hn, hi, hd, -, hL, ha, hb, he⟩ :=
    AndLayer.greedy_obstruction (pathSeparated hw ht hs) hlt hm
  change List (Fin (N.width 4)) at p
  have len : (p.map probe).length = h := by rw [List.length_map]; exact hp
  have sep := hs (table b y) (p.map probe) (valid p) len.le
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (sep (fun _ => false) (fun _ => true)
    (fun eq => Bool.false_ne_true (congrFun eq (fun _ => false))))
  have img := domain hw ht p y D hd
  refine ⟨hk, p.map probe, table b y, (pins free pin).comp D, valid p, len,
    hn.map ?_, ?_, (pins_injective free pin).comp hi, img, ?_, ?_, sep, hL, ha, hb,
    fun s hsz => he s hsz hτ⟩
  · exact fun _ _ e => Fin.ext (congrArg (fun q : Probe => q.2.1) e)
  · intro q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl, rfl⟩
  · rw [img]
    exact ⟨_, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  · have hinj : Function.Injective (fun u => ofVA (pins free pin (D u))) :=
      ofVA_injective.comp ((pins_injective free pin).comp hi)
    rw [img, card_image_of_injective _ hinj, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- In particular this applies directly to the expanded `2^k` physical ANDs
per coefficient, without any assumption on a representation by affine gates. -/
theorem product_obstruction {rows₁ rows₂ coefs : List ℕ} {CR : ℝ}
    (hg : GoodBase N rows₁ rows₂ coefs CR) (sel : ℕ → ℕ → ℕ × ℕ)
    (hsel : ∀ i j, (sel i j).1 < rows₁.length ∧ (sel i j).2 < rows₂.length)
    (hs : Separated (N.withAnds (coefs.length * 2 ^ k)
      (andLayer k coefs rows₁ rows₂ sel)).circuit free pin h τ) (hlt : τ < 1)
    (hm : L (k - 1) free.card < 2 ^ b - h) :
    Obstruction (N.withAnds (coefs.length * 2 ^ k)
      (andLayer k coefs rows₁ rows₂ sel)).circuit free pin k h τ := by
  let P := N.withAnds (coefs.length * 2 ^ k) (andLayer k coefs rows₁ rows₂ sel)
  have rows (s : ℕ) (hs : s ∈ rows₁ ∨ s ∈ rows₂) : s < N.width 3 ∧ N.AddrDep 3 s :=
    hs.elim (hg.rows1_ok s) (hg.rows2_ok s)
  have shape := andLayer_spec k coefs rows₁ rows₂ sel hsel
  have low (l : ℕ) (hl : l ≤ 3) (i : ℕ) (x : LookupInput b B) : P.val x l i = N.val x l i :=
    N.withAnds_val _ _ x l hl i
  have addr (l : ℕ) (hl : l ≤ 3) (i : ℕ) (ha : N.AddrDep l i) : P.AddrDep l i := by
    intro Y Y' x
    rw [low l hl, low l hl, ha Y Y' x]
  have tab (l : ℕ) (hl : l ≤ 3) (i : ℕ) (ha : N.TableDep l i) : P.TableDep l i := by
    intro Y x x'
    rw [low l hl, low l hl, ha Y x x']
  apply greedy_obstruction (N := P) _ _ hs hlt hm
  · intro j hj hj' i hi s hsi
    by_cases h4 : j = 4
    · subst j
      obtain ⟨c, hc, rest, he, -, hr⟩ := shape i hi
      change s ∈ andLayer k coefs rows₁ rows₂ sel i at hsi
      rw [he] at hsi
      rcases List.mem_cons.mp hsi with rfl | hs'
      · exact (hg.coefs_ok _ hc).1
      · exact (rows _ (hr s hs')).1
    · simp only [P, Net.withAnds, h4, show j - 1 ≠ 4 by omega, ↓reduceIte] at hi hsi ⊢
      exact hg.wf j hj (by omega) i hi s hsi
  · refine ⟨fun l hl i hi => ?_, fun i hi => ?_⟩
    · simp only [P, Net.withAnds, show l ≠ 4 by omega, ↓reduceIte] at hi
      exact (hg.typed l hl i hi).imp (addr l hl i) (tab l hl i)
    · obtain ⟨c, hc, rest, he, hr, ha⟩ := shape i hi
      exact ⟨c, rest, he, hr, tab 3 le_rfl c (hg.coefs_ok c hc).2,
        fun s hs' => addr 3 le_rfl s (rows s (ha s hs')).2⟩

#print axioms domain
#print axioms bias_eq
#print axioms pathSeparated
#print axioms greedy_rectangle
#print axioms greedy_obstruction
#print axioms product_obstruction

end

end SelectiveLookup.Thm6.Physical
