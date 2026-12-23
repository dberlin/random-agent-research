import Scale
import Bracket
import CoreTree

/-! Theorem 9. The largest passing scale is found by binary search. One more
verified union gives an actual public core and hence a colour protocol. -/
namespace IntersectionProtocol.Blocks
open Finset Layer
variable {α : Type*} [DecidableEq α]

def scales (P : Finset (Finset α)) (g : ℕ) := (P.image (fun S => g+S.card)).filter (0 < ·)

def pass (B : Finset (Finset α)) (g w : ℕ) (Z : Finset α) (s : ℕ) : Prop :=
  s ≤ 2*(g+(inside (above B s (4*w)) Z).card)

instance (B : Finset (Finset α)) (g w : ℕ) (Z : Finset α) (s : ℕ) : Decidable (pass B g w Z s) :=
  inferInstanceAs (Decidable (_ ≤ (_ : ℕ)))

def options (P B : Finset (Finset α)) (g w : ℕ) (Z : Finset α) :=
  insert 0 ((scales P g).filter (pass B g w Z))

def best (P B : Finset (Finset α)) (g w : ℕ) (Z : Finset α) :=
  (options P B g w Z).max' (insert_nonempty _ _)

theorem best_mem (P B : Finset (Finset α)) (g w : ℕ) (Z : Finset α) :
    best P B g w Z ∈ options P B g w Z := max'_mem _ _

theorem passes (P B : Finset (Finset α)) (g w : ℕ) (Z : Finset α) (s : ℕ)
    (hs : s ∈ scales P g) : s ≤ best P B g w Z ↔ pass B g w Z s := by
  constructor
  · intro h
    rcases mem_insert.mp (best_mem P B g w Z) with he | hm
    · exact absurd (h.trans he.le) (not_le.mpr (mem_filter.mp hs).2)
    have sub : inside (above B (best P B g w Z) (4*w)) Z ⊆ inside (above B s (4*w)) Z := by
      intro e he
      obtain ⟨C, hc, hx⟩ := mem_biUnion.mp he
      obtain ⟨hb, hz⟩ := mem_filter.mp hc
      obtain ⟨hi, ht⟩ := mem_filter.mp hb
      exact mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_filter.mpr ⟨hi, h.trans ht⟩, hz⟩, hx⟩
    exact (h.trans (mem_filter.mp hm).2).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_le_card sub) _))
  · intro h
    exact le_max' (options P B g w Z) _ (mem_insert_of_mem (mem_filter.mpr ⟨hs, h⟩))

theorem bracket (P B : Finset (Finset α)) (g w q : ℕ) (hw : 0 < w) (hq : 0 < q)
    (Z : Finset α) (hz : Z ∈ P) (cov : covers B g w q Z) :
    g+Z.card ≤ best P B g w Z ∧ best P B g w Z ≤ 2*(g+Z.card) := by
  constructor
  · by_cases h : 0 < g+Z.card
    · exact (passes P B g w Z _ (mem_filter.mpr ⟨mem_image_of_mem _ hz, h⟩)).mpr
        (coarse B g w q _ hw hq Z cov le_rfl)
    · omega
  · rcases mem_insert.mp (best_mem P B g w Z) with he | hm
    · omega
    exact ((mem_filter.mp hm).2 : pass B g w Z _).trans (Nat.mul_le_mul_left 2
      (Nat.add_le_add_left (card_le_card (inside_sub _ _)) _))

/-- The dictionary is a set of blocks. Repeated identical blocks can be
removed: this preserves unions and only decreases frequency and positive load. -/
structure Dictionary (P B : Finset (Finset α)) (g w q h p : ℕ) : Prop where
  width : 0 < w
  order : 0 < q
  nonempty : ∀ C ∈ B, C.Nonempty
  freq : ∀ x, (B.filter (x ∈ ·)).card ≤ h
  approx : ∀ Z ∈ P, covers B g w q Z
  positive : ∀ Z ∈ P, ∑ C ∈ B, mass (uniform id C) Z ≤ (p : ℝ)

variable [Fintype α] {P B : Finset (Finset α)} {g w q h p : ℕ}

/-- A verified cutoff test, used at both scales. -/
theorem Dictionary.cutoff {Z : Type*} [Nonempty Z] (d : Dictionary P B g w q h p)
    (k : ℕ) (hg : Fintype.card α = 2*k+g) (D : Finset α → Finset α → Prop)
    (sub : ∀ x y, D x y → inputs k P x y) (F : Finset α → Finset α → Z)
    (c s t : ℕ) (hs : 0 < s)
    (stop : Can c (fun x y => D x y ∧ s < g+(x ∩ y).card) F)
    (next : ∀ T, Can c (fun x y => D x y ∧ inside (above B s t) (x ∩ y) = T) F) :
    Can (c + cost p (t*h) (Nat.clog 2 B.card)) D F := by
  have hb : above B s t ⊆ B := filter_subset _ _
  refine test D F _ p (t*h) _ c ((card_le_card hb).trans (Nat.le_pow_clog one_lt_two _))
    (fun C hc => d.nonempty C (hb hc)) ?_ ?_ next
  · intro x y hd
    exact (sum_le_sum_of_subset_of_nonneg hb (fun C _ _ => sum_nonneg fun z _ => uniform_nn id C z)).trans
      (d.positive _ (sub _ _ hd).2.2)
  · refine stop.mono le_rfl fun x y hd => ⟨hd.1, ?_⟩
    obtain ⟨hx, hy, _⟩ := sub _ _ hd.1
    by_contra! hu
    exact hd.2.not_ge (missing B s t h hs (x ∪ y)ᶜ (by rw [missing_card x y k g hx hy hg]; exact hu) d.freq)

/-- Search can be followed by any final computation using the public scale. -/
theorem Dictionary.locate {Z : Type*} [Nonempty Z] (d : Dictionary P B g w q h p)
    (k : ℕ) (hg : Fintype.card α = 2*k+g) (F : Finset α → Finset α → Z) (c : ℕ)
    (finish : ∀ s, Can c (fun x y => inputs k P x y ∧ best P B g w (x ∩ y) = s) F) :
    Can (c + (Nat.clog 2 P.card+1)*cost p (4*w*h) (Nat.clog 2 B.card)) (inputs k P) F := by
  let L := Nat.clog 2 P.card
  have size : (scales P g).card < 2^(L+1) := by
    have h := (card_filter_le (P.image fun S => g+S.card) (0 < ·)).trans
      (card_image_le.trans (Nat.le_pow_clog one_lt_two _))
    change (scales P g).card ≤ 2^L at h
    rw [pow_succ]
    have : 0 < 2^L := by positivity
    omega
  refine search (inputs k P) F (fun x y => best P B g w (x ∩ y)) _ _ _ _ size
    (fun _ h => (mem_filter.mp h).2) ?_ ?_ ?_
  · intro x y _
    rcases mem_insert.mp (best_mem P B g w (x ∩ y)) with he | hm
    · exact .inl he.le
    · exact .inr (mem_filter.mp hm).1
  · intro s hv hs E sub r no yes
    refine d.cutoff k hg E sub F r s (4*w) hs ?_ ?_
    · refine yes.mono le_rfl fun x y h => ⟨h.1, ?_⟩
      exact h.2.le.trans (bracket P B g w q d.width d.order _ (sub x y h.1).2.2
        (d.approx _ (sub x y h.1).2.2)).1
    · intro T
      by_cases hp : s ≤ 2*(g+T.card)
      · refine yes.mono le_rfl fun x y h => ⟨h.1, (passes _ _ _ _ _ _ hv).mpr ?_⟩
        rw [pass, h.2]; exact hp
      · refine no.mono le_rfl fun x y h => ⟨h.1, lt_of_not_ge fun hh => hp ?_⟩
        rw [← h.2]; exact (passes _ _ _ _ _ _ hv).mp hh
  · exact fun s => (finish s).mono le_rfl fun _ _ h => ⟨h.1, le_antisymm h.2.1 h.2.2⟩

def coreBits (p w q h L b : ℕ) := cost p (16*q*w*h) L + (b+1)*cost p (4*w*h) L

/-- Theorem 9: actually output the public core, without assuming the bracket. -/
theorem Dictionary.core (d : Dictionary P B g w q h p) (k : ℕ) (hg : Fintype.card α = 2*k+g) :
    ∃ t : Tree (Finset α) (Finset α) (Finset α),
      t.depth ≤ coreBits p w q h (Nat.clog 2 B.card) (Nat.clog 2 P.card) ∧ ∀ x y,
      inputs k P x y → t.eval x y ⊆ x ∩ y ∧ 2*q*((x ∩ y) \ t.eval x y).card ≤ g+(t.eval x y).card := by
  let F := fun x y : Finset α => inside (above B (best P B g w (x ∩ y)) (16*q*w)) (x ∩ y)
  have run : Can (coreBits p w q h (Nat.clog 2 B.card) (Nat.clog 2 P.card)) (inputs k P) F := by
    refine d.locate k hg F _ ?_
    intro s
    by_cases hs : 0 < s
    · rw [← zero_add (cost _ _ _)]
      refine d.cutoff k hg _ (fun _ _ h => h.1) F 0 s (16*q*w) hs ?_ ?_
      · refine Can.constant ∅ fun x y h => ?_
        have b := (bracket P B g w q d.width d.order _ h.1.1.2.2 (d.approx _ h.1.1.2.2)).1
        exact (h.2.not_ge (b.trans h.1.2.le)).elim
      · intro T
        refine Can.constant T fun x y h => ?_
        unfold F
        rw [h.1.2, h.2]
    · refine Can.constant ∅ fun x y h => ?_
      have b := (bracket P B g w q d.width d.order _ h.1.2.2 (d.approx _ h.1.2.2)).1
      have hz : x ∩ y = ∅ := card_eq_zero.mp (by have := h.2; omega)
      exact (subset_empty.mp ((inside_sub _ _).trans hz.le)).symm
  obtain ⟨t, ht, he⟩ := run
  refine ⟨t, ht, fun x y hd => ?_⟩
  rw [he x y hd]
  exact ⟨inside_sub _ _, fine B g w q _ d.width d.order _ (d.approx _ hd.2.2)
    (bracket P B g w q d.width d.order _ hd.2.2 (d.approx _ hd.2.2)).2⟩

theorem dictionary_protocol (P B : Finset (Finset α)) (col : Finset α → Bool)
    (k g w h p : ℕ) (hg : Fintype.card α = 2*k+g)
    (d : Dictionary P B g w (Core.order P col k g) h p) :
    let q := Core.order P col k g
    let b := Nat.clog 2 P.card
    Can (2*(b+1)*Core.bits q b + coreBits p w q h (Nat.clog 2 B.card) b) (inputs k P)
      (fun x y => col (x ∩ y)) := by
  intro q b
  obtain ⟨t, ht, he⟩ := d.core k hg
  refine Can.follow t _ ht ?_
  intro T
  obtain ⟨u, hu, eu⟩ := Core.protocol P col k g T
  refine ⟨u, hu, fun x y h => ?_⟩
  have hT := he x y h.1
  rw [h.2] at hT
  exact eu x y h.1.1 h.1.2.2 hT.1 hT.2
end IntersectionProtocol.Blocks
