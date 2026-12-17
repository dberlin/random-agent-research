import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace Half

abbrev Tag (d : ℕ) := Fin d → Bool
abbrev Slot (d : ℕ) := Fin d × Fin d × Bool × Bool
abbrev Assignment (d : ℕ) (W : Type*) := Tag d × (Slot d → W)

theorem card_slot (d : ℕ) : Fintype.card (Slot d) = 4 * d ^ 2 := by
  simp only [Slot, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

variable {d : ℕ} {a b t : Tag d} {s : Slot d}

/-- The third field selects a pin or parity test; the last is its expected bit. -/
def need (s : Slot d) (t : Tag d) : Bool :=
  (if s.2.2.1 then Bool.xor (t s.1) (t s.2.1) else t s.1) != s.2.2.2

def switch (a b : Tag d) : Finset (Slot d) :=
  Finset.univ.filter fun s => need s a = false ∧ need s b = false

theorem mem_switch : s ∈ switch a b ↔ need s a = false ∧ need s b = false := by
  simp [switch]

theorem card_switch_le (a b : Tag d) : (switch a b).card ≤ 4 * d ^ 2 :=
  (Finset.card_le_univ _).trans_eq (card_slot d)

/-- Two pins and one parity compare the candidate against the endpoints on a pair of bits. -/
private theorem two_bits : ∀ p q r u v w : Bool,
    (p = q → r = p) → (u = v → w = u) →
    (Bool.xor p u = Bool.xor q v → Bool.xor r w = Bool.xor p u) →
    r = p ∨ w = v := by decide

/-- A third tag would differ from `a` at some `i` and from `b` at some `j`. -/
theorem avoid_switch_iff : (∀ s ∈ switch a b, need s t = false) ↔ t = a ∨ t = b := by
  constructor
  · intro h
    have eq_bit (p q : Bool) : (p != q) = false → p = q := by simp
    have pin (i : Fin d) (he : a i = b i) : t i = a i := by
      have hs : (i, i, false, a i) ∈ switch a b := by
        simp [mem_switch, need, he]
      exact eq_bit _ _ (h _ hs)
    have parity (i j : Fin d) (he : Bool.xor (a i) (a j) = Bool.xor (b i) (b j)) :
        Bool.xor (t i) (t j) = Bool.xor (a i) (a j) := by
      have hs : (i, j, true, Bool.xor (a i) (a j)) ∈ switch a b := by
        simp [mem_switch, need, he]
      exact eq_bit _ _ (h _ hs)
    by_cases ha : t = a
    · exact Or.inl ha
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact Or.inr (funext fun j =>
      (two_bits _ _ _ _ _ _ (pin i) (pin j) (parity i j)).resolve_left hi)
  · rintro (rfl | rfl) s hs
    · exact (mem_switch.mp hs).1
    · exact (mem_switch.mp hs).2

variable {W : Type*} {R R' : Slot d → W → Prop} {w w' : Slot d → W} {z : W}

def valid (R : Slot d → W → Prop) (z : W) (x : Assignment d W) : Prop :=
  ∀ s, if need s x.1 then R s (x.2 s) else x.2 s = z

def complete (w : Slot d → W) (z : W) (t : Tag d) : Assignment d W :=
  (t, fun s => if need s t then w s else z)

theorem complete_ne (w : Slot d → W) (z : W) (hab : a ≠ b) :
    complete w z a ≠ complete w z b :=
  fun he => hab (congrArg Prod.fst he)

theorem valid_complete_iff : valid R z (complete w z t) ↔ ∀ s, need s t = true → R s (w s) := by
  unfold valid complete
  apply forall_congr'
  intro s
  cases h : need s t <;> simp [h]

theorem needed_outside (ht : t = a ∨ t = b) (hs : need s t = true) : s ∉ switch a b := by
  intro hm
  exact Bool.false_ne_true ((avoid_switch_iff.mpr ht s hm).symm.trans hs)

/-- Changing the supplied witnesses at any switched slots leaves either completion identical. -/
theorem complete_congr (z : W) (ht : t = a ∨ t = b)
    (hw : ∀ s, s ∉ switch a b → w s = w' s) : complete w z t = complete w' z t := by
  refine Prod.ext rfl (funext fun s => ?_)
  by_cases h : need s t = true
  · simp [complete, h, hw s (needed_outside ht h)]
  · simp [complete, h]

/-- Arbitrary replacement on the switched slots preserves the entire two endpoint fibers. -/
theorem valid_congr_switch (z : W) (x : Assignment d W) (ht : x.1 = a ∨ x.1 = b)
    (he : ∀ s, s ∉ switch a b → ∀ u, R s u ↔ R' s u) : valid R z x ↔ valid R' z x := by
  apply forall_congr'
  intro s
  by_cases h : need s x.1 = true
  · simpa only [ite_eq_left h] using he s (needed_outside ht h) (x.2 s)
  · simp [h]

theorem valid_exact_two (z : W)
    (hout : ∀ s, s ∉ switch a b → ∀ u, R s u ↔ u = w s)
    (hoff : ∀ s, s ∈ switch a b → ∀ u, ¬R s u) (x : Assignment d W) :
    valid R z x ↔ x = complete w z a ∨ x = complete w z b := by
  constructor
  · intro hx
    have ht : x.1 = a ∨ x.1 = b := by
      apply avoid_switch_iff.mp
      intro s hs
      cases h : need s x.1 with
      | false => rfl
      | true => exact (hoff s hs _ ((ite_eq_left h).mp (hx s))).elim
    have he : x = complete w z x.1 := by
      refine Prod.ext rfl (funext fun s => ?_)
      by_cases h : need s x.1 = true
      · simpa only [complete, ite_eq_left h] using
          (hout s (needed_outside ht h) _).mp ((ite_eq_left h).mp (hx s))
      · simpa only [complete, ite_eq_right h] using (ite_eq_right h).mp (hx s)
    exact ht.imp (fun h => he.trans (congrArg (complete w z) h))
      (fun h => he.trans (congrArg (complete w z) h))
  · have endpoint {t : Tag d} (ht : t = a ∨ t = b) : valid R z (complete w z t) :=
      valid_complete_iff.mpr fun s h => (hout s (needed_outside ht h) _).mpr rfl
    rintro (rfl | rfl)
    · exact endpoint (Or.inl rfl)
    · exact endpoint (Or.inr rfl)

/-- Unique outside witnesses suffice; no finite or decidable witness type is required. -/
theorem exists_exact_two (z : W) (hab : a ≠ b)
    (hout : ∀ s, s ∉ switch a b → ∃! u, R s u)
    (hoff : ∀ s, s ∈ switch a b → ∀ u, ¬R s u) :
    ∃ w : Slot d → W, complete w z a ≠ complete w z b ∧
      ∀ x, valid R z x ↔ x = complete w z a ∨ x = complete w z b := by
  have supply (s : Slot d) : ∃ v, s ∉ switch a b → ∀ u, R s u ↔ u = v := by
    by_cases hs : s ∈ switch a b
    · exact ⟨z, fun h => (h hs).elim⟩
    obtain ⟨v, hv, hu⟩ := hout s hs
    exact ⟨v, fun _ u => ⟨hu u, fun h => h.symm ▸ hv⟩⟩
  choose w hw using supply
  exact ⟨w, complete_ne w z hab, valid_exact_two z hw hoff⟩

end Half
