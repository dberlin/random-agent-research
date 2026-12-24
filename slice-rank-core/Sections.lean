module

public import Compress

@[expose] public section
noncomputable section
namespace SliceCore.Rect
open Classical Proxy

variable {I J F : Type} {A : I → Type} [Field F] {l : ℕ}

/-- The list fixes the one-variable factors; only their partners may vary. -/
def Uses (T : (∀ i, A i) → F) (slot : Fin l → I) (f : ∀ j, A (slot j) → F) :=
  ∃ r : Fin l → (∀ i, A i) → F,
    (∀ j x y, (∀ i, i ≠ slot j → x i = y i) → r j x = r j y) ∧
    ∀ x, T x = ∑ j, f j (x (slot j)) * r j x

variable [∀ i, Nonempty (A i)]

private theorem diag (i : I) (v : A i) : embed i v i = v := by
  simp only [embed, Function.update_self]

omit [∀ i, Nonempty (A i)] in
private theorem diag_update (x : I → ∀ i, A i) (i : I) (w : ∀ i, A i) :
    (fun t => Function.update x i w t t) = Function.update (fun t => x t t) i (w i) := by
  funext t
  by_cases h : t = i
  · subst t; simp
  · simp [h]

variable [Fintype I] [∀ i, Fintype (A i)]

theorem uses_pad (T : (∀ i, A i) → F) (slot : Fin l → I) (f : ∀ j, A (slot j) → F) :
    Uses T slot f ↔ Vanishes (pad T) slot (fun j w => f j (w (slot j))) := by
  constructor
  · rintro ⟨r, away, eq⟩
    exact (extend (T := T) ⟨slot, f, r, away, eq⟩).vanishes
  · intro h
    obtain ⟨D, rfl, factors⟩ := h.decompose
    refine ⟨fun j x => D.rest j (fun i => embed i (x i)), ?_, ?_⟩
    · intro j x y e
      apply D.away
      intro i hi
      exact congrArg (embed i) (e i hi)
    · intro x
      simpa only [pad, diag, factors] using D.eq_sum (fun i => embed i (x i))

def copies (A : I → Type) (F : Type) [Field F] (i : I) :
    Submodule F ((∀ i, A i) → F) where
  carrier := {y | ∀ v w, v i = w i → y v = y w}
  add_mem' := fun ha hb v w h => congrArg₂ (· + ·) (ha v w h) (hb v w h)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ ha v w h => congrArg (c • ·) (ha v w h)

variable (T : J → (∀ i, A i) → F)

theorem initial : Decodes (copies A F) (fun j => pad (T j))
    (fun i => Finset.univ.image (embed (V := A) i)) := by
  intro i
  let L := LinearMap.funLeft F F (fun w : ∀ i, A i => embed i (w i))
  have loc (y z : (∀ i, A i) → F) (h : ∀ v ∈ Finset.univ.image (embed i), y v = z v) :
      L y = L z := by
    funext w
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (w i)))
  refine ⟨⟨L, loc, ?_⟩, ?_, ?_⟩
  · intro y v hv
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    simp only [L, LinearMap.funLeft_apply, diag]
  · intro y v w e
    simp only [L, LinearMap.funLeft_apply, e]
  · intro j
    funext x
    simp only [along, L, LinearMap.funLeft_apply, pad, diag_update, diag, Function.update_eq_self]

omit [∀ i, Nonempty (A i)] [∀ i, Fintype (A i)] in
private theorem constant_copies {U : J → (I → ∀ i, A i) → F} {B : I → Finset (∀ i, A i)}
    (dec : Decodes (copies A F) U B) (j : J) (x y : I → ∀ i, A i)
    (agree : ∀ i, x i i = y i i) : U j x = U j y := by
  suffices ∀ S : Finset I, ∀ z : I → ∀ i, A i, (∀ i, z i i = y i i) →
      (∀ i ∉ S, z i = y i) → U j z = U j y from this Finset.univ x agree (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z _ h
    rw [show z = y from funext fun i => h i (by simp)]
  | @insert i S _ ih =>
    intro z a h
    obtain ⟨D, inside, fix⟩ := dec i
    trans U j (Function.update z i (y i))
    · rw [← fix j]
      simp only [along, Function.update_idem, Function.update_self]
      exact inside _ _ _ (a i)
    · apply ih
      · intro t
        by_cases e : t = i
        · subst t; simp
        · rw [Function.update_of_ne e, a]
      · intro t ht
        by_cases e : t = i
        · subst t; simp
        · rw [Function.update_of_ne e, h t (by simp [e, ht])]

/-- Descend any invariant of the decoded product-alphabet tables to unequal axes. -/
theorem unpad {width : ℕ} {B : I → Finset (∀ i, A i)} {P : J → (I → ∀ i, A i) → F}
    (sub : ∀ i, B i ⊆ Finset.univ.image (embed (V := A) i))
    (size : ∀ i, (B i).card ≤ width) (dec : Decodes (copies A F) P B)
    (agree : ∀ j x, (∀ i, x i ∈ B i) → P j x = pad (T j) x) :
    ∃ (S : ∀ i, Finset (A i)) (U : J → (∀ i, A i) → F),
      (∀ i, (S i).card ≤ width) ∧
      (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧
      (∀ i, ∃ D : Decoder F (S i), ∀ j x, D.lift (fun v => U j (Function.update x i v)) (x i) = U j x) ∧
      (∀ j, P j = pad (U j)) ∧ ∀ i, S i = (B i).image (fun v => v i) := by
  let S (i : I) := (B i).image (fun v => v i)
  let U (j : J) (x : ∀ i, A i) := P j (fun i => embed i (x i))
  have eq (j : J) : P j = pad (U j) := by
    funext x
    exact constant_copies dec j _ _ (fun i => (diag i (x i i)).symm)
  refine ⟨S, U, fun i => Finset.card_image_le.trans (size i), ?_, ?_, eq, fun _ => rfl⟩
  · intro j x hx
    have mem (i : I) : embed i (x i) ∈ B i := by
      obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp (hx i)
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (sub i hw)
      rw [← hwx, diag]
      exact hw
    simpa only [pad, diag] using agree j _ mem
  · intro i
    obtain ⟨D, _, fix⟩ := dec i
    let pull := LinearMap.funLeft F F (fun w : ∀ i, A i => w i)
    let L := (LinearMap.funLeft F F (embed i)).comp (D.lift.comp pull)
    have loc (y z : A i → F) (h : ∀ v ∈ S i, y v = z v) : L y = L z := by
      have he := D.localize (pull y) (pull z) (fun w hw => h (w i) (Finset.mem_image_of_mem _ hw))
      exact congrArg (LinearMap.funLeft F F (embed i)) he
    refine ⟨⟨L, loc, ?_⟩, ?_⟩
    · intro y v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (sub i hw)
      simp only [L, LinearMap.comp_apply, LinearMap.funLeft_apply, diag, D.section_eq _ _ hw, pull]
    · intro j x
      have h := congrFun (fix j) (fun t => embed t (x t))
      rw [eq] at h
      simp only [along, pad, diag_update, diag] at h
      exact h

/-- A single physical box and base-field sections preserve all short prescribed
factor lists, including repeated factors and factors only defined after extension. -/
theorem sections [Fintype J] (k : ℕ) :
    ∃ (S : ∀ i, Finset (A i)) (U : J → (∀ i, A i) → F),
      (∀ i, (S i).card ≤ Fintype.card J * bound k (Fintype.card I - 1)) ∧
      (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧
      (∀ i, ∃ D : Decoder F (S i), ∀ j x, D.lift (fun v => U j (Function.update x i v)) (x i) = U j x) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < k →
      ∀ (slot : Fin l → I) (f : ∀ j, A (slot j) → E),
        Uses (fun x => ∑ j, c j * g (T j x)) slot f ↔ Uses (fun x => ∑ j, c j * g (U j x)) slot f := by
  obtain ⟨B, P, sub, size, dec, agree, same⟩ := compress (initial T) k
  obtain ⟨S, U, size', agree', dec', eq, _⟩ := unpad T sub size dec agree
  refine ⟨S, U, size', agree', dec', ?_⟩
  intro E _ g c l hl slot f
  rw [uses_pad, uses_pad]
  have h := same E g c l hl slot (fun j w => f j (w (slot j)))
  simp only [eq] at h
  exact h

#print axioms uses_pad
#print axioms sections
end SliceCore.Rect
