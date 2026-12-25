module

public import MultiAxisTestsBox

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Module Finset

variable {F A N Z : Type} [Field F] [Fintype A] {X : A → Type} [∀ a, Fintype (X a)]
  [Fintype N] {d m : ℕ}

abbrev Letter (m : ℕ) (Z : Type) := Fin m ⊕ Z
abbrev Cube (A : Type) (m : ℕ) := A → Fin m
abbrev Face (a : A) (m : ℕ) := {b // b ≠ a} → Fin m

def label (z : Z) : Option (Fin m) → Letter m Z
  | none => .inr z
  | some i => .inl i

def low (y : Cube A m) (a : A) : Letter m Z := .inl (y a)

def face (a : A) (z : Z) (i : Option (Fin m)) (y : Face a m) (b : A) : Letter m Z :=
  if h : b = a then label z i else .inl (y ⟨b,h⟩)

def insertAt (a : A) (i : Fin m) (y : Face a m) : Cube A m :=
  (Equiv.piSplitAt a (fun _ => Fin m)).symm (i,y)

omit [Fintype A] in
theorem insert_self (a : A) (i : Fin m) (y : Face a m) : insertAt a i y a = i :=
  congrArg Prod.fst ((Equiv.piSplitAt a (fun _ => Fin m)).apply_symm_apply (i,y))

omit [Fintype A] in
theorem insert_other (a : A) (i : Fin m) (y : Face a m) (b : A) (h : b ≠ a) :
    insertAt a i y b = y ⟨b,h⟩ :=
  congrFun (congrArg Prod.snd ((Equiv.piSplitAt a (fun _ => Fin m)).apply_symm_apply (i,y))) ⟨b,h⟩

omit [Fintype A] in
theorem face_low (a : A) (z : Z) (i : Fin m) (y : Face a m) :
    face a z (some i) y = low (insertAt a i y) := by
  funext b
  by_cases h : b = a
  · subst b; simp [face, low, label, insert_self]
  · simp [face, low, h, insert_other]

private theorem relabel (B : N → Point X → F) (x : Param X (Letter m Z) → F)
    (r : A → Letter m Z → Letter m Z) (p q : A → Letter m Z) (h : ∀ a, r a (p a) = q a) :
    rows B (fun s => x ⟨s.1,r s.1 s.2.1,s.2.2⟩) p = rows B x q := by
  apply LinearMap.ext
  intro v
  simp only [rows_apply, pair, entry, h]

omit [Fintype A] in
private theorem label_swap (z : Z) (j k : Option (Fin m)) :
    Equiv.swap (label z none) (label z j) (label z (Equiv.swap none j k)) = label z k := by
  have inj : Function.Injective (label (m := m) z) := by
    intro u v eq
    cases u <;> cases v <;> simp_all [label]
  by_cases h : k = none
  · subst k; simp
  by_cases g : k = j
  · subst k; simp
  rw [Equiv.swap_apply_of_ne_of_ne h g, Equiv.swap_apply_of_ne_of_ne (inj.ne h) (inj.ne g)]

variable {B : N → Point X → F} {x : Param X (Letter m Z) → F}

def conditional (B : N → Point X → F) (x : Param X (Letter m Z) → F) (a : A) (z : Z) :=
  residual (blocks (rows B x) (face a z)) none

/-- At generic product coordinates each high slice costs at most `m` dimensions
already conditional on the low cube, without ordering the high slices. -/
theorem conditional_le (best : Best (rows B) x) (sparse : Sparse B d) (dm : d ≤ m)
    (pos : 0 < m) (a : A) (z : Z) : finrank F (conditional B x a z) ≤ m := by
  have w := best.width (face a z) none (by
    intro j
    let r := fun (b : A) (u : Letter m Z) => if b = a then
      Equiv.swap (label z none) (label z j) u else u
    refine ⟨fun s => x ⟨s.1,r s.1 s.2.1,s.2.2⟩, fun k hk => ⟨Equiv.swap none j k, ?_, ?_⟩⟩
    · exact fun e => hk (by simpa using congrArg (Equiv.swap none j) e)
    · intro t
      apply relabel B x r
      intro b
      by_cases h : b = a
      · subst b; simp only [r, face, ↓reduceDIte, ↓reduceIte, label_swap]
      · simp [r, face, h])
  have upper := sparse.box x (face a z) (fun _ => label z) (by
    intro i y b
    by_cases h : b = a
    · exact ⟨i, by simp [face,h]⟩
    · exact ⟨some (y ⟨b,h⟩), by simp [face,h,label]⟩)
  rw [Fintype.card_option, Fintype.card_fin] at w
  by_contra! bad
  have large : (m+1)*(m+1) ≤ d*(m+1)+1 :=
    (Nat.mul_le_mul_left (m+1) bad).trans (w.trans upper)
  have h := Nat.mul_le_mul_right (m+1) dm
  rw [Nat.add_mul, one_mul] at large
  omega

def square (p : A → Letter m Z) (a b : A) (z w : Z)
    (i : Option (Fin m) × Option (Fin m)) (_ : Unit) (c : A) : Letter m Z :=
  if c = a then label z i.1 else if c = b then label w i.2 else p c

/-- Each two-high corner is redundant modulo the other entries of its
(m+1)-square: otherwise symmetry forces every entry to be independent. -/
theorem square_zero (best : Best (rows B) x) (sparse : Sparse B d) (dm : d ≤ m)
    (pos : 0 < m) (p : A → Letter m Z) (a b : A) (z w : Z) (v : N → F)
    (zero : ∀ i, i ≠ (none,none) → rows B x (square p a b z w i ()) v = 0) :
    rows B x (square p a b z w (none,none) ()) v = 0 := by
  let q := square p a b z w
  have h := best.width q (none,none) (by
    intro j
    let r := fun (c : A) (u : Letter m Z) =>
      if c = a then Equiv.swap (label z none) (label z j.1) u else
      if c = b then Equiv.swap (label w none) (label w j.2) u else u
    refine ⟨fun s => x ⟨s.1,r s.1 s.2.1,s.2.2⟩, fun k hk =>
      ⟨(Equiv.swap none j.1 k.1, Equiv.swap none j.2 k.2), ?_, ?_⟩⟩
    · intro eq
      apply hk
      exact Prod.ext (by simpa using congrArg (Equiv.swap none j.1) (congrArg Prod.fst eq))
        (by simpa using congrArg (Equiv.swap none j.2) (congrArg Prod.snd eq))
    · intro t
      apply relabel B x r
      intro c
      simp only [q, square, r]
      split_ifs <;> first | exact label_swap _ _ _ | rfl)
  let c := fun (k : A) (i : Option (Fin m)) =>
    if k = a then label z i else if k = b then label w i else p k
  have upper := sparse.box x q c (by
    intro i y k
    by_cases e : k = a
    · exact ⟨i.1, by simp [q, square, c, e]⟩
    · exact ⟨i.2, by simp [q, square, c, e]⟩)
  let R := blocks (rows B x) q
  have dim : finrank F (residual R (none,none)) = 0 := by
    by_contra! bad
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] at h
    have large := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero bad)).trans (h.trans upper)
    have le := Nat.mul_le_mul_right (m+1) dm
    rw [Nat.add_mul, one_mul] at large
    omega
  have mem : R (none,none) v ∈ residual R (none,none) :=
    ⟨v, mem_silent.mpr fun i hi => funext fun _ => zero i hi, rfl⟩
  rw [Submodule.finrank_eq_zero.mp dim, Submodule.mem_bot] at mem
  exact congrFun mem ()

private def highs (p : A → Letter m Z) := univ.filter fun a => ∃ z, p a = Sum.inr z

private theorem outside {p : A → Letter m Z} {b : A} (h : b ∉ highs p) :
    ∃ i, p b = Sum.inl i := by
  cases e : p b with
  | inl i => exact ⟨i,rfl⟩
  | inr z => exact False.elim (h (mem_filter.mpr ⟨mem_univ _,z,e⟩))

/-- Two-high squares eliminate all the higher blocks, by induction on the
number of high axes. This avoids a choice of term order on tensor entries. -/
theorem all_blocks (best : Best (rows B) x) (sparse : Sparse B d) (dm : d ≤ m) (pos : 0 < m)
    (v : N → F) (cube : ∀ y, rows B x (low y) v = 0)
    (single : ∀ a z y, rows B x (face a z none y) v = 0) (p : A → Letter m Z) :
    rows B x p v = 0 := by
  induction p using WellFounded.induction (measure (fun p : A → Letter m Z => #(highs p))).wf with
  | h p ih =>
    by_cases ex : ∃ a, a ∈ highs p
    · obtain ⟨a,ha⟩ := ex
      obtain ⟨z,hz⟩ := (mem_filter.mp ha).2
      by_cases more : ∃ b, b ∈ highs p ∧ b ≠ a
      · obtain ⟨b,hb,ne⟩ := more
        obtain ⟨w,hw⟩ := (mem_filter.mp hb).2
        let q := square p a b z w
        have eq : q (none,none) () = p := by
          funext c
          simp only [q, square, label]
          split_ifs with h k
          · exact h.symm ▸ hz.symm
          · exact k.symm ▸ hw.symm
          · rfl
        rw [← eq]
        apply square_zero best sparse dm pos
        intro i hi
        apply ih (q i ())
        change #(highs (q i ())) < #(highs p)
        apply card_lt_card
        constructor
        · intro k hk
          by_cases ka : k = a
          · exact ka.symm ▸ ha
          by_cases kb : k = b
          · exact kb.symm ▸ hb
          obtain ⟨r,hr⟩ := (mem_filter.mp hk).2
          exact mem_filter.mpr ⟨mem_univ _,r,by simpa [q,square,ka,kb] using hr⟩
        · intro sub
          apply hi
          obtain ⟨r,hr⟩ := (mem_filter.mp (sub ha)).2
          obtain ⟨s,hs⟩ := (mem_filter.mp (sub hb)).2
          apply Prod.ext
          · cases e : i.1 with
            | none => rfl
            | some k => simp [q,square,e,label] at hr
          · cases e : i.2 with
            | none => rfl
            | some k => simp [q,square,ne,e,label] at hs
      · have h (b : {b // b ≠ a}) : ∃ i, p b = Sum.inl i :=
          outside fun hb => more ⟨b,hb,b.property⟩
        choose y hy using h
        have eq : p = face a z none y := by
          funext b
          by_cases e : b = a
          · subst b; simp [face, label, hz]
          · simpa [face,e] using hy ⟨b,e⟩
        rw [eq]
        exact single a z y
    · choose y hy using fun a => outside (p := p) (b := a) (fun h => ex ⟨a,h⟩)
      rw [show p = low y from funext hy]
      exact cube y

/-- Extra rows indexed by physical tuples can realize all coordinate probes,
so at maximum rank the full set of product readings is injective. -/
theorem best_separates {y : Param X (Letter m (Point X)) → F}
    (best : Best (rows B) y) (ind : LinearIndependent F B) (v : N → F)
    (van : ∀ p, rows B y p v = 0) : v = 0 := by
  let δ : Param X (Letter m (Point X)) → F := fun s => match s.2.1 with
    | .inl _ => 0
    | .inr z => if z s.1 = s.2.2 then 1 else 0
  have ident (z w : Point X) : entry δ (fun _ => .inr z) w = if z = w then 1 else 0 := by
    by_cases h : z = w
    · subst w; simp [entry,δ]
    obtain ⟨a,ha⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)
  have ker : nullRows (rows B δ) Set.univ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    change u = 0
    apply funext
    apply Fintype.linearIndependent_iff.mp ind u
    funext z
    have h := mem_nullRows.mp hu (fun _ => .inr z) (Set.mem_univ _)
    simpa [rows_apply, pair, ident, ite_mul, Finset.sum_apply, mul_comm] using h
  have h := best Set.univ δ
  rw [ker, finrank_bot] at h
  have mem : v ∈ nullRows (rows B y) Set.univ := mem_nullRows.mpr fun p _ => van p
  rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h), Submodule.mem_bot] at mem

#check best_separates
#print axioms best_separates
#check all_blocks
#print axioms all_blocks
#check conditional_le
#print axioms conditional_le
#check square_zero
#print axioms square_zero
end SliceCore.Block.MultiAxis
