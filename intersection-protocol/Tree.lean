import Main

/-! Binary communication trees with arbitrary input and output alphabets. The domain
of a correctness assertion can be any relation; the depth bound is unconditional. -/

namespace IntersectionProtocol

open Finset

inductive Tree (X Y Z : Type*)
  | leaf (out : Z)
  | alice (f : X → Bool) (lo hi : Tree X Y Z)
  | bob (g : Y → Bool) (lo hi : Tree X Y Z)

namespace Tree
variable {X Y Z : Type*}

def depth : Tree X Y Z → ℕ
  | .leaf _ => 0
  | .alice _ l r | .bob _ l r => max l.depth r.depth + 1

def eval : Tree X Y Z → X → Y → Z
  | .leaf z, _, _ => z
  | .alice f l r, x, y => if f x then r.eval x y else l.eval x y
  | .bob f l r, x, y => if f y then r.eval x y else l.eval x y

/-- Local encoding of each input, and public relabelling of leaves. -/
theorem translate {ι : Type*} (a : X → Finset ι) (b : Y → Finset ι) (out : Finset ι → Z)
    (t : Protocol ι) : ∃ u : Tree X Y Z, u.depth = t.depth ∧
      ∀ x y, u.eval x y = out (t.eval (a x) (b y)) := by
  induction t with
  | leaf o => exact ⟨.leaf (out o), rfl, fun _ _ => rfl⟩
  | alice f l r il ir =>
    obtain ⟨l', dl, el⟩ := il
    obtain ⟨r', dr, er⟩ := ir
    exact ⟨.alice (f ∘ a) l' r', by simp [depth, Protocol.depth, dl, dr],
      fun x y => by simp only [eval, Protocol.eval, Function.comp_apply, el, er]; split <;> rfl⟩
  | bob f l r il ir =>
    obtain ⟨l', dl, el⟩ := il
    obtain ⟨r', dr, er⟩ := ir
    exact ⟨.bob (f ∘ b) l' r', by simp [depth, Protocol.depth, dl, dr],
      fun x y => by simp only [eval, Protocol.eval, Function.comp_apply, el, er]; split <;> rfl⟩
end Tree

/-- Corollary 2. The rectangle names need not be consecutive, and empty rectangles
are allowed. The output alphabet is arbitrary with a default for unused leaves. -/
theorem partition_protocol {X Y Z ι : Type*} [Nonempty Z] [DecidableEq ι]
    (xs : Finset X) (ys : Finset Y) (M : Finset ι) (A : ι → Set X) (B : ι → Set Y)
    (F : X → Y → Z) (color : ι → Z)
    (cover : ∀ x ∈ xs, ∀ y ∈ ys, ∃! i, i ∈ M ∧ x ∈ A i ∧ y ∈ B i)
    (mono : ∀ i ∈ M, ∀ x ∈ xs, ∀ y ∈ ys, x ∈ A i → y ∈ B i → F x y = color i) :
    ∃ t : Tree X Y Z, t.depth ≤ 30 * Nat.clog 2 M.card ^ 2 + 6 ∧
      ∀ x ∈ xs, ∀ y ∈ ys, t.eval x y = F x y := by
  classical
  let a := fun x => M.filter (fun i => x ∈ A i)
  let b := fun y => M.filter (fun i => y ∈ B i)
  have one : ∀ x ∈ xs, ∀ y ∈ ys, ∃ i ∈ M, a x ∩ b y = {i} ∧ F x y = color i := by
    intro x hx y hy
    obtain ⟨i, ⟨hi, ha, hb⟩, hu⟩ := cover x hx y hy
    refine ⟨i, hi, ?_, mono i hi x hx y hy ha hb⟩
    ext j
    simp only [a, b, mem_inter, mem_filter, mem_singleton]
    exact ⟨fun h => hu j ⟨h.1.1, h.1.2, h.2.2⟩, by rintro rfl; exact ⟨⟨hi, ha⟩, hi, hb⟩⟩
  have sub : patterns (xs.image a) (ys.image b) ⊆ M.image (fun i => {i}) := by
    intro s hs
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_patterns.mp hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    obtain ⟨i, hi, he, _⟩ := one x hx y hy
    exact mem_image.mpr ⟨i, hi, he.symm⟩
  let out := fun s : Finset ι => if h : s.Nonempty then color h.choose else Classical.arbitrary Z
  obtain ⟨t, hd, he⟩ := main_protocol (xs.image a) (ys.image b)
  obtain ⟨u, du, eu⟩ := Tree.translate a b out t
  refine ⟨u, du.le.trans (hd.trans ?_), fun x hx y hy => ?_⟩
  · have hc := Nat.clog_le_of_le_pow (b := 2)
      (((card_le_card sub).trans card_image_le).trans (Nat.le_pow_clog one_lt_two _))
    gcongr
  · obtain ⟨i, hi, hs, hf⟩ := one x hx y hy
    rw [eu, he _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy), hs, hf]
    have hn : ({i} : Finset ι).Nonempty := singleton_nonempty _
    simp only [out, dite_eq_left hn, mem_singleton.mp hn.choose_spec]

variable {X Z : Type*}

def Can (c : ℕ) (D : X → X → Prop) (F : X → X → Z) : Prop :=
  ∃ t : Tree X X Z, t.depth ≤ c ∧ ∀ x y, D x y → t.eval x y = F x y

namespace Can
variable {c b : ℕ} {D D' : X → X → Prop} {F : X → X → Z}

theorem mono (h : Can c D F) (hc : c ≤ b) (hd : ∀ x y, D' x y → D x y) : Can b D' F := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht.trans hc, fun x y h => he x y (hd x y h)⟩

theorem constant (z : Z) (h : ∀ x y, D x y → z = F x y) : Can c D F :=
  ⟨.leaf z, Nat.zero_le _, h⟩

/-- `false` for Alice, `true` for Bob. -/
def side (bob : Bool) (x y : X) := if bob then y else x

theorem ask (bob : Bool) (p : X → Prop)
    (yes : Can c (fun x y => D x y ∧ p (side bob x y)) F)
    (no : Can c (fun x y => D x y ∧ ¬p (side bob x y)) F) : Can (c+1) D F := by
  classical
  obtain ⟨r, dr, er⟩ := yes
  obtain ⟨l, dl, el⟩ := no
  cases bob
  · refine ⟨.alice (fun x => decide (p x)) l r, Nat.succ_le_succ (max_le dl dr), ?_⟩
    intro x y h
    by_cases hp : p x
    · simpa [Tree.eval, hp] using er x y ⟨h, hp⟩
    · simpa [Tree.eval, hp] using el x y ⟨h, hp⟩
  · refine ⟨.bob (fun y => decide (p y)) l r, Nat.succ_le_succ (max_le dl dr), ?_⟩
    intro x y h
    by_cases hp : p y
    · simpa [Tree.eval, hp] using er x y ⟨h, hp⟩
    · simpa [Tree.eval, hp] using el x y ⟨h, hp⟩

/-- A sender may choose any matching name. Even when no name matches off the
promise, the resulting tree has depth at most `c+b`. -/
theorem send [Nonempty Z] {ι : Type*} [DecidableEq ι] (bob : Bool) (b : ℕ)
    (M : Finset ι) (p : ι → X → Prop) (size : M.card ≤ 2^b)
    (cover : ∀ x y, D x y → ∃ i ∈ M, p i (side bob x y))
    (next : ∀ i ∈ M, Can c (fun x y => D x y ∧ p i (side bob x y)) F) : Can (c+b) D F := by
  classical
  induction b generalizing M D with
  | zero =>
    rcases M.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact constant (Classical.arbitrary Z) fun x y h => by simpa using cover x y h
    refine (next i hi).mono le_rfl fun x y h => ⟨h, ?_⟩
    obtain ⟨j, hj, hp⟩ := cover x y h
    rwa [card_le_one.mp (by simpa using size) i hi j hj]
  | succ b ih =>
    by_cases h : M.card ≤ 2^b
    · exact (ih M h cover next).mono (by omega) fun _ _ => id
    obtain ⟨N, sub, hn⟩ := exists_subset_card_eq (show 2^b ≤ M.card by omega)
    have hs := card_sdiff_add_card_eq_card sub
    rw [pow_succ] at size
    refine ask bob (fun z => ∃ i ∈ N, p i z) ?_ ?_
    · exact ih N hn.le (fun _ _ h => h.2) (fun i hi =>
        (next i (sub hi)).mono le_rfl fun _ _ h => ⟨h.1.1, h.2⟩)
    · refine ih (M \ N) (by omega) ?_ (fun i hi =>
        (next i (mem_sdiff.mp hi).1).mono le_rfl fun _ _ h => ⟨h.1.1, h.2⟩)
      intro x y hd
      obtain ⟨i, hi, hp⟩ := cover x y hd.1
      exact ⟨i, mem_sdiff.mpr ⟨hi, fun h => hd.2 ⟨i, h, hp⟩⟩, hp⟩
end Can
end IntersectionProtocol
