module

public import Model
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Noise
noncomputable section
open Finset
open scoped Classical

namespace Wiring
variable {X Y : Type} {A : Set (X → Bool)} {B : Set (Y → Bool)}
  {f g : X → Bool} {s t : ℕ}

/-- One gate, reading any two available wires (one for negation). -/
inductive Gate (A : Set (X → Bool)) : (X → Bool) → Prop where
  | and {f g : X → Bool} : f ∈ A → g ∈ A → Gate A (fun x => f x && g x)
  | or {f g : X → Bool} : f ∈ A → g ∈ A → Gate A (fun x => f x || g x)
  | not {f : X → Bool} : f ∈ A → Gate A (fun x => !(f x))

/-- A straight-line program with at most `s` further gates. Wires are named by
    their truth tables; a gate adds its result without consuming either input. -/
inductive Run : Set (X → Bool) → ℕ → (X → Bool) → Prop where
  | output {A : Set (X → Bool)} {s : ℕ} {f : X → Bool} : f ∈ A → Run A s f
  | step {A : Set (X → Bool)} {s : ℕ} {f g : X → Bool} :
      Gate A g → Run (insert g A) s f → Run A (s+1) f

def inputs (V : Type) : Set (Cube V → Bool) :=
  {f | (∃ b, f = fun _ => b) ∨ (∃ i, f = fun x => x i)}

private theorem Gate.map (h : Gate A f) (e : Y → X)
    (he : ∀ a ∈ A, (fun x => a (e x)) ∈ B) : Gate B (fun x => f (e x)) := by
  cases h with
  | and h k => exact .and (he _ h) (he _ k)
  | or h k => exact .or (he _ h) (he _ k)
  | not h => exact .not (he _ h)

private theorem Run.map (h : Run A s f) (e : Y → X)
    (he : ∀ a ∈ A, (fun x => a (e x)) ∈ B) : Run B s (fun x => f (e x)) := by
  induction h generalizing B with
  | output ha => exact .output (he _ ha)
  | @step A s f g hg _ ih =>
    refine .step (hg.map e he) (ih ?_)
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact Set.mem_insert _ _
    · exact Set.subset_insert _ _ (he _ ha)

private theorem Run.weaken {C : Set (X → Bool)} (h : Run A s f) (hAC : A ⊆ C) : Run C s f :=
  h.map id (fun _ ha => hAC ha)

private theorem Run.mono (h : Run A s f) (hst : s ≤ t) : Run A t f := by
  induction h generalizing t with
  | output ha => exact .output ha
  | step hg _ ih =>
    cases t with
    | zero => omega
    | succ t => exact .step hg (ih (by omega))

private theorem Run.bind (h : Run A s f) (k : Run (insert f A) t g) : Run A (s+t) g := by
  induction h with
  | output ha =>
    exact (k.weaken (Set.insert_subset_iff.mpr ⟨ha, Set.Subset.rfl⟩)).mono (by omega)
  | step hw _ ih =>
    rw [Nat.succ_add]
    exact .step hw (ih (k.weaken (Set.insert_subset_iff.mpr
      ⟨Set.mem_insert _ _, (Set.subset_insert _ _).trans (Set.subset_insert _ _)⟩)))

private theorem Run.binary {p : X → Bool} (h : Run A s f) (k : Run A t g)
    {r : ℕ} (l : Run (insert g (insert f A)) r p) : Run A (s+t+r) p := by
  rw [Nat.add_assoc]
  exact h.bind ((k.weaken (Set.subset_insert f A)).bind l)

end Wiring

open Wiring
variable {V W U : Type} {s t : ℕ} {f g : Cube V → Bool}

/-- Boolean circuits on `V` with free input wires and constants, arbitrary fan-out,
    and at most `s` two-input AND/OR or one-input NOT gates. -/
def Small (s : ℕ) (f : Cube V → Bool) : Prop := Run (inputs V) s f

namespace Small

theorem var (i : V) : Small 0 (fun x : Cube V => x i) := Run.output (Or.inr ⟨i, rfl⟩)

theorem const (b : Bool) : Small 0 (fun _ : Cube V => b) := Run.output (Or.inl ⟨b, rfl⟩)

theorem zero_cases (h : Small 0 f) :
    (∃ b, f = fun _ => b) ∨ (∃ i, f = fun x => x i) := by
  cases h with | output ha => exact ha

theorem mono (h : Small s f) (hst : s ≤ t) : Small t f := Run.mono h hst

theorem subst (h : Small s f) (e : Cube W → Cube V) (he : ∀ i, Small 0 (fun x => e x i)) :
    Small s (fun x => f (e x)) := by
  apply Run.map h e
  intro a ha
  rcases (show (∃ b, a = fun _ => b) ∨ (∃ i, a = fun x => x i) from ha) with
    ⟨b, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact (he i).zero_cases

theorem not (h : Small s f) : Small (s+1) (fun x => !(f x)) :=
  Run.bind h (.step (.not (Set.mem_insert _ _)) (.output (Set.mem_insert _ _)))

theorem and (h : Small s f) (k : Small t g) : Small (s+t+1) (fun x => f x && g x) :=
  Run.binary h k (.step (.and (Set.subset_insert _ _ (Set.mem_insert _ _))
    (Set.mem_insert _ _)) (.output (Set.mem_insert _ _)))

theorem or (h : Small s f) (k : Small t g) : Small (s+t+1) (fun x => f x || g x) :=
  Run.binary h k (.step (.or (Set.subset_insert _ _ (Set.mem_insert _ _))
    (Set.mem_insert _ _)) (.output (Set.mem_insert _ _)))

/-- Both the conjunction and the disjunction reuse the same computed wires. -/
theorem xor (h : Small s f) (k : Small t g) : Small (s+t+4) (fun x => f x ^^ g x) := by
  have he : (fun x => f x ^^ g x) = (fun x => (f x || g x) && !(f x && g x)) := by
    funext x
    cases f x <;> cases g x <;> rfl
  rw [he]
  apply Run.binary h k
  have hf : f ∈ insert g (insert f (inputs V)) := Set.subset_insert _ _ (Set.mem_insert _ _)
  have hg : g ∈ insert g (insert f (inputs V)) := Set.mem_insert _ _
  refine .step (.or hf hg) (.step (.and (Set.subset_insert _ _ hf) (Set.subset_insert _ _ hg)) ?_)
  exact .step (.not (Set.mem_insert _ _)) (.step
    (.and (Set.subset_insert _ _ (Set.subset_insert _ _ (Set.mem_insert _ _))) (Set.mem_insert _ _))
    (.output (Set.mem_insert _ _)))

theorem restrict {f : Cube (U ⊕ V) → Bool} (h : Small s f) (u : Cube U) :
    Small s (fun v => f (Sum.elim u v)) := by
  apply h.subst (Sum.elim u)
  rintro (i | i)
  · exact const (u i)
  · exact var i

end Small

namespace Wiring
variable {A : Set (Cube (U ⊕ V) → Bool)} {B : Set (Cube V → Bool)}
  {p : Cube (U ⊕ V) → Bool}

private def Stable (p : Cube (U ⊕ V) → Bool) : Prop :=
  ∀ a b v, p (Sum.elim a v) = p (Sum.elim b v)

/-- Before the first use of a fixed input, every available wire is either
    independent of the prefix, or constant after restriction. The first gate
    to read such a constant can be replaced by an already available wire. -/
private theorem Gate.split (h : Gate A p) (u : Cube U)
    (ha : ∀ f ∈ A, Stable f ∨ ∃ b, ∀ x, f (Sum.elim u x) = b)
    (hc : ∀ b, (fun _ => b) ∈ B)
    (hm : ∀ f ∈ A, (fun x => f (Sum.elim u x)) ∈ B) :
    Stable p ∨ (fun x => p (Sum.elim u x)) ∈ B := by
  cases h with
  | @and f g hf hg =>
    rcases ha f hf with h | ⟨b, hb⟩
    · rcases ha g hg with k | ⟨b, hb⟩
      · exact .inl fun a b v => congrArg₂ (· && ·) (h a b v) (k a b v)
      · right
        cases b
        · simpa only [hb, Bool.and_false] using hc false
        · simpa only [hb, Bool.and_true] using hm f hf
    · right
      cases b
      · simpa only [hb, Bool.false_and] using hc false
      · simpa only [hb, Bool.true_and] using hm g hg
  | @or f g hf hg =>
    rcases ha f hf with h | ⟨b, hb⟩
    · rcases ha g hg with k | ⟨b, hb⟩
      · exact .inl fun a b v => congrArg₂ (· || ·) (h a b v) (k a b v)
      · right
        cases b
        · simpa only [hb, Bool.or_false] using hm f hf
        · simpa only [hb, Bool.or_true] using hc true
    · right
      cases b
      · simpa only [hb, Bool.false_or] using hm g hg
      · simpa only [hb, Bool.true_or] using hc true
  | @not f hf =>
    rcases ha f hf with h | ⟨b, hb⟩
    · exact .inl fun a b v => congrArg Bool.not (h a b v)
    · right
      simpa only [hb] using hc (!b)

private theorem Run.split (h : Run A s p) (u : Cube U)
    (ha : ∀ f ∈ A, Stable f ∨ ∃ b, ∀ x, f (Sum.elim u x) = b)
    (hc : ∀ b, (fun _ => b) ∈ B)
    (hm : ∀ f ∈ A, (fun x => f (Sum.elim u x)) ∈ B) :
    Stable p ∨ Run B (s-1) (fun x => p (Sum.elim u x)) := by
  induction h generalizing B with
  | output hf => exact .inr (.output (hm _ hf))
  | @step A s p g hg h ih =>
    rcases hg.split u ha hc hm with stable | saved
    · have hgate := hg.map (Sum.elim u) hm
      by_cases hs : s = 0
      · subst s
        cases h with
        | output hp =>
          rcases Set.mem_insert_iff.mp hp with rfl | hp
          · exact .inl stable
          · exact .inr (.output (hm _ hp))
      have ha' : ∀ f ∈ insert g A, Stable f ∨ ∃ b, ∀ x, f (Sum.elim u x) = b := by
        intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact .inl stable
        · exact ha f hf
      have hm' : ∀ f ∈ insert g A, (fun x => f (Sum.elim u x)) ∈
          insert (fun x => g (Sum.elim u x)) B := by
        intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact Set.mem_insert _ _
        · exact Set.subset_insert _ _ (hm f hf)
      rcases ih ha' (fun b => Set.subset_insert _ _ (hc b)) hm' with hp | hp
      · exact .inl hp
      · exact .inr ((Run.step hgate hp).mono (by omega))
    · right
      apply h.map (Sum.elim u)
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact saved
      · exact hm _ hf

end Wiring

/-- A slice using the full positive budget forces independence of the fixed inputs. -/
theorem Small.rigid {f : Cube (U ⊕ V) → Bool} (h : Small s f) (u : Cube U)
    (hnot : ¬ Small (s-1) (fun v => f (Sum.elim u v))) :
    ∀ a b v, f (Sum.elim a v) = f (Sum.elim b v) := by
  apply Or.resolve_right (Run.split h u ?_ ?_ ?_) hnot
  · intro a ha
    rcases Small.zero_cases (Run.output ha) with ⟨b, rfl⟩ | ⟨i | i, rfl⟩
    · exact .inl fun _ _ _ => rfl
    · exact .inr ⟨u i, fun _ => rfl⟩
    · exact .inl fun _ _ _ => rfl
  · exact fun b => Or.inl ⟨b, rfl⟩
  · intro a ha
    exact ((show Small 0 a from Run.output ha).restrict u).zero_cases

/-- OR with a fresh variable increases any positive exact size by one. -/
theorem fresh_or_exact (hf : Small s f) (hk : ¬ Small (s-1) f) :
    Small (s+1) (fun x : Cube (Unit ⊕ V) => x (.inl ()) || f (fun i => x (.inr i))) ∧
    ¬ Small s (fun x : Cube (Unit ⊕ V) => x (.inl ()) || f (fun i => x (.inr i))) := by
  constructor
  · have h := hf.subst (fun (x : Cube (Unit ⊕ V)) i => x (.inr i))
      (fun i => Small.var (V := Unit ⊕ V) (.inr i))
    simpa only [Nat.zero_add] using (Small.var (V := Unit ⊕ V) (.inl ())).or h
  · intro h
    have hr := h.rigid (fun _ => false) (by simpa only [Sum.elim_inl, Sum.elim_inr,
      Bool.false_or] using hk)
    apply hk
    have he : f = fun _ => true := by
      funext v
      simpa only [Sum.elim_inl, Sum.elim_inr, Bool.false_or, Bool.true_or] using
        hr (fun _ => false) (fun _ => true) v
    rw [he]
    exact (Small.const true).mono (Nat.zero_le _)

private def uncons {n : ℕ} (x : Cube (Fin (n+1) ⊕ V)) : Cube (Unit ⊕ Fin n ⊕ V) :=
  Sum.elim (fun _ => x (.inl 0)) (Sum.elim (fun i => x (.inl i.succ)) (fun i => x (.inr i)))

private def cons {n : ℕ} (x : Cube (Unit ⊕ Fin n ⊕ V)) : Cube (Fin (n+1) ⊕ V) :=
  Sum.elim (Fin.cons (x (.inl ())) (fun i => x (.inr (.inl i)))) (fun i => x (.inr (.inr i)))

private theorem cons_uncons {n : ℕ} (x : Cube (Unit ⊕ Fin n ⊕ V)) :
    uncons (cons x) = x := by
  funext i
  rcases i with (⟨⟩ | (i | i)) <;> rfl

/-- Spend exactly the gap to a larger budget using fresh coordinates. -/
theorem pad_exact {k n : ℕ} (hf : Small k f) (hk : ¬ Small (k-1) f) (hks : k ≤ s)
    (hn : s-k ≤ n) :
    ∃ g : Cube (Fin n ⊕ V) → Bool, Small s g ∧ ¬ Small (s-1) g ∧
      ∀ x, g (Sum.elim (fun _ => false) x) = f x := by
  induction s, hks using Nat.le_induction generalizing n with
  | base =>
    have h := hf.subst (fun (x : Cube (Fin n ⊕ V)) i => x (.inr i))
      (fun i => Small.var (V := Fin n ⊕ V) (.inr i))
    exact ⟨_, h, fun h' => hk (h'.restrict (fun _ => false)), fun _ => rfl⟩
  | succ s hs ih =>
    obtain _ | n := n
    · omega
    obtain ⟨g, hg, hsmall, heq⟩ := ih (n := n) (by omega)
    obtain ⟨hh, hnot⟩ := fresh_or_exact hg hsmall
    refine ⟨_, hh.subst (uncons (V := V) (n := n)) ?_, ?_, ?_⟩
    · rintro (⟨⟩ | (i | i))
      · exact Small.var (V := Fin (n+1) ⊕ V) (.inl 0)
      · exact Small.var (V := Fin (n+1) ⊕ V) (.inl i.succ)
      · exact Small.var (V := Fin (n+1) ⊕ V) (.inr i)
    · intro h
      apply hnot
      have h' := h.subst (cons (V := V) (n := n)) (by
        rintro (i | i)
        · cases i using Fin.cases with
          | zero => exact Small.var (V := Unit ⊕ Fin n ⊕ V) (.inl ())
          | succ i => exact Small.var (V := Unit ⊕ Fin n ⊕ V) (.inr (.inl i))
        · exact Small.var (V := Unit ⊕ Fin n ⊕ V) (.inr (.inr i)))
      simpa only [cons_uncons, Nat.add_sub_cancel] using h'
    · intro x
      change (false || g _) = f x
      rw [Bool.false_or]
      convert heq x using 2
      funext i
      cases i <;> rfl

/-- A uniform description bound for a circuit with `n` inputs and `s` gates. -/
def circuitBits (n s : ℕ) := (s+1)*(2*(n+s+2)+2)

namespace Wiring
variable {X : Type}

/-- All possible next gates, plus a stop choice. -/
private def choices (a : Family X) : Family X :=
  insert (fun _ => false) (((a ×ˢ a).image (fun p x => p.1 x && p.2 x) ∪
    (a ×ˢ a).image (fun p x => p.1 x || p.2 x)) ∪ a.image (fun f x => !(f x)))

private theorem Gate.mem_choices {A : Set (X → Bool)} {a : Family X} {g : X → Bool}
    (h : Gate A g) (ha : ∀ f ∈ A, f ∈ a) : g ∈ choices a := by
  apply mem_insert_of_mem
  cases h with
  | @and f g hf hg =>
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨(f, g), mem_product.mpr ⟨ha f hf, ha g hg⟩, rfl⟩))
  | @or f g hf hg =>
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(f, g), mem_product.mpr ⟨ha f hf, ha g hg⟩, rfl⟩))
  | @not f hf => exact mem_union_right _ (mem_image.mpr ⟨f, ha f hf, rfl⟩)

private theorem card_choices (a : Family X) {N : ℕ} (ha : a.card ≤ N) :
    (choices a).card ≤ 2^(2*N+2) := by
  have h : a.card ≤ 2^N := ha.trans Nat.lt_two_pow_self.le
  have hp : (a ×ˢ a).card ≤ 2^N * 2^N := by
    rw [card_product]
    exact Nat.mul_le_mul h h
  unfold choices
  refine (card_insert_le _ _).trans ?_
  refine le_trans (b := 2^N * 2^N + 2^N * 2^N + 2^N + 1)
    (Nat.add_le_add ?_ (Nat.le_refl 1)) ?_
  · exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hp) (card_image_le.trans hp)))
      (card_image_le.trans h))
  · rw [two_mul, pow_add, pow_add]
    have h₁ : 1 ≤ 2^N := Nat.one_le_pow _ _ (by decide)
    have h₂ : 2^N ≤ 2^N * 2^N := Nat.le_mul_of_pos_right _ h₁
    omega

private theorem cover (s N : ℕ) (A : Set (X → Bool)) (a : Family X)
    (ha : ∀ f ∈ A, f ∈ a) (hn : a.card + s ≤ N) :
    ∃ b : Family X, (∀ f, Run A s f → f ∈ b) ∧ b.card ≤ 2^((s+1)*(2*N+2)) := by
  induction s generalizing A a with
  | zero =>
    refine ⟨a, ?_, ?_⟩
    · intro f h
      cases h with | output h => exact ha _ h
    · exact hn.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ s ih =>
    have step (g : X → Bool) := ih (insert g A) (insert g a) (by
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (ha _ hf)) (by have := card_insert_le g a; omega)
    let b := fun g => (step g).choose
    refine ⟨(choices a).biUnion b, ?_, ?_⟩
    · intro f h
      apply mem_biUnion.mpr
      cases h with
      | output hf =>
        exact ⟨fun _ => false, mem_insert_self _ _,
          (step _).choose_spec.1 _ (.output (Set.subset_insert _ _ hf))⟩
      | step hg h => exact ⟨_, hg.mem_choices ha, (step _).choose_spec.1 _ h⟩
    · refine (card_biUnion_le_card_mul _ b _ (fun g _ => (step g).choose_spec.2)).trans ?_
      rw [Nat.succ_mul (s+1), Nat.add_comm ((s+1)*(2*N+2)) (2*N+2), pow_add]
      exact Nat.mul_le_mul (card_choices a (N := N) (by omega)) (Nat.le_refl _)

end Wiring

def circuits (V : Type) [Fintype V] (s : ℕ) : Family (Cube V) :=
  univ.filter (Small s)

@[simp] theorem mem_circuits [Fintype V] : f ∈ circuits V s ↔ Small s f := by
  simp only [circuits, mem_filter, mem_univ, true_and]

theorem circuits_nonempty (V : Type) [Fintype V] (s : ℕ) : (circuits V s).Nonempty :=
  ⟨_, mem_circuits.mpr ((Small.const false).mono (Nat.zero_le _))⟩

theorem card_circuits_le (V : Type) [Fintype V] (s : ℕ) :
    (circuits V s).card ≤ 2 ^ circuitBits (Fintype.card V) s := by
  let a : Family (Cube V) := (univ : Finset Bool).image (fun b _ => b) ∪
    (univ : Finset V).image (fun i x => x i)
  have ha : ∀ f ∈ inputs V, f ∈ a := by
    intro f hf
    rcases Small.zero_cases (Run.output hf) with ⟨b, rfl⟩ | ⟨i, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ b))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have hn : a.card + s ≤ Fintype.card V + s + 2 := by
    have h : a.card ≤ (univ : Finset Bool).card + (univ : Finset V).card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rw [card_univ, card_univ, Fintype.card_bool] at h
    omega
  obtain ⟨b, hb, hc⟩ := cover s _ _ a ha hn
  exact (card_le_card (fun f hf => hb f (mem_circuits.mp hf))).trans hc

theorem exists_hard {q s : ℕ} (hp : circuitBits q s < 2^q) :
    ∃ f : Bits q → Bool, ¬ Small s f := by
  by_contra h
  have hall : circuits (Fin q) s = univ := eq_univ_of_forall fun f =>
    mem_circuits.mpr (by_contra fun hf => h ⟨f, hf⟩)
  have hc := card_circuits_le (Fin q) s
  rw [hall, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hc
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hp).not_ge hc

end
end Noise
