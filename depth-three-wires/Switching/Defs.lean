import Mathlib

/-!
# Switching whole letters: definitions

* A *restriction* of a set `ι` of positions over an alphabet `α` is a map `ρ : ι → Option α`;
  `ρ p = none` means that position `p` is live.
* An *equality term* is a list of conditions `(p, a)` ("the letter at `p` is `a`"); a DNF is a
  list of terms.
* A *letter tree* `LTree ι α` is a decision tree whose nodes query one position and branch
  `|α|` ways.
* `CT F ρ` is the canonical tree of the DNF `F` under the restriction `ρ`.
-/

namespace DepthThree
namespace Switching

open Classical

variable {ι α : Type}

/-- An equality term: a conjunction of conditions "letter at position `x.1` equals `x.2`". -/
abbrev Term (ι α : Type) := List (ι × α)

/-- A disjunction of equality terms. -/
abbrev DNF (ι α : Type) := List (Term ι α)

/-- Fill the fixed positions of `ρ` into a word. -/
def fill (ρ : ι → Option α) (w : ι → α) : ι → α := fun p => (ρ p).getD (w p)

/-- The term holds at the word `v`. -/
def Term.holds (t : Term ι α) (v : ι → α) : Prop := ∀ x ∈ t, v x.1 = x.2

/-- The DNF holds at the word `v`. -/
def DNF.holds (F : DNF ι α) (v : ι → α) : Prop := ∃ t ∈ F, Term.holds t v

/-- The term is falsified by the letters fixed by `ρ`. -/
def Term.fals (t : Term ι α) (ρ : ι → Option α) : Prop :=
  ∃ x ∈ t, ∃ b, ρ x.1 = some b ∧ b ≠ x.2

/-- Number of live positions of a restriction. -/
noncomputable def liveCount [Fintype ι] (ρ : ι → Option α) : ℕ :=
  (Finset.univ.filter (fun p => ρ p = none)).card

/-- Letter trees. -/
inductive LTree (ι α : Type) : Type
  | leaf (b : Bool) : LTree ι α
  | node (p : ι) (ch : α → LTree ι α) : LTree ι α

namespace LTree

/-- The value computed by a letter tree. -/
def eval : LTree ι α → (ι → α) → Bool
  | leaf b, _ => b
  | node p ch, w => (ch (w p)).eval w

/-- Depth: the largest number of queries on a path. -/
def depth [Fintype α] : LTree ι α → ℕ
  | leaf _ => 0
  | node _ ch => 1 + Finset.univ.sup (fun a => (ch a).depth)

end LTree

/-- Overwrite `ρ` on the positions in `ps` by the letters of `g`. -/
noncomputable def ovr (ρ : ι → Option α) (ps : List ι) (g : ι → α) : ι → Option α :=
  fun p => if p ∈ ps then some (g p) else ρ p

/-- Fix the positions listed in `l` to the letters listed with them. -/
noncomputable def setL (ρ : ι → Option α) : List (ι × α) → ι → Option α
  | [] => ρ
  | x :: l => Function.update (setL ρ l) x.1 (some x.2)

/-- Make the positions in `ps` live. -/
noncomputable def clearL (ρ : ι → Option α) (ps : List ι) : ι → Option α :=
  fun p => if p ∈ ps then none else ρ p

/-- Query the positions `ps` one after the other, then continue with `k`. -/
noncomputable def ask : List ι → (ι → Option α) → ((ι → Option α) → LTree ι α) → LTree ι α
  | [], ρ, k => k ρ
  | p :: ps, ρ, k => LTree.node p (fun a => ask ps (Function.update ρ p (some a)) k)

/-- The live conditions of a term. -/
noncomputable def liveConds (t : Term ι α) (ρ : ι → Option α) : List (ι × α) :=
  t.filter (fun x => ρ x.1 = none)

/-- The canonical tree of a DNF under a restriction: find the first term that is not falsified;
if there is none output `false`; otherwise query all its live positions in order; if the
answers satisfy the term output `true`, else continue with the later terms. -/
noncomputable def CT : DNF ι α → (ι → Option α) → LTree ι α
  | [], _ => LTree.leaf false
  | t :: F, ρ =>
    if Term.fals t ρ then CT F ρ
    else ask ((liveConds t ρ).map Prod.fst) ρ
      (fun ρ₂ => if Term.fals t ρ₂ then CT F ρ₂ else LTree.leaf true)

/-! ### Basic lemmas -/

theorem ovr_of_mem {ρ : ι → Option α} {ps : List ι} {g : ι → α} {p : ι} (h : p ∈ ps) :
    ovr ρ ps g p = some (g p) := by simp [ovr, h]

theorem ovr_of_not_mem {ρ : ι → Option α} {ps : List ι} {g : ι → α} {p : ι} (h : p ∉ ps) :
    ovr ρ ps g p = ρ p := by simp [ovr, h]

theorem setL_of_not_mem (ρ : ι → Option α) (l : List (ι × α)) (p : ι)
    (h : p ∉ l.map Prod.fst) : setL ρ l p = ρ p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [setL]
    rw [Function.update_of_ne h.1]
    exact ih h.2

theorem setL_of_mem (ρ : ι → Option α) (l : List (ι × α)) (hl : (l.map Prod.fst).Nodup)
    (x : ι × α) (h : x ∈ l) : setL ρ l x.1 = some x.2 := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    simp only [setL]
    rcases List.mem_cons.1 h with rfl | h'
    · simp
    · have hne : x.1 ≠ y.1 := fun e => hl.1 (e ▸ List.mem_map_of_mem h')
      rw [Function.update_of_ne hne]
      exact ih hl.2 h'

theorem setL_map (ρ : ι → Option α) (l : List (ι × α)) (g : ι → α) :
    setL ρ (l.map (fun x => (x.1, g x.1))) = ovr ρ (l.map Prod.fst) g := by
  induction l with
  | nil => funext p; simp [setL, ovr]
  | cons x l ih =>
    funext p
    simp only [List.map_cons, setL, ih]
    by_cases hp : p = x.1
    · subst hp; simp [ovr]
    · rw [Function.update_of_ne hp]
      simp [ovr, hp]

theorem fill_ovr (ρ : ι → Option α) (ps : List ι) (w : ι → α)
    (hps : ∀ p ∈ ps, ρ p = none) : fill (ovr ρ ps w) w = fill ρ w := by
  funext p
  by_cases h : p ∈ ps
  · simp [fill, ovr_of_mem h, hps p h]
  · simp [fill, ovr_of_not_mem h]

theorem liveConds_live (t : Term ι α) (ρ : ι → Option α) :
    ∀ p ∈ (liveConds t ρ).map Prod.fst, ρ p = none := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  simpa using (List.mem_filter.1 hx).2

theorem ask_eval (ps : List ι) (ρ : ι → Option α) (k : (ι → Option α) → LTree ι α)
    (w : ι → α) : (ask ps ρ k).eval w = (k (ovr ρ ps w)).eval w := by
  induction ps generalizing ρ with
  | nil =>
    have : ovr ρ [] w = ρ := by funext p; simp [ovr]
    simp [ask, this]
  | cons p ps ih =>
    simp only [ask, LTree.eval]
    rw [ih]
    congr 2
    funext q
    by_cases hq : q ∈ ps
    · simp [ovr, hq]
    · by_cases hqp : q = p
      · subst hqp; simp [ovr, hq]
      · simp [ovr, hq, hqp]

section depth
variable [Fintype α]

theorem LTree.depth_node (p : ι) (ch : α → LTree ι α) :
    (LTree.node p ch).depth = 1 + Finset.univ.sup (fun a => (ch a).depth) := rfl

theorem LTree.depth_child_lt (p : ι) (ch : α → LTree ι α) (a : α) :
    (ch a).depth < (LTree.node p ch).depth := by
  rw [LTree.depth_node]
  have : (ch a).depth ≤ Finset.univ.sup (fun a => (ch a).depth) :=
    Finset.le_sup (f := fun a => (ch a).depth) (Finset.mem_univ a)
  omega

theorem LTree.exists_child [Nonempty α] (p : ι) (ch : α → LTree ι α) :
    ∃ a, (LTree.node p ch).depth = 1 + (ch a).depth := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
    (fun a => (ch a).depth)
  exact ⟨a, by rw [LTree.depth_node, ha]⟩

/-- A deep `ask` has answers after which the continuation is still deep. -/
theorem ask_depth [Nonempty α] (ps : List ι) (hps : ps.Nodup) (ρ : ι → Option α)
    (k : (ι → Option α) → LTree ι α) :
    ∃ g : ι → α, (ask ps ρ k).depth = ps.length + (k (ovr ρ ps g)).depth := by
  induction ps generalizing ρ with
  | nil =>
    have : ∀ g : ι → α, ovr ρ [] g = ρ := fun g => by funext p; simp [ovr]
    exact ⟨fun _ => Classical.arbitrary α, by simp [ask, this]⟩
  | cons p ps ih =>
    simp only [List.nodup_cons] at hps
    obtain ⟨a, ha⟩ := LTree.exists_child p (fun a => ask ps (Function.update ρ p (some a)) k)
    obtain ⟨g, hg⟩ := ih hps.2 (Function.update ρ p (some a))
    refine ⟨Function.update g p a, ?_⟩
    have e : ovr ρ (p :: ps) (Function.update g p a)
        = ovr (Function.update ρ p (some a)) ps g := by
      funext q
      by_cases hq : q ∈ ps
      · have hqp : q ≠ p := fun e => hps.1 (e ▸ hq)
        simp [ovr, hq, hqp]
      · by_cases hqp : q = p
        · subst hqp; simp [ovr, hq]
        · simp [ovr, hq, hqp]
    simp only [ask]
    rw [ha, hg, e, List.length_cons]
    omega

theorem ask_depth_le (ps : List ι) (ρ : ι → Option α)
    (k : (ι → Option α) → LTree ι α) (N : ℕ) (hk : ∀ ρ₂, (k ρ₂).depth ≤ N) :
    (ask ps ρ k).depth ≤ ps.length + N := by
  induction ps generalizing ρ with
  | nil => simpa [ask] using hk ρ
  | cons p ps ih =>
    simp only [ask, LTree.depth_node, List.length_cons]
    have : Finset.univ.sup (fun a => (ask ps (Function.update ρ p (some a)) k).depth)
        ≤ ps.length + N := Finset.sup_le (fun a _ => ih _)
    omega

end depth

/-! ### Terms and restrictions -/

theorem Term.fals_mono {t : Term ι α} {ρ ρ' : ι → Option α}
    (h : ∀ p a, ρ p = some a → ρ' p = some a) (hf : Term.fals t ρ) : Term.fals t ρ' := by
  obtain ⟨x, hx, b, hb, hne⟩ := hf
  exact ⟨x, hx, b, h _ _ hb, hne⟩

theorem Term.not_holds_of_fals {t : Term ι α} {ρ : ι → Option α} (hf : Term.fals t ρ)
    (w : ι → α) : ¬ Term.holds t (fill ρ w) := by
  obtain ⟨x, hx, b, hb, hne⟩ := hf
  intro h
  have := h x hx
  simp only [fill, hb, Option.getD_some] at this
  exact hne this

/-- The canonical tree computes the restricted DNF. -/
theorem CT_eval (F : DNF ι α) (ρ : ι → Option α) (w : ι → α) :
    (CT F ρ).eval w = true ↔ DNF.holds F (fill ρ w) := by
  induction F generalizing ρ with
  | nil => simp [CT, LTree.eval, DNF.holds]
  | cons t F ih =>
    have hcons : ∀ v, DNF.holds (t :: F) v ↔ Term.holds t v ∨ DNF.holds F v := by
      intro v; simp [DNF.holds]
    rw [hcons]
    by_cases hf : Term.fals t ρ
    · simp only [CT, hf, ↓reduceIte]
      rw [ih]
      exact ⟨Or.inr, fun h => h.resolve_left (Term.not_holds_of_fals hf w)⟩
    · simp only [CT, hf, ↓reduceIte]
      rw [ask_eval]
      set ρ₂ := ovr ρ ((liveConds t ρ).map Prod.fst) w with hρ₂
      have hfill : fill ρ₂ w = fill ρ w := fill_ovr _ _ _ (liveConds_live t ρ)
      by_cases hf2 : Term.fals t ρ₂
      · simp only [hf2, ↓reduceIte]
        rw [ih, hfill]
        have := Term.not_holds_of_fals hf2 w
        rw [hfill] at this
        exact ⟨Or.inr, fun h => h.resolve_left this⟩
      · simp only [hf2, ↓reduceIte]
        simp only [LTree.eval, true_iff]
        left
        intro x hx
        by_cases hl : ρ x.1 = none
        · simp [fill, hl]
          have hm : x.1 ∈ (liveConds t ρ).map Prod.fst :=
            List.mem_map_of_mem (List.mem_filter.2 ⟨hx, by simpa using hl⟩)
          by_contra hne
          exact hf2 ⟨x, hx, w x.1, by rw [hρ₂, ovr_of_mem hm], hne⟩
        · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hl
          simp only [fill, hb, Option.getD_some]
          by_contra hne
          exact hf ⟨x, hx, b, hb, hne⟩

end Switching
end DepthThree
