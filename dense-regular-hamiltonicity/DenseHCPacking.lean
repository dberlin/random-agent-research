module

public import DenseHCObserve

@[expose] public section

namespace DenseHC.Factor.Profile
open Finset
open scoped Classical

variable {V I : Type} {r L : ℕ} {G : DGraph V} {p : Labels V I}

abbrev Pattern (I : Type) := (I × I) × (I × I)

def pattern (p : Labels V I) (i j : V) : Pattern I :=
  ((p.row i,p.col i),(p.row j,p.col j))

def touches (e : V × V) (x : V) := e.1 = x ∨ e.2 = x

def used (s : Fin r → Option (V × V)) (x : V) := ∃ t e, s t = some e ∧ touches e x

structure Packing (E : V × V → Prop) (s : Fin r → Option (V × V)) : Prop where
  selected : ∀ t e, s t = some e → E e
  disjoint : ∀ t u e f x, s t = some e → s u = some f → touches e x → touches f x → t = u
  saturated : ∀ e, E e → ¬ used s e.1 → ¬ used s e.2 → ∀ t, ∃ f, s t = some f

theorem packing_zero (E : V × V → Prop) : Packing E (fun _ : Fin 0 => none) :=
  ⟨fun t => Fin.elim0 t,fun t => Fin.elim0 t,fun _ _ _ _ t => Fin.elim0 t⟩

def remaining (E : V × V → Prop) (s : Fin r → Option (V × V)) (e : V × V) :=
  E e ∧ ¬ used s e.1 ∧ ¬ used s e.2

def First {A : Type} (P : A → Prop) (o : Option A) :=
  (∀ a, o = some a → P a) ∧ (∀ a, P a → ∃ b, o = some b)

theorem Packing.step {E : V × V → Prop} {s : Fin r → Option (V × V)} {o : Option (V × V)}
    (h : Packing E s) (first : First (remaining E s) o) : Packing E (Fin.cons o s) := by
  have incl : ∀ x, used s x → used (Fin.cons o s) x := by
    rintro x ⟨t,e,he,ht⟩
    exact ⟨t.succ,e,by simpa using he,ht⟩
  have free : ∀ e, o = some e → ∀ x, touches e x → ¬ used s x := by
    intro e he x hx
    rcases hx with rfl|rfl
    · exact (first.1 e he).2.1
    · exact (first.1 e he).2.2
  constructor
  · intro t
    induction t using Fin.cases with
    | zero => intro e eq; exact (first.1 _ (by simpa using eq)).1
    | succ t => intro e eq; exact h.selected t _ (by simpa using eq)
  · intro t u e f x
    induction t using Fin.cases <;> induction u using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact fun _ _ _ _ => trivial
    · intro he hf te tf
      exact (free e he x te ⟨_,f,hf,tf⟩).elim
    · intro he hf te tf
      exact (free f hf x tf ⟨_,e,he,te⟩).elim
    · intro he hf te tf
      exact congrArg Fin.succ (h.disjoint _ _ e f x he hf te tf)
  · intro e he a b t
    have ha : ¬ used s e.1 := fun hx => a (incl _ hx)
    have hb : ¬ used s e.2 := fun hx => b (incl _ hx)
    induction t using Fin.cases with
    | zero => simpa using first.2 e ⟨he,ha,hb⟩
    | succ t => simpa using h.saturated e he ha hb t

abbrev Slots (I : Type) (L : ℕ) := Pattern I × Fin (2 * L + 1) × Bool

noncomputable def name (s : Pattern I → Fin (2 * L + 1) → Option (V × V))
    (b : Slots I L) (x : V) := ∃ e, s b.1 b.2.1 = some e ∧ (if b.2.2 then e.1 else e.2) = x

variable [Fintype V]

/-- A surviving ordinary edge implies a full matching in its four-label
pattern. This forces both endpoint cells to be large, so no separate rare-cell
scan is needed. -/
theorem packed_of_matching (s : Pattern I → Fin (2 * L + 1) → Option (V × V))
    (h : ∀ t, Packing (fun e => G e.1 e.2 ∧ pattern p e.1 e.2 = t) (s t)) :
    Packed G p (name s) L := by
  constructor
  · rintro t i j ⟨e,he,ei⟩ ⟨f,hf,fj⟩
    have eq := Option.some.inj (he.symm.trans hf)
    subst f
    exact ei.symm.trans fj
  · intro i j he hi hj
    let t := pattern p i j
    have free : ∀ x, ¬ Special (name s) x → ¬ used (s t) x := by
      rintro x no ⟨a,e,eq,first|last⟩
      · exact no ⟨(t,a,true),e,eq,first⟩
      · exact no ⟨(t,a,false),e,eq,last⟩
    have full := (h t).saturated (i,j) ⟨he,rfl⟩ (free _ hi) (free _ hj)
    choose f hf using full
    have edge : ∀ a, G (f a).1 (f a).2 ∧ pattern p (f a).1 (f a).2 = t :=
      fun a => (h t).selected a _ (hf a)
    have large : ∀ x (g : Fin (2*L+1) → V), (∀ a, touches (f a) (g a)) →
        (∀ a, p.row (g a) = p.row x ∧ p.col (g a) = p.col x) → 2 * L < (cell p x).card := by
      intro x g hit same
      let u : Fin (2*L+1) → cell p x := fun a => ⟨g a,mem_filter.mpr ⟨mem_univ _,same a⟩⟩
      have inj : Function.Injective u := by
        intro a b eq
        have e : g a = g b := congrArg Subtype.val eq
        exact (h t).disjoint a b _ _ _ (hf a) (hf b) (hit a) (e.symm ▸ hit b)
      have le := Fintype.card_le_of_injective u inj
      rw [Fintype.card_fin,Fintype.card_coe] at le
      omega
    intro B small
    have avail : ∃ a, (f a).1 ∉ B ∧ (f a).2 ∉ B := by
      by_contra hn
      have ex : ∀ a, ∃ x : B, touches (f a) x := by
        intro a
        by_cases inB : (f a).1 ∈ B
        · exact ⟨⟨_,inB⟩,Or.inl rfl⟩
        · have last : (f a).2 ∈ B := Classical.byContradiction fun h' => hn ⟨a,inB,h'⟩
          exact ⟨⟨_,last⟩,Or.inr rfl⟩
      choose g hit using ex
      have inj : Function.Injective g := fun a b eq =>
        (h t).disjoint a b _ _ _ (hf a) (hf b) (hit a) (eq.symm ▸ hit b)
      have card := Fintype.card_le_of_injective g inj
      simp only [Fintype.card_fin,Fintype.card_coe] at card
      omega
    obtain ⟨a,aa,bb⟩ := avail
    have same : ∀ b, (p.row (f b).1 = p.row i ∧ p.col (f b).1 = p.col i) ∧
        (p.row (f b).2 = p.row j ∧ p.col (f b).2 = p.col j) := by
      intro b
      simpa only [pattern,t,Prod.mk.injEq] using (edge b).2
    exact ⟨_,_,(edge a).1,aa,bb,(same a).1.1,(same a).2.2,
      large _ (fun b => (f b).1) (fun _ => Or.inl rfl)
        (fun b => ⟨(same b).1.1.trans (same a).1.1.symm,(same b).1.2.trans (same a).1.2.symm⟩),
      large _ (fun b => (f b).2) (fun _ => Or.inr rfl)
        (fun b => ⟨(same b).2.1.trans (same a).2.1.symm,(same b).2.2.trans (same a).2.2.symm⟩)⟩

end DenseHC.Factor.Profile
