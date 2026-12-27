module

public import FormulaComposition.SelectorFamily
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {k u b : ℕ} {R : Tables k (Bits u)} {δ L : ℝ}

abbrev Order (k : ℕ) := Fin 3 → Fin k
abbrev Wire (b u : ℕ) := Fin b ⊕ Coord 3 u

def assignment (y : Bits b) (x : Input 3 u) : Wire b u → Bool := Sum.elim y (flatten x)

/-- Every unordered triple occurs in some order on a valid selector.
No restriction on the encoding length, multiplicity or unused bit strings. -/
def Covers (V : Set (Bits b)) (D : Bits b → Order k) :=
  ∀ J : Finset (Fin k), J.card = 3 → ∃ y ∈ V, ∃ a : Blocks.Group 3 k,
    D y = a ∧ univ.image a = J

/-- One formula on the selector and the three shared input rows. The
quantifiers over representations are inside the random-table event. -/
def HyperEasy (R : Tables k (Bits u)) (L : ℝ) :=
  ∃ (b : ℕ) (V : Set (Bits b)) (D : Bits b → Order k), Covers V D ∧
    ∃ f : RawFormula (Wire b u), (f.leaves : ℝ) ≤ L ∧ ∀ y ∈ V, ∀ x : Input 3 u,
      f.eval (assignment y x) = xorValue (R ∘ D y) x

private def rename {α β : Type} (σ : α → β) : RawFormula α → RawFormula β
  | .const c => .const c
  | .var i => .var (σ i)
  | .not f => .not (rename σ f)
  | .and f g => .and (rename σ f) (rename σ g)
  | .or f g => .or (rename σ f) (rename σ g)

private theorem rename_size {α β : Type} (σ : α → β) (f : RawFormula α) :
    (rename σ f).leaves = f.leaves := by
  induction f <;> simp_all [rename,RawFormula.leaves]

private theorem rename_eval {α β : Type} (σ : α → β) (f : RawFormula α) (x : β → Bool) :
    (rename σ f).eval x = f.eval (x ∘ σ) := by
  induction f <;> simp_all [rename,RawFormula.eval]

/-- The first dummy input block stores *all* Boolean functions on the
finite set of ordered triples. Which column a selector bit uses is part
of the charged leaf label, not an uncounted routing choice. -/
def grid (c : (Order k → Bool) ↪ Fin u) : Routing (Order k) k 4 u := fun a x =>
  Fin.cases (fun j => if h : ∃ g, c g = j then h.choose a else false) (x ∘ a)

private def label (c : (Order k → Bool) ↪ Fin u) (w : Order k → Bits b) : Wire b u → Coord 4 u
  | .inl i => (0,c (fun a => w a i))
  | .inr (j,l) => (j.succ,l)

private theorem grid_eval (c : (Order k → Bool) ↪ Fin u) (w : Order k → Bits b)
    (a : Order k) (x : Input k u) : flatten (grid c a x) ∘ label c w = assignment (w a) (x ∘ a) := by
  funext i; cases i with
  | inl i =>
    have h : ∃ g, c g = c (fun a => w a i) := ⟨_,rfl⟩
    simp only [comp_apply,label,flatten,grid,Fin.cases_zero,dite_eq_left h,c.injective h.choose_spec]
    rfl
  | inr p => cases p; rfl

theorem hyper_faces (hk : 3 ≤ k) (c : (Order k → Bool) ↪ Fin u)
    (he : HyperEasy R L) (hd : 0 ≤ δ) :
    ∃ t : Tree 4 u, (t.leaves : ℝ) ≤ L ∧ Faces R δ (route (grid c) (sub t)) := by
  obtain ⟨b,V,D,hc,f,hl,hf⟩ := he
  have hw (a : Order k) : ∃ y : Bits b, (∃ y ∈ V, D y = a) → y ∈ V ∧ D y = a := by
    by_cases h : ∃ y ∈ V, D y = a
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨fun _ => false,fun h' => (h h').elim⟩
  choose w hw using hw
  refine ⟨(rename (label c w) f).toNNF,by rwa [RawFormula.leaves_toNNF,rename_size],?_⟩
  intro I hi
  obtain ⟨J,hij,_,hj⟩ := exists_subsuperset_card_eq (subset_univ I) hi (by simpa using hk)
  obtain ⟨y,hy,a,ha,hJ⟩ := hc J hj
  obtain ⟨hv,heq⟩ := hw a ⟨y,hy,ha⟩
  refine ⟨a,id,fun x => xor false (xorValue (R ∘ a) (x ∘ a)),?_,?_⟩
  · intro i hi' x
    have hm := hij hi'
    rw [← hJ] at hm
    obtain ⟨l,_,rfl⟩ := mem_image.mp hm
    obtain ⟨_,b',hb⟩ := live_xor (R ∘ a) false l (x ∘ a)
    refine ⟨fun _ => rfl,b',fun z => ?_⟩
    have hi'' : update x (a l) z ∘ a = update (x ∘ a) l z := by
      funext j
      by_cases hj' : j = l
      · subst j; simp
      · simp [update_of_ne hj',update_of_ne (a.injective.ne hj')]
    simp only [hi'']; exact hb z
  · simpa [route,sub,RawFormula.eval_toNNF,rename_eval,grid_eval,hf _ hv,heq,prob,expUnif] using hd

end
end FormulaComposition.Selector

#print axioms FormulaComposition.Selector.hyper_faces
