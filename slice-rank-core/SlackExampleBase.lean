module

public import FourPattern
public import TwoListGuardBase
public import MonomialCover

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackExample
open Classical Finset FullPair Joint.TwoList Rectangular

/-- The second alphabet is relabelled by the matching. The first two
summands give the opposite primary classes, the next two the marker classes. -/
abbrev Plain (t : ℕ) := Fin t ⊕ Fin t ⊕ Fin t ⊕ Fin t
abbrev Letter (t k : ℕ) := Plain t ⊕ Fin t ⊕ Fin k
abbrev Batch (t k : ℕ) := Fin t × Fin k
abbrev Tail (t k : ℕ) := Option (Batch t k)
abbrev Primary (t k : ℕ) := Fin t × Fin t × Batch t k
abbrev Label (t k : ℕ) := Letter t k ⊕ Tail t k ⊕ Primary t k
abbrev Index (J : Type) (t k : ℕ) := J × Label t k
abbrev Grid (J : Type) (t k : ℕ) := axes (Index J t k) (Letter t k) (Letter t k) (Tail t k)
abbrev Cell (J : Type) (t k : ℕ) := ∀ i, Grid J t k i

instance gridFinite {J : Type} [Fintype J] {t k : ℕ} : ∀ i, Fintype (Grid J t k i)
  | (false,false) => inferInstanceAs (Fintype (Index J t k))
  | (false,true) => inferInstanceAs (Fintype (Letter t k))
  | (true,false) => inferInstanceAs (Fintype (Letter t k))
  | (true,true) => inferInstanceAs (Fintype (Tail t k))

variable {J F : Type} [Field F] {t k : ℕ}

abbrev px (a : Fin t) : Plain t := .inl a
abbrev py (a : Fin t) : Plain t := .inr (.inl a)
abbrev mx (a : Fin t) : Plain t := .inr (.inr (.inl a))
abbrev my (a : Fin t) : Plain t := .inr (.inr (.inr a))
abbrev plain (a : Plain t) : Letter t k := .inl a
abbrev core (a : Fin t) : Letter t k := .inr (.inl a)
abbrev aux (a : Fin k) : Letter t k := .inr (.inr a)

abbrev cx := single fst out (by decide)
abbrev cy := single snd out (by decide)
abbrev co := single out fst (by decide)
abbrev cxy : Cut Axis := ⟨{fst,snd},⟨fst,by decide⟩,out,by decide⟩
abbrev cxz : Cut Axis := ⟨{fst,last},⟨fst,by decide⟩,out,by decide⟩
abbrev cyz : Cut Axis := ⟨{snd,last},⟨snd,by decide⟩,out,by decide⟩

def family (output : Bool) : Set (Pattern Axis) := {p | p = cx.pat ∨ p = cy.pat ∨
  p = cxy.pat ∨ p = cxz.pat ∨ p = cyz.pat ∨ (output = true ∧ p = co.pat)}

theorem allowed (b : Bool) : (family b).Nonempty := ⟨_,Or.inl rfl⟩

/-- Use a separate marker row for each tail letter. Thus the star diagonal
is already exposed, and an extension must restore even a deleted marker row. -/
structure Markers (t k : ℕ) where
  atZ : Tail t k ↪ Fin t × Fin t

theorem markers_exist (h : k+2 ≤ t) : Nonempty (Markers t k) := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Tail t k) ≤ Fintype.card (Fin t × Fin t) by
      simp only [Tail,Batch,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
      nlinarith)
  exact ⟨⟨u⟩⟩

def d {A : Type} (a b : A) : F := if a = b then 1 else 0

def dot (a b : Letter t k) (z : Tail t k) (x : Cell J t k) : F :=
  d (x fst) a * d (x snd) b * d (x last) z

def batch (i : Fin t) (a : Letter t k) : Tail t k → F
  | none => d a (core i)
  | some (j,b) => d i j * d a (aux b)

def diag (a : Letter t k) (x : Cell J t k) : F :=
  match a with
  | .inr (.inl i) => batch i (x fst) (x last) * d (x snd) (core i)
  | u => dot u u none x

def row (M : Markers t k) : Label t k → Cell J t k → F
  | .inl a => diag a
  | .inr (.inl z) => dot (plain (mx (M.atZ z).1)) (plain (my (M.atZ z).2)) z
  | .inr (.inr (a,b,z)) => dot (plain (px a)) (plain (py b)) (some z)

def mark (j : J) (p : Primary t k) : Index J t k := (j,.inr (.inr p))

def data (F : Type) [Field F] (M : Markers t k) (j : J) (x : Cell J t k) : F :=
  if (x out : Index J t k).1 = j then row M (x out : Index J t k).2 x else 0

variable {I : Type} [Fintype I] {A : Axis → Type}

/-- The submodule with the generators fixed, allowing arbitrary multipliers
on the complementary blocks. -/
def space (c : I → Cut Axis) (g : I → (∀ i, A i) → F) : Submodule F ((∀ i, A i) → F) where
  carrier := {T | ∃ u, Free c u ∧ ∀ x, T x = eval g u x}
  zero_mem' := ⟨0,fun _ _ _ _ => rfl,by simp [eval]⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,e⟩ ⟨v,hv,f⟩
    exact ⟨u+v,fun i x y h => congrArg₂ (· + ·) (hu i x y h) (hv i x y h),
      fun x => by simp [e,f,eval,mul_add,sum_add_distrib]⟩
  smul_mem' := by
    rintro a _ ⟨u,hu,e⟩
    exact ⟨a • u,fun i x y h => congrArg (a • ·) (hu i x y h),
      fun x => by simp [e,eval,mul_sum,mul_left_comm a]⟩

theorem term {c : I → Cut Axis} {g : I → (∀ i, A i) → F} (i : I)
    (u : (∀ i, A i) → F) (h : Dep (c i).rest u) : (fun x => g i x * u x) ∈ space c g := by
  refine ⟨fun j => if j = i then u else 0,?_,fun x => by simp [eval,ite_apply,mul_ite]⟩
  intro j
  by_cases hj : j = i
  · subst j; simpa using h
  · simp only [ite_eq_right hj]; exact fun _ _ _ => rfl

theorem rest_mem {B : Type} [Fintype B] (c : Cut B) (i : B) (h : i ∉ c.fixed) : i ∈ c.rest :=
  mem_sdiff.mpr ⟨mem_univ _,h⟩

theorem assemble {c : I → Cut Axis} {g : I → (∀ i, A i) → F}
    (away : ∀ i, out ∉ (c i).fixed) (r : A out → (∀ i, A i) → F)
    (h : ∀ o, r o ∈ space c g) : (fun x => r (x out) x) ∈ space c g := by
  choose u hu eq using show ∀ o, ∃ u, Free c u ∧ ∀ x, r o x = eval g u x from h
  refine ⟨fun i x => u (x out) i x,?_,fun x => eq _ _⟩
  intro i x y same
  change u (x out) i x = u (y out) i y
  rw [same out (rest_mem _ _ (away i))]
  exact hu _ i x y same

theorem force {c : I → Cut Axis} {g : I → (∀ i, A i) → F} {S : ∀ i, Finset (A i)}
    {T U : (∀ i, A i) → F} (h : Extends S T (patterns c)) (dg : Fixed c g)
    (pin : ∀ j (x : ∀ i, A i), ∀ i ∈ (c j).fixed, x i ∈ S i) (rep : U ∈ space c g)
    (partialEq : ∀ x, (∀ i, x i ∈ S i) → T x = U x) : T ∈ space c g := by
  obtain ⟨u,hu,eq⟩ := rep
  obtain ⟨g',v,_,hv,e,tr,_⟩ := h.pair dg hu (fun x hx => (partialEq x hx).trans (eq x))
  have same : g' = g := funext fun j => funext fun x => tr j x (pin j x)
  exact ⟨v,hv,same ▸ e⟩

#check force
#print axioms force
end SliceCore.Block.SlackExample
