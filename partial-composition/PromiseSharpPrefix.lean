module

public import PromiseSharpMoments
public import PromiseMajorityCoherence

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Suffix ProductLaw Unbounded.PromiseCode MajoritySeed
open scoped Classical
variable {R C J : Type} [Fintype R] {m : R → ℕ}

abbrev Positions (m : R → ℕ) := Σ r, Fin (m r)
def size (m : R → ℕ) := Fintype.card (Positions m)

def flat (m : R → ℕ) : Positions m ≃ Fin (size m) := Fintype.equivFin (Positions m)

def padded (T : Finset R) (x : Payload m) : Message (size m) :=
  fun j => let a := (flat m).symm j; if a.1 ∈ T then x a.1 a.2 else true

def segment (T : Finset R) (a : Column (size m)) (r : R) : Column (m r) :=
  univ.filter fun i => r ∈ T ∧ flat m ⟨r,i⟩ ∈ a

lemma padded_flat (T : Finset R) (x : Payload m) (r : R) (i : Fin (m r)) :
    padded T x (flat m ⟨r,i⟩) = if r ∈ T then x r i else true :=
  congrArg (fun a : Positions m => if a.1 ∈ T then x a.1 a.2 else true)
    ((flat m).symm_apply_apply ⟨r,i⟩)

lemma partial_ne {T : Finset R} {x y : Payload m} (different : ∃ r ∈ T, x r ≠ y r) :
    padded T x ≠ padded T y := by
  obtain ⟨r,h,ne⟩ := different
  intro e
  apply ne
  funext i
  simpa only [padded_flat,ite_eq_left h] using congrFun e (flat m ⟨r,i⟩)

lemma split_column (T : Finset R) (a : Column (size m)) (x : Payload m) :
    walsh a (padded T x) = ∏ r, walsh (segment T a r) (x r) := by
  have e : walsh a (padded T x) = ∏ j, if j ∈ a then bit j (padded T x) else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,walsh]
  rw [e,← (flat m).prod_comp (fun j => if j ∈ a then bit j (padded T x) else 1),Fintype.prod_sigma]
  apply prod_congr rfl
  intro r _
  rw [walsh,segment,prod_filter]
  apply prod_congr rfl
  intro i _
  simp only [bit,padded_flat]
  by_cases h : r ∈ T
  · simp [h]
  simp [h,sgn]

variable [Fintype J]

/-- The code for class c is coherent only across *different visible
prefixes*. No uniform coherence between different completions is needed. -/
structure PrefixCode (m : R → ℕ) (J : Type) [Fintype J] (T : C → Finset R) (δ : C → ℝ) where
  columns : C → J → Column (size m)
  coherence : ∀ c, Coherent (columns c) (δ c)

variable {T : C → Finset R} {δ : C → ℝ}

theorem prefix_exists [Nonempty J] (pos : ∀ c, 0 < δ c)
    (room : ∀ c, 2*(size m:ℝ)+2 ≤ Fintype.card J*(δ c)^2/2) : Nonempty (PrefixCode m J T δ) := by
  choose A ha using fun c => coherent_exists (m:=size m) J (pos c) (room c)
  exact ⟨⟨A,ha⟩⟩

namespace PrefixCode
variable (P : PrefixCode m J T δ)

def code (x : Payload m) (a : C × J) := encode (P.columns a.1) (padded (T a.1) x) a.2

def matrix : Matrix m (C × J) := fun r a => segment (T a.1) (P.columns a.1 a.2) r

lemma factors : Factors P.matrix P.code := by
  intro x a
  exact (read_value (P.columns a.1 a.2) (padded (T a.1) x)).trans (split_column _ _ _)

lemma absent (r : R) (a : C × J) (no : r ∉ T a.1) : P.matrix r a = ∅ := by
  simp [matrix,segment,no]

private lemma class_word (c : C) (x : Payload m) :
    word (fun z j => P.code z (c,j)) x = word (encode (P.columns c)) (padded (T c) x) := by
  funext j
  rfl

lemma cross (c : C) {x y : Payload m} (different : ∃ r ∈ T c, x r ≠ y r) :
    |corr (word (fun z j => P.code z (c,j)) x) (word (fun z j => P.code z (c,j)) y)| ≤ δ c := by
  rw [P.class_word c x,P.class_word c y]
  exact P.coherence c (padded (T c) x) (padded (T c) y) (partial_ne different)

lemma agree (c : C) {x y : Payload m} (same : ∀ r ∈ T c, x r = y r) (j : J) :
    P.code x (c,j) = P.code y (c,j) := by
  have eq : padded (T c) x = padded (T c) y := by
    funext i
    dsimp only [padded]
    split
    · rename_i hi; rw [same _ hi]
    rfl
  exact congrArg (fun u => encode (P.columns c) u j) eq

lemma inject [Nonempty J] (aux : C) (all : T aux = univ) (small : δ aux < 1) :
    Function.Injective P.code := by
  have inj : Function.Injective (encode (P.columns aux)) :=
    Unbounded.PromiseCode.injective small (P.coherence aux)
  intro x y eq
  by_contra no
  obtain ⟨r,ne⟩ := Function.ne_iff.mp no
  have d : ∃ i ∈ T aux, x i ≠ y i := ⟨r,by rw [all]; exact mem_univ _,ne⟩
  exact partial_ne d (inj (funext fun j => congrFun eq (aux,j)))

end PrefixCode
end PartialComposition.Sharp
