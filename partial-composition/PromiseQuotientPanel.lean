module

public import PromiseQuotientControl
public import PromiseQuotientDiscount

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw
open scoped Classical
variable {I : Type} {K R : Finset (Finset I)} {k : ℕ} {active : Finset I → Prop}

lemma triangle (c : Closed K) {S T U : Finset I}
    (a : symmDiff S T ∈ K) (b : symmDiff T U ∈ K) : symmDiff S U ∈ K := by
  have h := c.add a b
  rw [symmDiff_assoc,cancel] at h
  exact h

lemma MinLength.transport (c : Closed K) {U T : Finset I}
    (a : MinLength K U k) (h : symmDiff U T ∈ K) : MinLength K T k := by
  obtain ⟨S,b,e⟩ := a.1
  rw [symmDiff_comm] at h
  exact ⟨⟨S,triangle c b (by rw [symmDiff_comm]; exact h),e⟩,fun V e => a.2 V (triangle c e h)⟩

lemma transversal (K U : Finset (Finset I)) :
    ∃ R ⊆ U, Separate K R ∧ ∀ T ∈ U, T ∈ R ∨ Meets K R T := by
  let V := U.powerset.filter (Separate K)
  have ne : V.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨R,hR,top⟩ := exists_max_image V Finset.card ne
  obtain ⟨sub,sep⟩ := mem_filter.mp hR
  have le := mem_powerset.mp sub
  refine ⟨R,le,sep,fun T hT => ?_⟩
  by_cases e : T ∈ R
  · exact Or.inl e
  right
  by_contra no
  have add : Separate K (insert T R) := by
    intro A hA B hB relation
    rcases mem_insert.mp hA with rfl|a
    · rcases mem_insert.mp hB with rfl|b
      · rfl
      rw [symmDiff_comm] at relation
      exact (no ⟨B,b,relation⟩).elim
    rcases mem_insert.mp hB with rfl|b
    · exact (no ⟨A,a,relation⟩).elim
    exact sep A a B b relation
  have bad := top (insert T R) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hT le),add⟩)
  rw [card_insert_of_notMem e] at bad
  omega

variable [Fintype I]

def candidates (K : Finset (Finset I)) (active : Finset I → Prop) (k : ℕ) :=
  univ.filter (fun U : Finset I => U.card = k ∧ MinLength K U k ∧
    ∃ T, active T ∧ symmDiff U T ∈ K)

def representatives (K : Finset (Finset I)) (active : Finset I → Prop) (k : ℕ) :=
  (transversal K (candidates K active k)).choose

lemma rep_info (K : Finset (Finset I)) (active : Finset I → Prop) (k : ℕ) :
    representatives K active k ⊆ candidates K active k ∧ Separate K (representatives K active k) ∧
    ∀ T ∈ candidates K active k, T ∈ representatives K active k ∨ Meets K (representatives K active k) T :=
  (transversal K (candidates K active k)).choose_spec

lemma rep_length {U} (h : U ∈ representatives K active k) : U.card = k ∧ MinLength K U k := by
  have e := (mem_filter.mp ((rep_info K active k).1 h)).2
  exact ⟨e.1,e.2.1⟩

lemma rep_count (c : Closed K) (active : Finset I → Prop) {V : Finset I} (h : Alphabet K V) (k : ℕ) :
    (representatives K active k).card ≤ V.card.choose k :=
  layer_count c (rep_info K active k).2.1 h (fun _ e => (rep_length e).1)
    (fun _ e T hST => (rep_length e).2.2 T (by rw [symmDiff_comm]; exact hST))

def validPrice (K : Finset (Finset I)) (active : Finset I → Prop) (b : ℕ) :=
  ∀ k : ℕ, 0 < k → k^k * (representatives K active k).card ≤ b^k

/-- Integer ceiling of max k R_k^(1/k), with zero for no positive layers. -/
def panelPrice (K : Finset (Finset I)) (active : Finset I → Prop) := sInf {b | validPrice K active b}

lemma price_from_letters (c : Closed K) (active : Finset I → Prop) {V : Finset I}
    (h : Alphabet K V) : validPrice K active ⌈Real.exp 1 * V.card⌉₊ := by
  intro k hk
  have a := layer_entropy hk (rep_count c active h k)
  have e := a.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil (Real.exp 1 * V.card)) k)
  exact_mod_cast e

lemma panel_le_letters (c : Closed K) (active : Finset I → Prop) {V : Finset I}
    (h : Alphabet K V) : panelPrice K active ≤ ⌈Real.exp 1 * V.card⌉₊ :=
  Nat.sInf_le (s:={b | validPrice K active b}) (price_from_letters c active h)

lemma valid_panel (c : Closed K) (active : Finset I → Prop) :
    validPrice K active (panelPrice K active) := by
  have all : Alphabet K univ := fun i => Or.inr ⟨i,mem_univ _,by rw [symmDiff_self]; exact c.zero⟩
  exact Nat.sInf_mem (s:={b | validPrice K active b}) ⟨_,price_from_letters c active all⟩

def fullPanel (c : Closed K) (active : Finset I → Prop) : Panel K active (panelPrice K active) where
  reps := representatives K active
  distinct k := (rep_info K active k).2.1
  length k T h := by
    obtain ⟨S,hs,a⟩ := h
    exact (rep_length hs).2.transport c a
  cover k T live m := by
    obtain ⟨U,a,e⟩ := m.1
    have b : MinLength K U k := m.transport c (by rw [symmDiff_comm]; exact a)
    have good : U ∈ candidates K active k := mem_filter.mpr ⟨mem_univ _,e,b,T,live,a⟩
    rcases (rep_info K active k).2.2 U good with mem|⟨S,hs,r⟩
    · exact ⟨U,mem,a⟩
    exact ⟨S,hs,triangle c r a⟩
  count := valid_panel c active

end PartialComposition.PriceQuotient
