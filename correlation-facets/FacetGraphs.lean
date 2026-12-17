module
public import FacetGadget
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

@[expose] public section
namespace CorrelationFacets
open Finset
variable {V W : Type}

def unionGraph (cross : Bool) (g : Graph V) (h : Graph W) : Graph (V ⊕ W) where
  adj x y := match x,y with
    | .inl i,.inl j => g.adj i j
    | .inr i,.inr j => h.adj i j
    | _,_ => cross
  symm := by rintro (i|i) (j|j) <;> simp [g.symm,h.symm]
  loop := by rintro (i|i) <;> simp [g.loop,h.loop]

theorem clique_parts {g : Graph V} {h : Graph W} {b S} (hc : Clique (unionGraph b g h) S) :
    Clique g S.toLeft ∧ Clique h S.toRight := by
  constructor
  · exact fun _ hi _ hj hij => hc _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj)
      (fun e => hij (Sum.inl.inj e))
  · exact fun _ hi _ hj hij => hc _ (mem_toRight.mp hi) _ (mem_toRight.mp hj)
      (fun e => hij (Sum.inr.inj e))

theorem clique_sum {g : Graph V} {h : Graph W} {b S T} (hs : Clique g S) (ht : Clique h T)
    (hc : b = true ∨ S = ∅ ∨ T = ∅) : Clique (unionGraph b g h) (S.disjSum T) := by
  rintro (i|i) hi (j|j) hj hij <;> simp only [inl_mem_disjSum,inr_mem_disjSum] at hi hj
  · exact hs _ hi _ hj (by simpa using hij)
  · change b = true; rcases hc with h|rfl|rfl <;> simp_all
  · change b = true; rcases hc with h|rfl|rfl <;> simp_all
  · exact ht _ hi _ hj (by simpa using hij)

theorem join_max {g : Graph V} {h : Graph W} {m n} (hg : Maximum g m) (hh : Maximum h n) :
    Maximum (unionGraph true g h) (m+n) := by
  obtain ⟨ug,S,hs,esm⟩ := hg
  obtain ⟨uh,T,ht,etn⟩ := hh
  constructor
  · intro U hu
    obtain ⟨hl,hr⟩ := clique_parts hu
    rw [← card_toLeft_add_card_toRight (u := U),Nat.cast_add]
    exact add_le_add (ug _ hl) (uh _ hr)
  · exact ⟨_,clique_sum hs ht (Or.inl rfl),by rw [card_disjSum,Nat.cast_add,esm,etn]⟩

theorem union_upper {g : Graph V} {h : Graph W} {k} (hg : Upper g k) (hh : Upper h k) :
    Upper (unionGraph false g h) k := by
  intro S hs
  obtain ⟨hl,hr⟩ := clique_parts hs
  have e := card_toLeft_add_card_toRight (u := S)
  have h1 := hg _ hl
  have h2 := hh _ hr
  rcases S.toLeft.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,card_empty] at e; omega
  rcases S.toRight.eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty] at e; omega
  exact Bool.false_ne_true (hs _ (mem_toLeft.mp hi) _ (mem_toRight.mp hj) (by simp)) |>.elim

theorem clique_nil (g : Graph V) : Clique g ∅ := by simp [Clique]

def completeGraph (n : ℕ) : Graph (Fin n) where
  adj i j := decide (i ≠ j)
  symm := by intro i j; simp [ne_comm]
  loop := by simp

theorem complete_max (n : ℕ) : Maximum (completeGraph n) n := by
  constructor
  · intro S _; exact_mod_cast (by simpa using card_le_univ S : S.card ≤ n)
  · exact ⟨univ,fun i _ j _ hij => decide_eq_true hij,by simp⟩

/-- Occurrence-list CNF, with explicit clause slots (including empty ones).
    Variable names are compact integer identifiers. -/
structure CNF where
  m : ℕ
  n : ℕ
  clause : Fin n → Fin m
  var : Fin n → Fin n
  sign : Fin n → Bool

def Sat (F : CNF) := ∃ a : Fin F.n → Bool,
  ∀ i, ∃ x, F.clause x = i ∧ a (F.var x) = F.sign x

def literals (F : CNF) : Graph (Fin F.n) where
  adj i j := decide (F.clause i ≠ F.clause j ∧ (F.var i = F.var j → F.sign i = F.sign j))
  symm := by intro i j; simp [eq_comm]
  loop := by simp

theorem clause_card (F : CNF) {S} (h : Clique (literals F) S) :
    (S.image F.clause).card = S.card := by
  apply card_image_iff.mpr
  intro i hi j hj he
  by_contra hn
  exact (of_decide_eq_true (h _ hi _ hj hn)).1 he

theorem literals_bound (F : CNF) : Upper (literals F) F.m := by
  intro S hs
  rw [← clause_card F hs]
  exact_mod_cast (by simpa using card_le_univ (S.image F.clause) : (S.image F.clause).card ≤ F.m)

theorem sat_iff_clique (F : CNF) : Sat F ↔ ∃ S, Clique (literals F) S ∧ S.card = F.m := by
  constructor
  · rintro ⟨a,ha⟩
    choose f hf hs using ha
    have hinj : Function.Injective f := fun i j h => (hf i).symm.trans ((congrArg F.clause h).trans (hf j))
    refine ⟨univ.image f,?_,by rw [card_image_of_injective _ hinj]; simp⟩
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    apply decide_eq_true
    constructor
    · rw [hf,hf]; exact fun e => hxy (congrArg f e)
    · intro e; rw [← hs,← hs,e]
  · rintro ⟨S,hs,hcard⟩
    have full : S.image F.clause = univ := eq_univ_of_card _ (by rw [clause_card F hs,hcard]; simp)
    let a := fun v => decide (∃ i ∈ S, F.var i = v ∧ F.sign i = true)
    refine ⟨a,fun c => ?_⟩
    obtain ⟨i,hi,hic⟩ := mem_image.mp (show c ∈ S.image F.clause by rw [full]; simp)
    refine ⟨i,hic,?_⟩
    cases he : F.sign i with
    | true => exact decide_eq_true ⟨i,hi,rfl,he⟩
    | false =>
      apply decide_eq_false
      rintro ⟨j,hj,hv,hj'⟩
      have hn : j ≠ i := fun e => by rw [e,he] at hj'; contradiction
      have h := (of_decide_eq_true (hs j hj i hi hn)).2 hv
      rw [he,hj'] at h; contradiction

abbrev Nodes (F : CNF) := Fin F.n ⊕ Fin (F.m-1)
def formula (F : CNF) : Graph (Nodes F) := unionGraph false (literals F) (completeGraph (F.m-1))

open scoped Classical in
noncomputable def indicator (F : CNF) : ℤ := if Sat F then 1 else 0

theorem formula_max (F : CNF) (hm : 2 ≤ F.m) :
    Maximum (formula F) ((F.m : ℤ)-1+indicator F) := by
  unfold indicator
  split
  · rename_i h
    obtain ⟨S,hs,he⟩ := (sat_iff_clique F).mp h
    rw [sub_add_cancel]
    exact ⟨union_upper (literals_bound F) (fun T ht => ((complete_max (F.m-1)).1 T ht).trans (by omega)),
      _,clique_sum hs (clique_nil _) (Or.inr (Or.inr rfl)),by simp [he]⟩
  · rename_i h
    rw [add_zero]
    obtain ⟨hu,T,ht,he⟩ := complete_max (F.m-1)
    refine ⟨union_upper ?_ (fun U hh => (hu U hh).trans (by omega)),_,
      clique_sum (clique_nil _) ht (Or.inr (Or.inl rfl)),by rw [card_disjSum,card_empty]; omega⟩
    intro S hs
    have hn : S.card ≠ F.m := fun e => h ((sat_iff_clique F).mpr ⟨S,hs,e⟩)
    have := literals_bound F _ hs; omega

abbrev InputGraph (F G : CNF) := ((Nodes F ⊕ Nodes F) ⊕ Nodes G) ⊕ Fin 1

def sourceGraph (F G : CNF) : Graph (InputGraph F G) :=
  unionGraph false (unionGraph true (unionGraph true (formula F) (formula F)) (formula G)) (completeGraph 1)

def target (F G : CNF) : ℤ := 2 * (F.m-1 : ℤ) + (G.m-1 : ℤ) + 2

theorem source_max (F G : CNF) (hf : 2 ≤ F.m) (hg : 2 ≤ G.m) :
    Maximum (sourceGraph F G) (target F G - 2 + 2 * indicator F + indicator G) := by
  have h := join_max (join_max (formula_max F hf) (formula_max F hf)) (formula_max G hg)
  obtain ⟨hu,S,hs,he⟩ := h
  unfold target
  refine ⟨union_upper (fun T ht => (hu T ht).trans (by omega))
    (fun T ht => ((complete_max 1).1 T ht).trans ?_),_,
    clique_sum hs (clique_nil _) (Or.inr (Or.inr rfl)),by rw [card_disjSum,card_empty]; omega⟩
  unfold indicator; split_ifs <;> omega

theorem source_exact (F G : CNF) (hf : 2 ≤ F.m) (hg : 2 ≤ G.m) :
    Maximum (sourceGraph F G) (target F G) ↔ Sat F ∧ ¬ Sat G := by
  obtain ⟨hu,S,hs,he⟩ := source_max F G hf hg
  have hiff : Maximum (sourceGraph F G) (target F G) ↔ 2 * indicator F + indicator G = 2 := by
    constructor
    · rintro ⟨hv,T,ht,he'⟩; have := hv _ hs; have := hu _ ht; omega
    · intro h; exact ⟨fun T ht => (hu _ ht).trans (by omega),S,hs,by omega⟩
  rw [hiff,cliff _ _ (by unfold indicator; split <;> simp)]
  simp [indicator]

variable [DecidableEq V] (g : Graph V)

def Independent (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, g.adj i j = false

def addIfFree (i : V) (S : Finset V) :=
  if ∀ j ∈ S, g.adj i j = false then insert i S else S

/-- Greedy maximal independent set extension. The counter records adjacency
    tests for a full scan (no early termination). -/
def scan : List V → Finset V → Finset V × ℕ
  | [], S => (S,0)
  | i :: L, S =>
    let T := addIfFree g i S
    let r := scan L T
    (r.1, S.card + r.2)

theorem scan_spec [Fintype V] (L : List V) (S : Finset V) (hs : Independent g S) :
    let r := scan g L S
    S ⊆ r.1 ∧ Independent g r.1 ∧ (∀ i ∈ L, i ∉ r.1 → ∃ j ∈ r.1, g.adj i j = true) ∧
    r.2 ≤ L.length * Fintype.card V := by
  induction L generalizing S with
  | nil => simp [scan,hs]
  | cons i L ih =>
    let T := addIfFree g i S
    have ht : S ⊆ T ∧ Independent g T ∧ (i ∉ T → ∃ j ∈ T, g.adj i j = true) := by
      unfold T addIfFree; split
      · rename_i hi
        refine ⟨subset_insert _ _,?_,by simp⟩
        intro a ha b hb
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
        · exact g.loop _
        · exact hi _ hb'
        · rw [g.symm]; exact hi _ ha'
        · exact hs _ ha' _ hb'
      · rename_i hi; push Not at hi
        exact ⟨Subset.rfl,hs,fun _ => by simpa using hi⟩
    obtain ⟨hsub,hi,hmax,hcost⟩ := ih T ht.2.1
    simp only [scan]
    refine ⟨ht.1.trans hsub,hi,?_,?_⟩
    · intro j hj hn
      rcases List.mem_cons.mp hj with rfl|hj
      · obtain ⟨x,hx,hg⟩ := ht.2.2 (fun h => hn (hsub h))
        exact ⟨x,hsub hx,hg⟩
      · exact hmax _ hj hn
    · change S.card + (scan g L T).2 ≤ (L.length + 1) * Fintype.card V
      rw [Nat.add_mul,one_mul,add_comm]; exact Nat.add_le_add hcost (card_le_univ _)

def seed (p : V × V) := if g.adj p.1 p.2 then {p.1} else ({p.1,p.2} : Finset V)

theorem seed_ind (p : V × V) : Independent g (seed g p) := by
  unfold seed; split
  · simp [Independent,g.loop]
  · rename_i h
    have hn := Bool.eq_false_iff.mpr h
    simp [Independent,g.loop,hn,show g.adj p.2 p.1 = false by rw [g.symm,hn]]

/-- One indexed helper per ordered pair. Repeated blocks are harmless;
    retaining them avoids a deduplication step and fixes the output shape. -/
def greedy [Fintype V] (s : V) (isolated : ∀ i, g.adj s i = false)
    (L : List V) (all : ∀ i, i ∈ L) : Helpers g (V × V) where
  star := s
  block p := (scan g L (seed g p)).1
  cover i := (i,i)
  hub p := by
    by_contra hn
    obtain ⟨j,_,hj⟩ := (scan_spec g L _ (seed_ind g p)).2.2.1 s (all _) hn
    rw [isolated] at hj; contradiction
  tie i := (scan_spec g L _ (seed_ind g (i,i))).1 (by simp [seed,g.loop])
  independent p := (scan_spec g L _ (seed_ind g p)).2.1
  extend i j h := by
    have ht := (scan_spec g L _ (seed_ind g (i,j))).1
    exact ⟨(i,j),ht (by simp [seed,h]),ht (by simp [seed,h])⟩
  maximal p i := (scan_spec g L _ (seed_ind g p)).2.2.1 i (all i)

#print axioms source_exact
#print axioms greedy
end CorrelationFacets
