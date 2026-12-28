module

public import PrismPrice
public import OrderedProg
public import TMResult

@[expose] public section
noncomputable section
namespace Multi.PrismWriter
open Finset Classical Prism OrderReversal Exec

/-- An input satisfying the graph promise. Only the adjacency bits are on tape. -/
structure Instance where
  n : ℕ
  E : Finset (Finset (Fin n))
  pos : 0 < n
  simple : Graph E
  cubic : ∀ v, #{e ∈ E | v ∈ e} = 3

variable {n : ℕ}

/- Ranking by a stable partition. Counting predecessors, rather than sorting
a table, lets us use the same ranking both mathematically and on the tape. -/
def key (p : Fin n → Prop) (i : Fin n) : ℕ := if p i then i.val else n + i.val

def earlier (p : Fin n → Prop) (i : Fin n) :=
  univ.filter fun j => key p j < key p i

private theorem earlier_lt (p : Fin n → Prop) {i j : Fin n}
    (h : key p i < key p j) : (earlier p i).card < (earlier p j).card := by
  apply card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hk).2 h⟩, ?_⟩
  intro sub
  exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,h⟩))).2

def stable (p : Fin n → Prop) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨(earlier p i).card, by
    have h : earlier p i ⊂ univ := ⟨subset_univ _,fun sub =>
      (lt_irrefl _) (mem_filter.mp (sub (mem_univ i))).2⟩
    simpa using card_lt_card h⟩) (by
    apply Finite.injective_iff_bijective.mp
    intro i j he
    have e : (earlier p i).card = (earlier p j).card := congrArg Fin.val he
    have k : key p i = key p j := by
      rcases lt_trichotomy (key p i) (key p j) with h|h|h
      · exact (ne_of_lt (earlier_lt p h) e).elim
      · exact h
      · exact (ne_of_lt (earlier_lt p h) e.symm).elim
    unfold key at k
    split_ifs at k <;> omega)

theorem stable_lt (p : Fin n → Prop) {i j : Fin n} (h : p i ↔ p j) (le : i < j) :
    stable p i < stable p j := by
  apply earlier_lt
  unfold key
  rw [h]
  split <;> omega

theorem stable_first (p : Fin n → Prop) (i : Fin n) :
    (stable p i).val < (univ.filter p).card ↔ p i := by
  change (earlier p i).card < _ ↔ _
  constructor
  · intro h
    by_contra hi
    have sub : univ.filter p ⊆ earlier p i := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [key,ite_eq_left (mem_filter.mp hj).2,key,ite_eq_right hi]
      omega
    exact (not_le_of_gt h) (card_le_card sub)
  · intro hi
    apply card_lt_card
    refine ⟨?_,fun sub => (lt_irrefl _) (mem_filter.mp
      (sub (mem_filter.mpr ⟨mem_univ i,hi⟩))).2⟩
    intro j hj
    have h := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hj'
    rw [key,ite_eq_right hj',key,ite_eq_left hi] at h
    omega

namespace Instance
variable (d : Instance)

abbrev a := (d.n+3)/4
abbrev size := d.n + 8*d.a

def near (v w : Fin d.n) : Prop := v = w ∨ {v,w} ∈ d.E

def minimum (v : Fin d.n) : Prop :=
  ∀ u w, d.near v u → d.near u w → v ≤ w

private theorem near_symm {v w : Fin d.n} (h : d.near v w) : d.near w v := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [pair_comm])

private theorem four (v : Fin d.n) : 4 ≤ (univ.filter (d.near v)).card := by
  let s := univ.filter (d.near v)
  have sub : d.E.filter (v ∈ ·) ⊆ (s.erase v).image (fun w => ({v,w} : Finset _)) := by
    intro e he
    obtain ⟨he,hv⟩ := mem_filter.mp he
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (d.simple e he)
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hxy.symm,
        mem_filter.mpr ⟨mem_univ _, Or.inr he⟩⟩, rfl⟩
    · rw [pair_comm] at he ⊢
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxy,
        mem_filter.mpr ⟨mem_univ _, Or.inr he⟩⟩, rfl⟩
  have h := (card_le_card sub).trans card_image_le
  have hv : v ∈ s := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  rw [d.cubic, card_erase_of_mem hv] at h
  change 4 ≤ s.card
  omega

/-- Distinct radius-two minima have disjoint closed neighbourhoods. -/
theorem packing : (univ.filter d.minimum).card * 4 ≤ d.n := by
  let s := univ.filter d.minimum
  let b := fun v => univ.filter (d.near v)
  have dis : (↑s : Set (Fin d.n)).PairwiseDisjoint b := by
    intro v hv w hw hne
    apply disjoint_left.mpr
    intro u hu hu'
    have h := (mem_filter.mp hu).2
    have h' := (mem_filter.mp hu').2
    exact hne (le_antisymm ((mem_filter.mp hv).2 u w h (d.near_symm h'))
      ((mem_filter.mp hw).2 u v h' (d.near_symm h)))
  calc
    _ = ∑ _ ∈ s, 4 := by simp [s]
    _ ≤ ∑ v ∈ s, (b v).card := sum_le_sum fun v _ => d.four v
    _ = (s.biUnion b).card := (card_biUnion dis).symm
    _ ≤ d.n := by simpa using card_le_univ (s.biUnion b)

theorem hit_minimum (v : Fin d.n) : ∃ w, Reach d.E v w ∧ d.minimum w := by
  let s := univ.filter (Reach d.E v)
  have hs : s.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _, .refl⟩⟩
  have h := (mem_filter.mp (s.min'_mem hs)).2
  refine ⟨_,h, fun u w hu hw => s.min'_le w (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩
  exact (h.trans (reach_of_eq_or_edge hu)).trans (reach_of_eq_or_edge hw)

/-- First put the minima first, then take exactly the first `a` entries.
Thus the padding consists of the earliest nonminima in the input order. -/
def selected (v : Fin d.n) : Prop := (stable d.minimum v).val < d.a

theorem selected_card : (univ.filter d.selected).card = d.a := by
  have e : (univ.filter d.selected).image (stable d.minimum) =
      univ.filter (fun v : Fin d.n => v.val < d.a) := by
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    · intro h
      refine mem_image.mpr ⟨(stable d.minimum).symm v,mem_filter.mpr ⟨mem_univ _,?_⟩,
        Equiv.apply_symm_apply ..⟩
      rw [selected,Equiv.apply_symm_apply]
      exact (mem_filter.mp h).2
  rw [← card_image_of_injective _ (stable d.minimum).injective, e,
    Fin.card_filter_val_lt, min_eq_right (by unfold a; omega)]

theorem selected_minimum {v : Fin d.n} (h : d.minimum v) : d.selected v := by
  have hp := d.packing
  have hv := (stable_first d.minimum v).mpr h
  unfold selected a
  omega

/-- Restore the input order within each of the two final parts. -/
def renumber := stable d.selected

theorem first_iff (v : Fin d.n) : (d.renumber v).val < d.a ↔ d.selected v := by
  rw [← d.selected_card]
  exact stable_first _ _

def renamed := relabel d.renumber d.E

theorem renamed_simple : Graph d.renamed := relabel_simple _ d.simple

theorem renamed_cubic (v : Fin d.n) : #{e ∈ d.renamed | v ∈ e} = 3 := by
  rw [renamed,relabel_degree,d.cubic]

def neighbours (v : Fin d.n) := univ.filter fun w => {v,w} ∈ d.renamed

theorem has_neighbour (v : Fin d.n) : (d.neighbours v).Nonempty := by
  obtain ⟨e,he,hv⟩ := incident v d.renamed_cubic
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (d.renamed_simple e he)
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨y,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  · exact ⟨x,mem_filter.mpr ⟨mem_univ _,by rwa [pair_comm]⟩⟩

def least (v : Fin d.n) := (d.neighbours v).min' (d.has_neighbour v)

theorem least_spec (v : Fin d.n) :
    {v,d.least v} ∈ d.renamed ∧ ∀ w, {v,w} ∈ d.renamed → d.least v ≤ w :=
  ⟨(mem_filter.mp ((d.neighbours v).min'_mem _)).2,
    fun w hw => (d.neighbours v).min'_le w (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩

def first : Fin d.a ↪ Fin d.n where
  toFun i := ⟨i.val, by have := i.isLt; unfold a at this; omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (@Fin.val d.n) h)

def marks : Marks (Fin d.n) (Fin d.a) where
  mark := d.first
  pick i := {d.first i,d.least (d.first i)}
  next := finRotate d.a

theorem valid : Valid d.marks d.renamed :=
  fun i => ⟨(d.least_spec (d.first i)).1,mem_insert_self ..⟩

private theorem lift_path {V W : Type} (σ : V ≃ W) {E : Finset (Finset V)}
    {x y : V} (h : Reach E x y) : Reach (relabel σ E) (σ x) (σ y) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (mem_image.mpr ⟨_, he, by simp⟩)

theorem hit (v : Fin d.n) : ∃ i, Reach d.renamed v (d.marks.mark i) := by
  obtain ⟨w,h,hw⟩ := d.hit_minimum (d.renumber.symm v)
  refine ⟨⟨(d.renumber w).val,(d.first_iff w).mpr (d.selected_minimum hw)⟩,?_⟩
  change Reach (relabel d.renumber d.E) v (d.renumber w)
  simpa only [Equiv.apply_symm_apply] using lift_path d.renumber h

end Instance

theorem selected_iff (d : Instance) (v : Fin d.n) :
    d.selected v ↔ d.minimum v ∨
      (univ.filter d.minimum).card +
        (univ.filter (fun u => ¬ d.minimum u ∧ u < v)).card < d.a := by
  by_cases h : d.minimum v
  · exact iff_of_true (d.selected_minimum h) (Or.inl h)
  rw [or_iff_right h]
  change (earlier d.minimum v).card < d.a ↔ _
  let s := univ.filter d.minimum
  let t := univ.filter (fun u => ¬ d.minimum u ∧ u < v)
  have dis : Disjoint s t := disjoint_left.mpr fun _ hs ht =>
    (mem_filter.mp ht).2.1 (mem_filter.mp hs).2
  have e : earlier d.minimum v = s ∪ t := by
    ext u
    by_cases hu : d.minimum u
    · simp [earlier,s,t,key,h,hu,show u.val < d.n + v.val by omega]
    · simp [earlier,s,t,key,h,hu]
  rw [e,card_union_of_disjoint dis]

variable {a : ℕ}

/-- Reference ranks before the reversal compensating for `Greedy.build`. -/
def rank : Vertex (Fin n) (Fin a) → Fin (n+8*a)
  | .inl i => ⟨i.val,by omega⟩
  | .inr (i,j) => ⟨n + 8*i.val + j.val,by omega⟩

def numbering (n a : ℕ) : Vertex (Fin n) (Fin a) ≃ Fin (n+8*a) :=
  Equiv.ofBijective (fun v => (rank v).rev) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro v w h
      have e : rank v = rank w := by simpa using congrArg Fin.rev h
      rcases v with i|⟨i,j⟩ <;> rcases w with t|⟨t,u⟩ <;>
        simp only [rank,Fin.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at e ⊢ <;> omega
    · simp [Vertex]; omega)

def constructed (d : Instance) := relabel (numbering d.n d.a) (graph d.marks d.renamed)

theorem constructed_spec (d : Instance) :
    let F := constructed d
    let T := targets (code d.size) (aux d.size) F
    Graph F ∧ Connected F ∧ (∀ v, #{e ∈ F | v ∈ e} = 3) ∧
    F.card = d.E.card + 12*d.a ∧ T.card = base F ∧
    (∀ s, Fits T s ↔ base F + 5*d.a + coverPrice d.E d.simple ≤ s) ∧
    (∀ k, Fits T (base F + 5*d.a + k) ↔ ∃ C, Cover d.E C ∧ C.card ≤ k) := by
  intro F T
  have hs : Graph F := relabel_simple _ (graph_simple _ d.renamed_simple)
  have hn : 2 ≤ d.size := by have := d.pos; unfold Instance.size Instance.a; omega
  have price (k : ℕ) : (∃ C, Cover d.renamed C ∧ C.card ≤ k) ↔
      coverPrice d.E d.simple ≤ k := (relabel_cover d.renumber k).trans (coverPrice_spec d.simple k)
  have cost (s : ℕ) : Fits T s ↔ base F + 5*d.a + coverPrice d.E d.simple ≤ s := by
    have h := joint d.marks hn (numbering d.n d.a) d.renamed_simple price s
    rw [Fintype.card_fin, Nat.add_right_comm] at h
    exact h
  refine ⟨hs,connected_relabel _ (graph_connected _ _ (cycles_finRotate _) d.hit),
    ?_,?_,count_targets (code_separates _) hs (aux d.size),cost,fun k => ?_⟩
  · intro v
    unfold F constructed
    rw [relabel_degree]
    exact graph_degree d.valid d.renamed_cubic _
  · unfold F constructed
    rw [relabel_card,graph_card d.valid d.renamed_cubic,Fintype.card_fin,
      Instance.renamed,relabel_card]
  · rw [cost,coverPrice_spec d.simple]
    omega

/- The input and output both use a square row-major adjacency matrix. -/
def cells (E : Finset (Finset (Fin n))) (i : Fin (n*n)) : Bool :=
  let v := finProdFinEquiv.symm i
  decide ({v.1,v.2} ∈ E)

def graphBits (E : Finset (Finset (Fin n))) := List.ofFn (cells E)

private theorem root_count (n : ℕ) (dec : DecidablePred
    (fun i : Fin (n*n) => i.val * i.val < n*n)) :
    (@filter _ _ dec univ).card = n := by
  have h : (@filter _ _ dec univ) = univ.filter (fun i : Fin (n*n) => i.val < n) := by
    apply filter_congr
    intro i _
    constructor
    · intro h
      by_contra! hi
      exact not_le_of_gt h (Nat.mul_le_mul hi hi)
    · intro h
      exact (Nat.mul_le_mul_right _ h.le).trans_lt (Nat.mul_lt_mul_of_pos_left h (by omega))
  rw [h,Fin.card_filter_val_lt,min_eq_right (Nat.le_mul_self _)]

section Program
variable {X : Type} {Γ : X → Env} {D : X → Instance}

/-- Only the original matrix is read. The derived adjacency and permutation
expressions continue to work when further bounded indices are pushed. -/
private structure Access (Γ : X → Env) (D : X → Instance) : Prop where
  order : N Γ (fun x => (D x).n)
  bits : Reads Γ (fun x => cells (D x).E)

private theorem Access.up (h : Access Γ D) (b : X → ℕ) :
    Access (Exec.ext Γ b) (fun y => D y.1) := by
  obtain ⟨p,hp⟩ := h.bits
  exact ⟨h.order.up b,p+1,fun y => hp y.1⟩

private theorem Access.marksN (h : Access Γ D) : N Γ (fun x => (D x).a) :=
  (h.order.add (N.const 3)).div (N.const 4)

private theorem Access.sizeN (h : Access Γ D) : N Γ (fun x => (D x).size) :=
  h.order.add ((N.const 8).mul h.marksN)

private theorem Access.adj (h : Access Γ D)
    (v w : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val))
    (hw : N Γ (fun x => (w x).val)) : P Γ (fun x => {v x,w x} ∈ (D x).E) := by
  obtain ⟨p,hp⟩ := h.bits
  have idx : N Γ (fun x => (finProdFinEquiv (v x,w x)).val) :=
    (hw.add (h.order.mul hv)).congr fun x => by
      simp [finProdFinEquiv,Nat.mul_comm]
  refine ((N.read p idx).eq (N.const 1)).congr fun x => ?_
  rw [hp,input,dite_eq_left (finProdFinEquiv (v x,w x)).isLt]
  change (cells (D x).E (finProdFinEquiv (v x,w x))).toNat = 1 ↔ _
  simp only [cells,Equiv.symm_apply_apply]
  simp

private theorem Access.nearP (h : Access Γ D)
    (v w : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val))
    (hw : N Γ (fun x => (w x).val)) : P Γ (fun x => (D x).near (v x) (w x)) :=
  ((hv.eq hw).or (h.adj v w hv hw)).congr fun _ => or_congr Fin.ext_iff.symm Iff.rfl

private theorem Access.minimumP (h : Access Γ D)
    (v : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val)) :
    P Γ (fun x => (D x).minimum (v x)) := by
  let b := fun x => (D x).n
  let c := fun y : Σ x, Fin (b x) => b y.1
  apply h.order.all (fun x i => ∀ j, (D x).near (v x) i → (D x).near i j → v x ≤ j)
  apply (h.order.up b).all (fun y j =>
    (D y.1).near (v y.1) y.2 → (D y.1).near y.2 j → v y.1 ≤ j)
  have l := (h.up b).nearP (fun y => v y.1) (fun y => y.2) (hv.up b) (N.idx Γ b)
  have j := N.idx (Exec.ext Γ b) c
  have r := ((h.up b).up c).nearP (fun z => z.1.2) (fun z => z.2) ((N.idx Γ b).up c) j
  exact (l.up c).imp (r.imp (((hv.up b).up c).le j))

private theorem stableN {b : X → ℕ} (hb : N Γ b) (p : ∀ x, Fin (b x) → Prop)
    (v : ∀ x, Fin (b x)) (hv : N Γ (fun x => (v x).val))
    (hp : P Γ (fun x => p x (v x))) (hi : P (Exec.ext Γ b) (fun y => p y.1 y.2)) :
    N Γ (fun x => (stable (p x) (v x)).val) := by
  have k : N Γ (fun x => key (p x) (v x)) := hp.ite hv (hb.add hv)
  have i := N.idx Γ b
  have l : N (Exec.ext Γ b) (fun y => key (p y.1) y.2) := hi.ite i ((hb.up b).add i)
  refine (hb.count (fun x j => key (p x) j < key (p x) (v x))
    (l.lt (k.up b))).congr ?_
  intro x
  change _ = (earlier (p x) (v x)).card
  unfold earlier
  congr

private theorem Access.selectedP (h : Access Γ D)
    (v : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val)) :
    P Γ (fun x => (D x).selected (v x)) :=
  (stableN h.order (fun x => (D x).minimum) v hv (h.minimumP v hv)
    ((h.up (fun x => (D x).n)).minimumP (fun y => y.2) (N.idx Γ _))).lt h.marksN

private theorem Access.renumberN (h : Access Γ D)
    (v : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val)) :
    N Γ (fun x => ((D x).renumber (v x)).val) :=
  stableN h.order (fun x => (D x).selected) v hv (h.selectedP v hv)
    ((h.up (fun x => (D x).n)).selectedP (fun y => y.2) (N.idx Γ _))

private theorem Access.inverseN (h : Access Γ D)
    (v : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val)) :
    N Γ (fun x => ((D x).renumber.symm (v x)).val) := by
  let b := fun x => (D x).n
  let c := fun y : Σ x, Fin (b x) => b y.1
  refine (h.order.count (fun x i => ∀ j, (D x).renumber j = v x → i < j) ?_).congr ?_
  · apply (h.order.up b).all (fun y j => (D y.1).renumber j = v y.1 → y.2 < j)
    have i := (N.idx Γ b).up c
    have j := N.idx (Exec.ext Γ b) c
    have u := ((h.up b).up c).renumberN (fun z => z.2) j
    exact (((u.eq ((hv.up b).up c)).congr fun _ => Fin.ext_iff.symm)).imp (i.lt j)
  · intro x
    have eq : ∀ i, (∀ j, (D x).renumber j = v x → i < j) ↔
        i.val < ((D x).renumber.symm (v x)).val := by
      intro i
      constructor
      · exact fun f => f _ (Equiv.apply_symm_apply ..)
      · intro hi j hj
        rw [← (D x).renumber.symm_apply_apply j,hj]
        exact hi
    trans (univ.filter (fun i : Fin (D x).n => i.val < ((D x).renumber.symm (v x)).val)).card
    · apply congrArg Finset.card
      ext i
      simp only [mem_filter,eq]
    · rw [Fin.card_filter_val_lt, min_eq_right (Fin.isLt _).le]

private theorem mem_labeled {V W : Type} [δ : DecidableEq W] (σ : V ≃ W)
    (E : Finset (Finset V)) (e : Finset W) :
    e ∈ relabel σ E ↔ ∃ f ∈ E, f.image σ = e := by
  have eq : δ = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  subst δ
  exact mem_image

private theorem renamed_iff (d : Instance) (v w : Fin d.n) :
    {d.renumber.symm v,d.renumber.symm w} ∈ d.E ↔ {v,w} ∈ d.renamed := by
  rw [Instance.renamed,mem_labeled]
  constructor
  · exact fun h => ⟨_,h,by simp⟩
  · rintro ⟨e,he,eq⟩
    have hh := congrArg (fun s : Finset (Fin d.n) => s.image d.renumber.symm) eq
    have ee : e = {d.renumber.symm v,d.renumber.symm w} := by
      simpa [image_image,Function.comp_def] using hh
    rwa [← ee]

private theorem Access.renamedP (h : Access Γ D)
    (v w : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val))
    (hw : N Γ (fun x => (w x).val)) : P Γ (fun x => {v x,w x} ∈ (D x).renamed) :=
  (h.adj (fun x => (D x).renumber.symm (v x)) (fun x => (D x).renumber.symm (w x))
    (h.inverseN v hv) (h.inverseN w hw)).congr fun _ => renamed_iff ..

private theorem Access.leastP (h : Access Γ D)
    (v w : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val))
    (hw : N Γ (fun x => (w x).val)) : P Γ (fun x => (D x).least (v x) = w x) := by
  let b := fun x => (D x).n
  have i := N.idx Γ b
  have l := (h.up b).renamedP (fun y => v y.1) (fun y => y.2) (hv.up b) i
  refine ((h.renamedP v w hv hw).and (h.order.all
    (fun x j => {v x,j} ∈ (D x).renamed → w x ≤ j) (l.imp ((hw.up b).le i)))).congr ?_
  intro x
  obtain ⟨hm,hl⟩ := (D x).least_spec (v x)
  constructor
  · exact fun ⟨he,he'⟩ => le_antisymm (hl _ he) (he' _ hm)
  · intro e
    rw [← e]
    exact ⟨hm,hl⟩

/-- The actual port rank, including replacement at both ends if appropriate. -/
theorem port_rank (d : Instance) (v w : Fin d.n) :
    (rank (port d.marks {v,w} v)).val =
      if v.val < d.a ∧ d.least v = w then d.n + 8*v.val + 1 else v.val := by
  split
  · next h =>
    let i : Fin d.a := ⟨v.val,h.1⟩
    have hp : d.marks.pick i = {v,w} := by
      change ({v,d.least v} : Finset _) = _
      rw [h.2]
    rw [← hp,show port d.marks (d.marks.pick i) v = new i 1 by
      exact port_pick d.marks i]
    rfl
  · next h =>
    rcases port_cases d.marks {v,w} v with he|⟨i,hi,hp,_⟩
    · rw [he]; rfl
    · exfalso
      apply h
      change d.first i = v at hi
      change ({d.first i,d.least (d.first i)} : Finset _) = {v,w} at hp
      rw [hi] at hp
      refine ⟨by rw [← hi]; exact i.isLt,?_⟩
      have t : d.least v ∈ ({v,w} : Finset _) := by rw [← hp]; simp
      have u : w ∈ ({v,d.least v} : Finset _) := by rw [hp]; simp
      simp only [mem_insert,mem_singleton] at t u
      grind

private theorem Access.portN (h : Access Γ D)
    (v w : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val))
    (hw : N Γ (fun x => (w x).val)) :
    N Γ (fun x => (rank (port (D x).marks {v x,w x} (v x))).val) := by
  have p := (hv.lt h.marksN).and (h.leastP v w hv hw)
  exact (p.ite ((h.order.add ((N.const 8).mul hv)).add (N.const 1)) hv).congr
    fun _ => by rw [port_rank]; congr

private theorem Access.labelN (h : Access Γ D)
    (v : ∀ x, Vertex (Fin (D x).n) (Fin (D x).a))
    (hv : N Γ (fun x => (rank (v x)).val)) :
    N Γ (fun x => (numbering _ _ (v x)).val) := by
  refine ((h.sizeN.sub (N.const 1)).sub hv).congr fun x => ?_
  change (D x).size - 1 - (rank (v x)).val = (rank (v x)).rev.val
  rw [Fin.val_rev]
  unfold Instance.size
  omega

private theorem pairP {b : X → ℕ} (u v i j : ∀ x, Fin (b x))
    (hu : N Γ (fun x => (u x).val)) (hv : N Γ (fun x => (v x).val))
    (hi : N Γ (fun x => (i x).val)) (hj : N Γ (fun x => (j x).val)) :
    P Γ (fun x => ({u x,v x} : Finset _) = {i x,j x}) := by
  refine (((hu.eq hi).and (hv.eq hj)).or ((hu.eq hj).and (hv.eq hi))).congr fun x => ?_
  simp only [Fin.val_inj]
  constructor
  · rintro (⟨h,k⟩|⟨h,k⟩)
    · rw [h,k]
    · rw [h,k,pair_comm]
  · intro e
    have a : u x ∈ ({i x,j x} : Finset _) := by rw [← e]; simp
    have b : v x ∈ ({i x,j x} : Finset _) := by rw [← e]; simp
    have c : i x ∈ ({u x,v x} : Finset _) := by rw [e]; simp
    have d : j x ∈ ({u x,v x} : Finset _) := by rw [e]; simp
    simp only [mem_insert,mem_singleton] at a b c d
    grind

private theorem rotate_val (i : Fin a) :
    (if i.val+1 < a then i.val+1 else 0) = (finRotate a i).val := by
  cases a with
  | zero => exact Fin.elim0 i
  | succ a =>
    split
    · next h => rw [finRotate_of_lt (Nat.lt_of_succ_lt_succ h)]
    · next h =>
      have e : i = Fin.last a := by apply Fin.ext; rw [Fin.val_last]; omega
      rw [e,finRotate_last]; rfl

private theorem Access.blockP (h : Access Γ D)
    (i : ∀ x, Fin (D x).a) (hi : N Γ (fun x => (i x).val))
    (u v : ∀ x, Fin (D x).size) (hu : N Γ (fun x => (u x).val))
    (hv : N Γ (fun x => (v x).val)) :
    P Γ (fun x => ∃ e ∈ block (D x).marks (i x),
      e.image (numbering _ _) = {u x,v x}) := by
  have t := hi.add (N.const 1)
  have j : N Γ (fun x => ((D x).marks.next (i x)).val) := by
    refine ((t.lt h.marksN).ite t (N.const 0)).congr fun x => ?_
    exact Eq.trans (by congr) (rotate_val (i x))
  let z := fun x => old (I := Fin (D x).a) ((D x).marks.mark (i x))
  let f := fun (k : Fin 8) x => new (V := Fin (D x).n) (i x) k
  let g := fun (k : Fin 8) x => new (V := Fin (D x).n) ((D x).marks.next (i x)) k
  have fn (k) := h.labelN (f k) ((h.order.add ((N.const 8).mul hi)).add (N.const k.val))
  have gn (k) := h.labelN (g k) ((h.order.add ((N.const 8).mul j)).add (N.const k.val))
  have first := pairP (fun x => numbering _ _ (z x)) (fun x => numbering _ _ (f 0 x))
    u v (h.labelN z hi) (fn 0) hu hv
  have same (k l) := pairP (fun x => numbering _ _ (f k x)) (fun x => numbering _ _ (f l x))
    u v (fn k) (fn l) hu hv
  have link (k l) := pairP (fun x => numbering _ _ (f k x)) (fun x => numbering _ _ (g l x))
    u v (fn k) (gn l) hu hv
  simp only [block,mem_insert,mem_singleton,or_and_right,exists_or,exists_eq_left,
    image_insert,image_singleton]
  exact first.or <| (same 0 1).or <| (same 0 2).or <| (same 1 5).or <|
    (same 2 3).or <| (same 2 4).or <| (same 3 4).or <| (same 5 6).or <|
    (same 5 7).or <| (same 6 7).or <| (link 6 3).or (link 7 4)

private theorem Access.repP (h : Access Γ D)
    (v w : ∀ x, Fin (D x).n) (hv : N Γ (fun x => (v x).val))
    (hw : N Γ (fun x => (w x).val))
    (i j : ∀ x, Fin (D x).size) (hi : N Γ (fun x => (i x).val))
    (hj : N Γ (fun x => (j x).val)) :
    P Γ (fun x => (rep (D x).marks {v x,w x}).image (numbering _ _) = {i x,j x}) := by
  let f := fun x => port (D x).marks {v x,w x}
  have l := h.labelN (fun x => f x (v x)) (h.portN v w hv hw)
  have r := h.labelN (fun x => f x (w x))
    ((h.portN w v hw hv).congr (fun x => by unfold f; rw [pair_comm]))
  simp only [rep,image_insert,image_singleton]
  exact pairP (fun x => numbering _ _ (f x (v x))) (fun x => numbering _ _ (f x (w x)))
    i j l r hi hj

private theorem output_iff (d : Instance) (u v : Fin d.size) :
    {u,v} ∈ constructed d ↔
      (∃ i j, {i,j} ∈ d.renamed ∧ (rep d.marks {i,j}).image (numbering _ _) = {u,v}) ∨
      ∃ i, ∃ e ∈ block d.marks i, e.image (numbering _ _) = {u,v} := by
  rw [constructed,mem_labeled]
  constructor
  · rintro ⟨f,hf,he⟩
    rcases (mem_graph _).mp hf with ⟨e,hm,rfl⟩ | ⟨i,hi⟩
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (d.renamed_simple _ hm)
      exact Or.inl ⟨i,j,hm,he⟩
    · exact Or.inr ⟨i,f,hi,he⟩
  · rintro (⟨i,j,hm,he⟩ | ⟨i,e,hi,he⟩)
    · exact ⟨_,(mem_graph _).mpr (Or.inl ⟨_,hm,rfl⟩),he⟩
    · exact ⟨_,(mem_graph _).mpr (Or.inr ⟨i,hi⟩),he⟩

private theorem Access.outputP (h : Access Γ D)
    (u v : ∀ x, Fin (D x).size) (hu : N Γ (fun x => (u x).val))
    (hv : N Γ (fun x => (v x).val)) :
    P Γ (fun x => {u x,v x} ∈ constructed (D x)) := by
  let b := fun x => (D x).n
  let c := fun y : Σ x, Fin (b x) => b y.1
  let a := fun x => (D x).a
  have m := h.marksN.ex (fun x i => ∃ e ∈ block (D x).marks i,
      e.image (numbering _ _) = {u x,v x})
    ((h.up a).blockP (fun y => y.2) (N.idx Γ a)
      (fun y => u y.1) (fun y => v y.1) (hu.up a) (hv.up a))
  have e := (h.up b).up c
  have hi := (N.idx Γ b).up c
  have hj := N.idx (Exec.ext Γ b) c
  have he := e.renamedP (fun z => z.1.2) (fun z => z.2) hi hj
  have hr := e.repP (fun z => z.1.2) (fun z => z.2) hi hj
    (fun z => u z.1.1) (fun z => v z.1.1) ((hu.up b).up c) ((hv.up b).up c)
  let r := fun x (i j : Fin (D x).n) => {i,j} ∈ (D x).renamed ∧
    (rep (D x).marks {i,j}).image (numbering _ _) = {u x,v x}
  have t := (h.order.up b).ex (fun y j => r y.1 y.2 j) (he.and hr)
  exact ((h.order.ex (fun x i => ∃ j, r x i j) t).or m).congr fun _ => (output_iff ..).symm

end Program

/-- One fixed closed writer, hence one clocked deterministic one-tape machine.
It receives no marks, component information, graph size field or advice. -/
theorem graph_writer :
    ∃ w : Writer, TM.Prints (TM.emitted w) ∧
      ∀ d : Instance, TM.emitted w (graphBits d.E) = graphBits (constructed d) := by
  let env := fun d : Instance => input (cells d.E)
  let b := fun d : Instance => d.n*d.n
  have hb : N env b := inputSizeN (m := b) (fun d : Instance => cells d.E)
  have r := N.idx env b
  have hn : N env Instance.n :=
    (hb.count (fun d i => i.val*i.val < b d) ((r.mul r).lt (hb.up b))).congr
      fun d => root_count d.n _
  have h : Access env id := ⟨hn,1,fun _ _ => rfl⟩
  let out := fun d : Instance => d.size*d.size
  have ho : N env out := h.sizeN.mul h.sizeN
  obtain ⟨len,hl⟩ := ho
  have i := N.idx env out
  have sz := h.sizeN.up out
  have bitP := (h.up out).outputP (fun y => (finProdFinEquiv.symm y.2).1)
    (fun y => (finProdFinEquiv.symm y.2).2) (i.div sz) (i.mod sz)
  obtain ⟨bit,hbit⟩ := bitP
  refine ⟨⟨len,bit⟩,TM.writer_simulation _,fun d => ?_⟩
  rw [TM.emitted,graphBits,TM.wordEnv_ofFn,Writer.correct]
  change (List.range (len.eval (env d))).map _ = List.ofFn _
  rw [hl]
  apply List.ext_getElem
  · simp [out]
  intro j hj _
  have hj' : j < out d := by simpa using hj
  have eq := hbit ⟨d,⟨j,hj'⟩⟩
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  change decide (bit.eval (Exec.ext env out ⟨d,⟨j,hj'⟩⟩) = 1) =
    cells (constructed d) ⟨j,hj'⟩
  rw [eq]
  simp [cells]

/- An explicit reference sequence. The caller supplies a dictionary order;
its price and the choice of affine coordinates are independent of this writer. -/
section Reference

def blockList {V I : Type} (m : Marks V I) (i : I) :
    List (Finset (Vertex V I)) :=
  let x := new (V := V) i
  let y := new (V := V) (m.next i)
  [{old (m.mark i), x 0}, {x 0, x 1}, {x 0, x 2}, {x 1, x 5},
   {x 2, x 3}, {x 2, x 4}, {x 3, x 4}, {x 5, x 6}, {x 5, x 7}, {x 6, x 7},
   {x 6, y 3}, {x 7, y 4}]

private theorem block_mem {V I : Type} (m : Marks V I) (i : I) (e : Finset (Vertex V I)) :
    e ∈ blockList m i ↔ e ∈ block m i := by
  simp only [blockList,block,List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton]

/-- Type-major: at address `k*a+i`, use shape `k` in the block of mark `i`. -/
def localAt (d : Instance) (p : Fin (12*d.a)) :=
  let z : Fin 12 × Fin d.a := finProdFinEquiv.symm p
  (blockList d.marks z.2)[z.1.val]'(show z.1.val < 12 from z.1.isLt)

private theorem locals_mem (d : Instance) (e : Finset (Vertex (Fin d.n) (Fin d.a))) :
    e ∈ List.ofFn (localAt d) ↔ ∃ i, e ∈ block d.marks i := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨(finProdFinEquiv.symm p : Fin 12 × Fin d.a).2,(block_mem ..).mp ?_⟩
    exact List.getElem_mem _
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((block_mem ..).mpr hi)
    let k : Fin 12 := ⟨j,hj⟩
    refine ⟨finProdFinEquiv (k,i),?_⟩
    simp only [localAt,Equiv.symm_apply_apply,k]

/-- Representatives are sorted by their original endpoints *before* port
substitution, followed by all twelve arithmetic runs of local edges. -/
def referenceEdges (d : Instance) :=
  (((ordered Fin.val d.renamed).map (rep d.marks)) ++ List.ofFn (localAt d)).map
    (fun e => e.image (numbering d.n d.a))

theorem referenceEdges_mem (d : Instance) (e : Finset (Fin d.size)) :
    e ∈ referenceEdges d ↔ e ∈ constructed d := by
  rw [constructed,mem_labeled,referenceEdges,List.mem_map]
  apply exists_congr
  intro f
  rw [List.mem_append,List.mem_map,locals_mem,mem_graph]
  simp only [ordered_mem]

theorem referenceEdges_length (d : Instance) :
    (referenceEdges d).length = (constructed d).card := by
  simp only [referenceEdges,List.length_map,List.length_append,ordered_length,List.length_ofFn,
    Instance.renamed,relabel_card,(constructed_spec d).2.2.2.1]

theorem reference_representative (d : Instance) {e : Finset (Fin d.n)} (h : e ∈ d.renamed) :
    let j := (d.renamed.filter (fun f => before Fin.val f e)).card
    (referenceEdges d)[j]? = some ((rep d.marks e).image (numbering _ _)) := by
  intro j
  have he : (ordered Fin.val d.renamed)[j]? = some e :=
    (ordered_at _ Fin.val_injective _ _ _).mpr ⟨h,rfl⟩
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp he
  rw [referenceEdges,List.getElem?_map,List.getElem?_append_left (by simpa using lt),
    List.getElem?_map,he]
  rfl

theorem reference_local (d : Instance) (p : Fin (12*d.a)) :
    (referenceEdges d)[d.E.card+p.val]? = some ((localAt d p).image (numbering _ _)) := by
  have eq : ((ordered Fin.val d.renamed).map (rep d.marks)).length = d.E.card := by
    rw [List.length_map,ordered_length,Instance.renamed,relabel_card]
  rw [referenceEdges,List.getElem?_map,List.getElem?_append_right (by rw [eq]; omega),
    eq,Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

def reference (d : Instance) (A : List (Finset (CodeBit d.size))) :=
  A.map mono ++ (referenceEdges d).map (edge (code d.size))

theorem reference_spec (d : Instance) (A : List (Finset (CodeBit d.size)))
    (ha : A.toFinset = aux d.size) (nd : A.Nodup) :
    let T := targets (code d.size) (aux d.size) (constructed d)
    (reference d A).toFinset = T ∧ (reference d A).length = base (constructed d) ∧
      (reference d A).Nodup := by
  intro T
  have eq : (reference d A).toFinset = T := by
    ext t
    simp only [T,reference,List.mem_toFinset,List.mem_append,List.mem_map,targets,
      mem_union,mem_image,← ha,referenceEdges_mem]
  have len : (reference d A).length = base (constructed d) := by
    rw [reference,List.length_append,List.length_map,List.length_map,referenceEdges_length,
      ← List.toFinset_card_of_nodup nd,ha]
    rfl
  refine ⟨eq,len,(Multiset.toFinset_card_eq_card_iff_nodup
    (m := Multiset.ofList (reference d A))).mp ?_⟩
  change (reference d A).toFinset.card = (reference d A).length
  rw [eq,len]
  exact (constructed_spec d).2.2.2.2.1

end Reference

#check reference_representative
#check reference_local
#check reference_spec
#print axioms reference_representative
#print axioms reference_local
#print axioms reference_spec

#check selected_iff
#check port_rank
#print axioms port_rank
#check constructed_spec
#check graph_writer
#print axioms selected_iff
#print axioms constructed_spec
#print axioms graph_writer
end Multi.PrismWriter
