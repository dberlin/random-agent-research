module

public import PrismWriterSelector
public import ReferenceLists
import all ReferenceSelector

@[expose] public section
noncomputable section
namespace Multi.PrismWriter.Selector
open Finset Classical OrderReversal Prism Lookup Clone Reference

attribute [local instance high] Reference.tableEq

variable {D V : Type} {n N k m a s t : ℕ}

private theorem list_equiv (A : List D) (S : Finset D) (size : S.card = m)
    (len : A.length = m) (mem : ∀ g, g ∈ A ↔ g ∈ S) :
    ∃ L : Fin m ≃ S, List.ofFn (fun i => (L i).val) = A := by
  let f := fun i : Fin m => A.get (i.cast len.symm)
  let g : Fin m → S := fun i => ⟨f i,(mem _).mp (List.get_mem ..)⟩
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem x.val).mpr x.property)
    exact ⟨i.cast len,Subtype.ext hi⟩
  let L := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨surj,by rw [Fintype.card_fin,Fintype.card_coe,size]⟩)
  refine ⟨L,?_⟩
  apply List.ext_getElem
  · rw [List.length_ofFn,len]
  intro i hi hi'
  rw [List.getElem_ofFn]
  rfl

private theorem block_mem (M : Marks V (Fin a)) (f : Finset (Vertex V (Fin a))) :
    f ∈ List.ofFn (blockAt M) ↔ ∃ i, f ∈ block M i := by
  have same (i) : f ∈ blockList M i ↔ f ∈ block M i := by
    simp only [blockList,block,List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton]
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨(finProdFinEquiv.symm p : Fin 12 × Fin a).2,(same _).mp ?_⟩
    exact List.getElem_mem _
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((same i).mpr hi)
    let r : Fin 12 := ⟨j,hj⟩
    refine ⟨finProdFinEquiv (r,i),?_⟩
    simp only [blockAt,Equiv.symm_apply_apply,r]

private theorem mem_numbered {X Y : Type} [δ : DecidableEq Y] (σ : X ≃ Y)
    (E : Finset (Finset X)) (e : Finset Y) :
    e ∈ relabel σ E ↔ ∃ f ∈ E, f.image σ = e := by
  have eq : δ = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  subst δ
  exact mem_image

private theorem columns_equiv (A : List (Finset (CodeBit N))) (ha : A.toFinset = aux N)
    (nd : A.Nodup) (e : V ≃ Fin n) (E : Finset (Finset V)) (M : Marks V (Fin a))
    (σ : Vertex V (Fin a) ≃ Fin N) (hg : Graph (relabel σ (graph M E)))
    (hc : (relabel σ (graph M E)).card = E.card + 12*a) (hm : base (relabel σ (graph M E)) = m) :
    ∃ L : Fin m ≃ ↥(targets (code N) (aux N) (relabel σ (graph M E))),
      List.ofFn (fun i => (L i).val) = columns A e E M σ := by
  refine list_equiv _ _ ((count_targets (code_separates N) hg _).trans hm) ?_ ?_
  · rw [← hm,base,hc,← ha,List.toFinset_card_of_nodup nd]
    simp [columns,representatives,locals]
  intro g
  simp only [columns,representatives,locals,List.mem_append,List.mem_map,ordered_mem,
    block_mem,targets,mem_union,mem_image,← ha,List.mem_toFinset,mem_numbered,mem_graph]
  apply or_congr Iff.rfl
  constructor
  · rintro (⟨f,hf,rfl⟩|⟨f,hi,rfl⟩)
    · exact ⟨_,⟨_,Or.inl ⟨_,hf,rfl⟩,rfl⟩,rfl⟩
    · exact ⟨_,⟨_,Or.inr hi,rfl⟩,rfl⟩
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rcases hf with ⟨q,hq,rfl⟩|h
    · exact Or.inl ⟨q,hq,rfl⟩
    · exact Or.inr ⟨f,h,rfl⟩

theorem writer_order (d : Instance) (A : List (Finset (CodeBit d.size)))
    (ha : A.toFinset = aux d.size) (nd : A.Nodup) :
    ∃ L : Fin (base (constructed d)) ≃
      ↥(targets (code d.size) (aux d.size) (constructed d)),
      List.ofFn (fun i => (L i).val) = reference d A := by
  rw [writer_columns]
  have hc : (constructed d).card = d.renamed.card + 12*d.a := by
    rw [Instance.renamed,relabel_card]
    exact (constructed_spec d).2.2.2.1
  exact columns_equiv A ha nd (Equiv.refl _) d.renamed d.marks (numbering d.n d.a)
    (constructed_spec d).1 hc rfl

/-- In particular this is an exact selector on the writer's graph, not an
existentially reordered target set. -/
theorem writer_selector (d : Instance) (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (lo : 2^k ≤ d.n) (hi : d.n < 2^(k+1)) (A : List (Finset (CodeBit d.size)))
    (ha : A.toFinset = aux d.size) (nd : A.Nodup)
    (dict : Cost (segment (base (constructed d)) 0 (A.map mono)) s) :
    let m := base (constructed d)
    let T := targets (code d.size) (aux d.size) (constructed d)
    ∃ L : Fin m ≃ T, List.ofFn (fun i => (L i).val) = reference d A ∧
      Fits {address (binaryTag m) (fun i => (L i).val)} (s+3*d.n/2+211*unitCost k+2) ∧
      ∀ L' : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L' i).val)}
        (m+s+3*d.n/2+212*unitCost k+3) := by
  intro m T
  obtain ⟨L,hL⟩ := writer_order d A ha nd
  have price := segment_address hL (writer_cost d hk hj lo hi A ha nd dict)
  refine ⟨L,hL,price,fun L' => ?_⟩
  obtain ⟨p,hp,np,all⟩ := permuted hk hj (writer_limits d hk hj lo hi).mBound L price L'
  exact ⟨p,hp,by omega,all⟩

/-- The layer-major rank is the residue plus the layer times the number of cliques. -/
def cliqueOrder (t : ℕ) : Fin 4 × Fin (3*t) ≃ Fin (12*t) :=
  finProdFinEquiv.trans (finCongr (by omega))

theorem clique_lanes (t : ℕ) : Lanes (cliqueOrder t) (cliqueGraph (3*t)) (3*t) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h lt
  have h' : {(i,r),(j,s)} ∈ cliqueGraph (3*t) := by
    convert h using 1
    ext
    simp
  have hrs : r = s := (pair_mem_cliqueGraph.mp h').1
  subst s
  change r.val + 3*t*i.val < r.val + 3*t*j.val at lt
  have le : i.val ≤ j.val := by
    by_contra! e
    have := Nat.mul_le_mul_left (3*t) e.le
    omega
  refine ⟨⟨j.val-i.val,by omega⟩,?_⟩
  change r.val+3*t*j.val = r.val+3*t*i.val+3*t*(j.val-i.val)
  rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]

/-- No renumbering is necessary when every radius-two minimum is already
in the first part. This also covers graphs needing nonempty padding. -/
theorem fixed_prefix (d : Instance) (low : ∀ i, d.minimum i → i.val < d.a) :
    d.renumber = Equiv.refl _ := by
  let S := univ.filter fun i : Fin d.n => i.val < d.a
  have size : S.card = d.a := by
    unfold S
    rw [Fin.card_filter_val_lt,min_eq_right (by unfold Instance.a; omega)]
  have hsel (i : Fin d.n) : d.selected i ↔ i.val < d.a := by
    change (earlier d.minimum i).card < d.a ↔ _
    constructor
    · intro hi
      by_contra! h
      have hn : ¬d.minimum i := fun hm => not_lt_of_ge h (low i hm)
      have sub : S ⊆ earlier d.minimum i := by
        intro j hj
        have := (mem_filter.mp hj).2
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [key,key,ite_eq_right hn]
        split <;> omega
      have := card_le_card sub
      omega
    · intro hi
      rw [← size]
      apply card_lt_card
      refine ⟨?_,fun sub => (lt_irrefl _) (mem_filter.mp
        (sub (mem_filter.mpr ⟨mem_univ i,hi⟩))).2⟩
      intro j hj
      have le := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases h : d.minimum j
      · exact low _ h
      · rw [key,ite_eq_right h,key] at le
        split at le <;> omega
  apply Equiv.ext
  intro i
  apply Fin.ext
  change (earlier d.selected i).card = i.val
  have eq : earlier d.selected i = univ.filter fun j : Fin d.n => j.val < i.val := by
    apply filter_congr
    intro j _
    unfold key
    simp only [hsel]
    split_ifs <;> omega
  rw [eq,Fin.card_filter_val_lt,min_eq_right i.isLt.le]

def cliqueInput (a : ℕ) (ha : 0 < a) : Instance where
  n := 4*a
  E := relabel finProdFinEquiv (cliqueGraph a)
  pos := by omega
  simple := relabel_simple _ (cliqueGraph_graph _)
  cubic v := by rw [relabel_degree,cliqueGraph_degree]

theorem clique_fixed (ha : 0 < a) : (cliqueInput a ha).renumber = Equiv.refl _ := by
  apply fixed_prefix
  intro i hi
  have eq : (cliqueInput a ha).a = a := by change (4*a+3)/4 = a; omega
  rw [eq]
  obtain ⟨⟨j,r⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin a ≃ Fin (4*a)).surjective i
  let x := finProdFinEquiv (j,r)
  let y := finProdFinEquiv ((0 : Fin 4),r)
  have near : (cliqueInput a ha).near x y := by
    change x = y ∨ {x,y} ∈ relabel finProdFinEquiv (cliqueGraph a)
    rcases cliqueGraph_mark (j,r) with he|he
    · exact Or.inl (congrArg finProdFinEquiv he)
    · exact Or.inr ((mem_numbered finProdFinEquiv (cliqueGraph a) _).mpr
        ⟨_,he,by simp [x,y]⟩)
  have h : x ≤ y := hi x y (Or.inl rfl) near
  exact lt_of_le_of_lt (show x.val ≤ y.val from h) (by
    change r.val+a*0 < a
    simp)

theorem clique_input_lanes (ha : 0 < a) :
    Lanes (Equiv.refl _) (cliqueInput a ha).renamed (cliqueInput a ha).a := by
  have eq : (cliqueInput a ha).a = a := by change (4*a+3)/4 = a; omega
  rw [Instance.renamed,clique_fixed,eq]
  change Lanes (Equiv.refl (Fin (4*a)))
    (relabel (Equiv.refl _) (relabel finProdFinEquiv (cliqueGraph a))) a
  intro x y mem lt
  obtain ⟨f,hf,he⟩ := (mem_numbered (Equiv.refl _) _ _).mp mem
  obtain ⟨g,hg,rfl⟩ := (mem_numbered finProdFinEquiv (cliqueGraph a) _).mp hf
  obtain ⟨⟨i,r⟩,⟨j,s⟩,hrs,_,rfl⟩ := mem_cliqueGraph.mp hg
  change r = s at hrs
  subst s
  let u := finProdFinEquiv (i,r)
  let v := finProdFinEquiv (j,r)
  have e : ({u,v} : Finset _) = {x,y} := by
    ext w
    have h := Finset.ext_iff.mp he w
    simpa [u,v] using h
  have hx : x ∈ ({u,v} : Finset _) := by rw [e]; simp
  have hy : y ∈ ({u,v} : Finset _) := by rw [e]; simp
  simp only [mem_insert,mem_singleton] at hx hy
  have step (i j : Fin 4) (hlt : r.val+a*i.val < r.val+a*j.val) :
      ∃ k : Fin 4, r.val+a*j.val = r.val+a*i.val+a*k.val := by
    have le : i.val ≤ j.val := by
      by_contra! h
      have := Nat.mul_le_mul_left a h.le
      omega
    exact ⟨⟨j.val-i.val,by omega⟩,by
      change _ = r.val+a*i.val+a*(j.val-i.val)
      rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]⟩
  change x.val < y.val at lt
  change ∃ k : Fin 4, y.val = x.val + a*k.val
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (lt_irrefl _ lt).elim
  · exact step i j lt
  · exact step j i lt
  · exact (lt_irrefl _ lt).elim

/-- The specific no graph of the one-tape construction, including its least
neighbour choices. No identification with an existential `arrange` is used. -/
theorem writer_no_cost (ha : 0 < a) (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (lo : 2^k ≤ 4*a) (hi : 4*a < 2^(k+1)) :
    let d := cliqueInput a ha
    ∀ A : List (Finset (CodeBit d.size)), A.toFinset = aux d.size → A.Nodup →
      Cost (segment (base (constructed d)) 0 (A.map mono)) s →
      Cost (segment (base (constructed d)) 0 (reference d A)) (s+240*unitCost k+2) := by
  intro d A cover nd dict
  have sz := (constructed_spec d).2.2.2.1
  have eq : d.renamed.card = d.E.card := relabel_card ..
  have hc : d.E.card = 6*a :=
    (relabel_card finProdFinEquiv (cliqueGraph a)).trans (cliqueGraph_card a)
  have len : A.length = (aux d.size).card := by rw [← cover,List.toFinset_card_of_nodup nd]
  have lim : A.length + d.renamed.card + 12*d.a ≤ base (constructed d) := by
    change _ ≤ (aux d.size).card + (constructed d).card
    omega
  rw [writer_columns,show s+240*unitCost k+2 = s+44*unitCost k+196*unitCost k+2 by omega]
  exact columns_cost (writer_limits d hk hj lo hi) (writer_layout d) d.renamed_simple
    (by omega) A lim dict (.inr ⟨clique_input_lanes ha,rfl⟩)

theorem writer_no_selector (ha : 0 < a) (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (lo : 2^k ≤ 4*a) (hi : 4*a < 2^(k+1)) :
    let d := cliqueInput a ha
    let m := base (constructed d)
    let T := targets (code d.size) (aux d.size) (constructed d)
    ∀ A : List (Finset (CodeBit d.size)), A.toFinset = aux d.size → A.Nodup →
      Cost (segment m 0 (A.map mono)) s →
      ∃ L : Fin m ≃ T, List.ofFn (fun i => (L i).val) = reference d A ∧
        Fits {address (binaryTag m) (fun i => (L i).val)} (s+240*unitCost k+2) := by
  intro d m T A cover nd dict
  obtain ⟨L,hL⟩ := writer_order d A cover nd
  exact ⟨L,hL,segment_address hL (writer_no_cost ha hk hj lo hi A cover nd dict)⟩

private theorem frame (e : V ≃ Fin (12*t)) (M : Marks V (Fin (3*t)))
    (marked : ∀ i, (e (M.mark i)).val = i.val) (cycle : M.next = finRotate _) :
    Layout e M (referenceNumber e) := by
  have flip (a : Fin (36*t)) : (Fin.revPerm a).rev = a := Fin.rev_rev a
  refine ⟨marked,cycle,?_,?_⟩
  · intro v
    simp only [referenceNumber,Equiv.trans_apply,flip]
    rfl
  · intro i j
    simp only [referenceNumber,Equiv.trans_apply,flip]
    change 12*t+(j.val+8*i.val) = _
    omega

def noList (t : ℕ) (A : List (Finset (CodeBit (36*t)))) :=
  columns A (cliqueOrder t) (cliqueGraph (3*t))
    (arrange (cliqueMarks (3*t)) cliqueGraph_degree) (noNumber t)

def yesList (A : List (Finset (CodeBit (36*t)))) (g : Graphs (2*t)) :=
  columns A (shoreExtension t).choose (shore g)
    (arrange (shoreMarks t) (shore_degree g)) (yesNumber t)

theorem lists (t : ℕ) (A : List (Finset (CodeBit (36*t)))) (ha : A.toFinset = aux (36*t))
    (nd : A.Nodup) : ∃ (L : YesOrders (yesNumber t)) (L₀ : NoOrder (noNumber t)),
      (∀ g, List.ofFn (fun i => (L g i).val) = yesList A g) ∧
      List.ofFn (fun i => (L₀ i).val) = noList t A := by
  have yes' (g : Graphs (2*t)) := columns_equiv A ha nd (shoreExtension t).choose (shore g)
    (arrange (shoreMarks t) (shore_degree g)) (yesNumber t) (yes_structure _ _).1
    (by change (yes (yesNumber t) g).card = _; rw [(yes_structure _ _).2.2.2,shore_card]; omega)
    (yes_width _ _)
  choose L hL using yes'
  obtain ⟨L₀,hL₀⟩ := columns_equiv A ha nd (cliqueOrder t) (cliqueGraph (3*t))
    (arrange (cliqueMarks (3*t)) cliqueGraph_degree) (noNumber t) (no_structure _).1
    (by change (no (noNumber t)).card = _; rw [(no_structure _).2.2.2,cliqueGraph_card]; omega)
    (no_width _)
  exact ⟨L,L₀,hL,hL₀⟩

private theorem familyLimits (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (ht : 0 < t) (hi : 12*t < 2^(k+1)) : Limits k (width t) (36*t) := by
  rw [pow_succ] at hi
  have := (aux_spec (show 2 ≤ 36*t by omega)).2
  exact ⟨hk,hj,by unfold width; omega,by omega,by omega⟩

theorem no_list_cost (h : Limits k (width t) (36*t))
    (A : List (Finset (CodeBit (36*t)))) (ha : A.toFinset = aux (36*t)) (nd : A.Nodup)
    (dict : Cost (segment (width t) 0 (A.map mono)) s) :
    Cost (segment (width t) 0 (noList t A)) (s+240*unitCost k+2) := by
  have ht := h.pos
  have len : A.length = (aux (36*t)).card := by rw [← ha,List.toFinset_card_of_nodup nd]
  have layout := frame (cliqueOrder t) (arrange (cliqueMarks (3*t)) cliqueGraph_degree)
    (fun i => by change i.val = _; rfl) rfl
  have cost := columns_cost h layout (cliqueGraph_graph _)
    (by rw [cliqueGraph_card]; omega) A (by rw [cliqueGraph_card]; unfold width; omega)
    dict (.inr ⟨clique_lanes t,rfl⟩)
  rw [show s+240*unitCost k+2 = s+44*unitCost k+196*unitCost k+2 by omega]
  exact cost

theorem yes_list_cost (h : Limits k (width t) (36*t))
    (A : List (Finset (CodeBit (36*t)))) (ha : A.toFinset = aux (36*t)) (nd : A.Nodup)
    (dict : Cost (segment (width t) 0 (A.map mono)) s) (g : Graphs (2*t)) :
    Cost (segment (width t) 0 (yesList A g)) (s+18*t+211*unitCost k+2) := by
  have ht := h.pos
  have len : A.length = (aux (36*t)).card := by rw [← ha,List.toFinset_card_of_nodup nd]
  have layout := frame (shoreExtension t).choose (arrange (shoreMarks t) (shore_degree g))
    (shoreExtension t).choose_spec rfl
  have cost := columns_cost h layout (shore_graph g)
    (by rw [shore_card]; omega) A (by rw [shore_card]; unfold width; omega) dict (.inl rfl)
  rw [show s+18*t+211*unitCost k+2 =
    s+((shore g).card+15*unitCost k)+196*unitCost k+2 by rw [shore_card]; omega]
  exact cost

/-- The dictionary is supplied once per size, never per graph or tolerance. -/
structure Dictionaries where
  words : ∀ t, List (Finset (CodeBit (36*t)))
  covers : ∀ t, (words t).toFinset = aux (36*t)
  nodup : ∀ t, (words t).Nodup

namespace Dictionaries
variable (A : Dictionaries)

def y (t : ℕ) : YesOrders (yesNumber t) := (lists t _ (A.covers t) (A.nodup t)).choose
def z (t : ℕ) : NoOrder (noNumber t) := (lists t _ (A.covers t) (A.nodup t)).choose_spec.choose

theorem order (t : ℕ) :
    (∀ g, List.ofFn (fun i => (A.y t g i).val) = yesList (A.words t) g) ∧
    List.ofFn (fun i => (A.z t i).val) = noList t (A.words t) :=
  (lists t _ (A.covers t) (A.nodup t)).choose_spec.choose_spec

theorem prices (h : Limits k (width t) (36*t))
    (dict : Cost (segment (width t) 0 ((A.words t).map mono)) s) :
    noPrice (A.z t) 1 ≤ s+240*unitCost k+2 ∧
      ∀ g, yesPrice (A.y t) g 1 ≤ s+18*t+211*unitCost k+2 := by
  obtain ⟨hy,hz⟩ := A.order t
  exact ⟨(scalarPrice_le _ _).mpr (segment_address hz
    (no_list_cost h _ (A.covers t) (A.nodup t) dict)),fun g =>
    (scalarPrice_le _ _).mpr (segment_address (hy g)
      (yes_list_cost h _ (A.covers t) (A.nodup t) dict g))⟩

def Sublinear : Prop :=
  ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ t ≥ T, ∃ s : ℕ,
    Cost (segment (width t) 0 ((A.words t).map mono)) s ∧ (s:ℝ) ≤ η*t

theorem bounds (dict : A.Sublinear) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ t ≥ T, ReferenceBounds (A.y t) (A.z t) (η*t) := by
  obtain ⟨B,db⟩ := dict (η/2) (by positivity)
  obtain ⟨z,hz⟩ := exists_nat_gt (24 / η)
  obtain ⟨K,hK⟩ := uniform_error z
  refine ⟨max B (2^K),?_⟩
  intro t ht
  obtain ⟨s,hs,ds⟩ := db t (max_le_iff.mp ht).1
  have ht' := (max_le_iff.mp ht).2
  have pos : 0 < t := lt_of_lt_of_le (by positivity) ht'
  let k := Nat.log 2 (12*t)
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  obtain ⟨big,batch,small⟩ := hK k hk
  have h := familyLimits big batch pos (Nat.lt_pow_succ_log_self (by decide) _)
  have le := small.trans (Nat.pow_log_le_self 2 (show 12*t ≠ 0 by omega))
  have err : (↑(3102*unitCost k : ℕ) : ℝ) ≤ (η/2)*t := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < z+4 by positivity)
    have huge := (div_lt_iff₀ hη).mp hz
    have a := (Nat.cast_le (α := ℝ)).mpr le
    push_cast at a ⊢
    rw [← mul_assoc (z+4 : ℝ) (η/2)]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith only [huge,hη]) (by positivity))
  have unit : 2 ≤ unitCost k := by
    have sm := smallCost big batch
    have sq : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have light (c : ℕ) (hc : c ≤ 240) : (↑(c*unitCost k+2 : ℕ) : ℝ) ≤ (η/2)*t := by
    apply le_trans _ err
    exact Nat.cast_le.mpr (by have := Nat.mul_le_mul_right (unitCost k) hc; omega)
  obtain ⟨hy,hz'⟩ := A.order t
  refine ⟨fun g => ⟨_,segment_address (hy g)
    (yes_list_cost h _ (A.covers t) (A.nodup t) hs g),?_⟩,
    ⟨_,segment_address hz' (no_list_cost h _ (A.covers t) (A.nodup t) hs),?_⟩⟩
  · have u := light 211 (by decide)
    push_cast at u ⊢
    linarith only [u,ds]
  · have u := light 240 (by decide)
    push_cast at u ⊢
    linarith only [u,ds]

theorem reversal (dict : A.Sublinear) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, Reversal (A.y t) (A.z t) (ε*t) :=
  reversal_of_reference A.y A.z (A.bounds dict) ε hε

end Dictionaries

#check writer_selector
#check writer_no_selector
#print axioms writer_no_selector
#check clique_fixed
#check writer_no_cost
#print axioms clique_fixed
#print axioms writer_no_cost
#check no_list_cost
#check yes_list_cost
#check Dictionaries.order
#check Dictionaries.prices
#check Dictionaries.bounds
#check Dictionaries.reversal
#print axioms writer_selector
#print axioms no_list_cost
#print axioms yes_list_cost
#print axioms Dictionaries.order
#print axioms Dictionaries.prices
#print axioms Dictionaries.bounds
#print axioms Dictionaries.reversal

end Multi.PrismWriter.Selector
