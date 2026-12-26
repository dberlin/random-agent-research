module

public import TypicalOrder
public import ReferenceSelector
import all ReferenceSelector

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical OrderReversal Lookup Reference

attribute [local instance high] tableEq

variable {t k : ℕ} {V : Type}

/-- The mark order is already fixed by `shoreMarks`, not by a particular graph.
Extend it to the remaining vertices without changing the order of the cycle. -/
theorem shoreExtension (t : ℕ) : ∃ e : ShoreVertex (2*t) ≃ Fin (12*t),
    ∀ i, (e (shoreMarks t i)).val = i.val := by
  let f := shoreMarks t
  let g := Fin.castLEEmb (show 3*t ≤ 12*t by omega)
  let a := Equiv.ofInjective f f.injective
  let b := Equiv.ofInjective g g.injective
  let d := a.symm.trans b
  have h : Fintype.card ↥(Set.range f)ᶜ = Fintype.card ↥(Set.range g)ᶜ := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,Fintype.card_congr d,shore_vertices,
      Fintype.card_fin]; omega
  obtain ⟨e,he⟩ := (Equiv.Set.compl d).symm (Fintype.equivOfCardEq h)
  refine ⟨e,fun i => ?_⟩
  have hi := he (a i)
  simp only [d,Equiv.trans_apply,Equiv.symm_apply_apply] at hi
  exact congrArg Fin.val hi

/-- Old ranks precede consecutive groups of eight. `rev` converts a rank to
its index in the prepending greedy code. -/
def referenceNumber (e : V ≃ Fin (12*t)) : Vertex V (Fin (3*t)) ≃ Fin (36*t) :=
  ((Equiv.sumCongr e finProdFinEquiv).trans finSumFinEquiv).trans
    ((finCongr (by omega)).trans Fin.revPerm)

def yesNumber (t : ℕ) : YesNumbering t := referenceNumber (shoreExtension t).choose

def noNumber (t : ℕ) : NoNumbering t :=
  referenceNumber (finProdFinEquiv.trans (finCongr (by omega)))

private abbrev Lane := Fin 4 ⊕ Fin 8

private def lane (v : Fin 4 → Fin (3*t) → V) : Lane → Fin (3*t) → Vertex V (Fin (3*t))
  | .inl j, i => old (v j i)
  | .inr j, i => new i j

private def localColumn (σ : Vertex V (Fin (3*t)) ≃ Fin (36*t))
    (v : Fin 4 → Fin (3*t) → V) (g : Table (CodeBit (36*t))) :=
  ∃ x y : Lane, ∃ i, edge (code (36*t)) {σ (lane v x i), σ (lane v y i)} = g ∨
    edge (code (36*t)) {σ (lane v x i), σ (lane v y (finRotate _ i))} = g

/-- A constant number of pairs of monotone rank lists. In particular it is
not necessary to predict which incident edges `arrange` chose to subdivide. -/
private theorem localPacking (h : Scale k (width t) (36*t)) (e : V ≃ Fin (12*t))
    (v : Fin 4 → Fin (3*t) → V) (ordered : ∀ j, Monotone (e ∘ v j)) :
    Easy (width t) (localColumn (referenceNumber e) v) (2220 * unitCost k) := by
  let r (x : Lane) (i : Fin (3*t)) := (referenceNumber e (lane v x i)).rev
  have sorted (x : Lane) : Monotone (r x) := by
    intro i l hil
    have flip (a : Fin (36*t)) : (Fin.revPerm a).rev = a := Fin.rev_rev a
    simp only [r,referenceNumber,Equiv.trans_apply,flip]
    cases x with
    | inl j => exact ordered j hil
    | inr j =>
      change 12*t + (j.val + 8*i.val) ≤ 12*t + (j.val + 8*l.val)
      omega
  let p (d : Lane × Lane) (g : Table (CodeBit (36*t))) :=
    (∃ i, True ∧ pairAt (r d.1 i) (r d.2 i) = g) ∨
    ∃ i, pairAt (r d.1 i) (r d.2 (finRotate _ i)) = g
  have step (d : Lane × Lane) (_ : d ∈ univ) : Easy (width t) (p d) (15*unitCost k+2) :=
    ((easyPairs h (fun _ => True) _ _ ((sorted d.1).monotoneOn _) ((sorted d.2).monotoneOn _)).or
      (easyCyclic h _ _ (sorted d.1) (sorted d.2))).sub (fun _ hg => hg) (by omega)
  apply (easyUnion univ p step).sub
  · rintro g ⟨x,y,i,hg⟩
    refine ⟨(x,y),mem_univ _,?_⟩
    rcases hg with hg | hg
    · exact .inl ⟨i,trivial,by simpa only [r,pairAt,Fin.rev_rev] using hg⟩
    · exact .inr ⟨i,by simpa only [r,pairAt,Fin.rev_rev] using hg⟩
  · simp only [Lane,card_univ,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    have := h.bounds.2.1
    omega

private def column (σ : Vertex V (Fin (3*t)) ≃ Fin (36*t))
    (f : Finset (Vertex V (Fin (3*t)))) := edge (code (36*t)) (f.image σ)

private theorem blockLocal (σ : Vertex V (Fin (3*t)) ≃ Fin (36*t))
    (M : Marks V (Fin (3*t))) (v : Fin 4 → Fin (3*t) → V) (mark : ∀ i, M.mark i = v 0 i)
    (cycle : M.next = finRotate _) (i : Fin (3*t)) {f} (hf : f ∈ block M i) :
    localColumn σ v (column σ f) := by
  let _ : DecidableEq (Fin (3*t)) := fun x y => propDecidable (x = y)
  have same (j l : Fin 8) : localColumn σ v (column σ {new i j,new i l}) :=
    ⟨.inr j,.inr l,i,.inl (by rw [column,image_insert,image_singleton]; rfl)⟩
  have next (j l : Fin 8) : localColumn σ v (column σ {new i j,new (M.next i) l}) :=
    ⟨.inr j,.inr l,i,.inr (by rw [column,cycle,image_insert,image_singleton]; rfl)⟩
  simp only [block,mem_insert,mem_singleton] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.inl 0,.inr 0,i,.inl (by rw [column,mark,image_insert,image_singleton]; rfl)⟩
  · exact same 0 1
  · exact same 0 2
  · exact same 1 5
  · exact same 2 3
  · exact same 2 4
  · exact same 3 4
  · exact same 5 6
  · exact same 5 7
  · exact same 6 7
  · exact next 6 3
  · exact next 7 4

private theorem splitColumn (σ : Vertex V (Fin (3*t)) ≃ Fin (36*t))
    (M : Marks V (Fin (3*t))) (v : Fin 4 → Fin (3*t) → V) (mark : ∀ i, M.mark i = v 0 i)
    (cycle : M.next = finRotate _) {E : Finset (Finset V)} {g}
    (hg : g ∈ targets (code (36*t)) (aux (36*t)) (relabel σ (graph M E))) :
    (g ∈ (aux (36*t)).image mono ∨ localColumn σ v g) ∨
      g ∈ E.image (fun f => column σ (rep M f)) := by
  rcases mem_union.mp hg with a | b
  · exact .inl (.inl a)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp b
  let _ : DecidableEq (Fin (36*t)) := fun x y => propDecidable (x = y)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
  have eq : edge (code (36*t)) (f.image σ) = column σ f :=
    congrArg (edge (code (36*t))) (by ext; simp)
  rw [eq]
  rcases (mem_graph M).mp hf with ⟨e,he,rfl⟩ | ⟨i,hi⟩
  · exact .inr (mem_image_of_mem (fun d => column σ (rep M d)) he)
  · exact .inl (.inr (blockLocal σ M v mark cycle i hi))

private def layers (t : ℕ) (j : Fin 4) (i : Fin (3*t)) := (j,i)

private theorem cliqueLocal (ρ : NoNumbering t) (M : Marks (Fin 4 × Fin (3*t)) (Fin (3*t)))
    (mark : M.mark = cliqueMarks _) {f} (hf : f ∈ cliqueGraph (3*t)) :
    localColumn ρ (layers t) (column ρ (rep M f)) := by
  obtain ⟨⟨x,i⟩,⟨y,j⟩,eq,_,rfl⟩ := mem_cliqueGraph.mp hf
  change i = j at eq
  subst j
  let d : Finset (Fin 4 × Fin (3*t)) := {(x,i),(y,i)}
  have atPort (z : Fin 4) : ∃ l, lane (layers t) l i = port M d (z,i) := by
    rcases port_cases M d (z,i) with h | ⟨j,hj,_,h⟩
    · exact ⟨.inl z,h.symm⟩
    rw [mark] at hj
    have ji : j = i := congrArg Prod.snd hj
    exact ⟨.inr 1,by rw [h,ji]; rfl⟩
  obtain ⟨a,ha⟩ := atPort x
  obtain ⟨b,hb⟩ := atPort y
  refine ⟨a,b,i,.inl ?_⟩
  simp only [ha,hb,column,rep,d,image_insert,image_singleton]

private theorem packNo (h : Scale k (width t) (36*t)) :
    ∃ L₀ : NoOrder (noNumber t), Fits {address (binaryTag (width t)) (fun i => (L₀ i).val)}
      (4100 * unitCost k) := by
  let e : Fin 4 × Fin (3*t) ≃ Fin (12*t) := finProdFinEquiv.trans (finCongr (by omega))
  have sorted (j) : Monotone (e ∘ layers t j) := by
    intro i l hil
    change i.val + 3*t*j.val ≤ l.val + 3*t*j.val
    omega
  have easy := (easyAux h).or (localPacking h e (layers t) sorted)
  let M := arrange (cliqueMarks (3*t)) (cliqueGraph_degree (a := 3*t))
  let T := targets (code (36*t)) (aux (36*t)) (no (noNumber t))
  have card : T.card = width t := (count_targets (code_separates _) (no_structure _).1 _).trans
    (no_width _)
  refine listing card ((easy T ?_ 0 (by omega)).weaken (by have := h.bounds.2.1; omega))
  intro g hg
  rcases splitColumn (noNumber t) M (layers t) (fun _ => rfl) rfl hg with ok | other
  · exact ok
  obtain ⟨f,hf,rfl⟩ := mem_image.mp other
  exact .inr (cliqueLocal _ M rfl hf)

private theorem packYes (h : Scale k (width t) (36*t)) (g : Graphs (2*t)) :
    ∃ L : Fin (width t) ≃ ↥(targets (code (36*t)) (aux (36*t)) (yes (yesNumber t) g)),
      Fits {address (binaryTag (width t)) (fun i => (L i).val)} (18*t + 4100 * unitCost k) := by
  let σ := yesNumber t
  let M := arrange (shoreMarks t) (shore_degree g)
  let T := targets (code (36*t)) (aux (36*t)) (yes σ g)
  let v := fun (_ : Fin 4) => ⇑(shoreMarks t)
  have sorted (j) : Monotone ((shoreExtension t).choose ∘ v j) := by
    intro i l hil
    simpa only [Function.comp_apply,v,Fin.le_def,(shoreExtension t).choose_spec] using
      (show i.val ≤ l.val from hil)
  have easy := (easyAux h).or (localPacking h _ v sorted)
  have card : T.card = width t := (count_targets (code_separates _) (yes_structure _ g).1 _).trans
    (yes_width _ g)
  let A := (shore g).image (fun f => column σ (rep M f))
  have sub : A ⊆ T := by
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    refine mem_union.mpr (.inr (mem_image.mpr ⟨(rep M f).image σ,?_,rfl⟩))
    let _ : DecidableEq (Fin (36*t)) := fun x y => propDecidable (x = y)
    refine mem_image.mpr ⟨rep M f,(mem_graph M).mpr (.inl ⟨f,hf,rfl⟩),?_⟩
    ext; simp
  have lim := (card_le_card sub).trans_eq card
  have first := packEdges h A (by
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (shore_graph g f hf)
    exact ⟨(σ (port M {x,y} x)).rev,(σ (port M {x,y} y)).rev,by simp [pairAt,column,rep]⟩)
    lim
  have tail := easy (T \ A) (by
    intro z hz
    obtain ⟨ht,ha⟩ := mem_sdiff.mp hz
    exact (splitColumn σ M v (fun _ => rfl) rfl ht).resolve_right ha)
    (0+A.card) (by rw [card_sdiff_of_subset sub]; omega)
  have both := first.append tail disjoint_sdiff_self_right
  rw [union_sdiff_of_subset sub] at both
  apply listing card (both.weaken ?_)
  have c : A.card ≤ (shore g).card := card_image_le
  rw [shore_card] at c
  have := h.bounds.2.1
  omega

/-- The lists are fixed once per size (and once per yes graph), before choosing
an error tolerance or a common permutation. No particular order of equal keys
or of the dictionary runs is prescribed by `ReferenceBounds`. -/
theorem referenceLists (t : ℕ) :
    ∃ (L : YesOrders (yesNumber t)) (L₀ : NoOrder (noNumber t)),
      let k := Nat.log 2 (12*t)
      4096 ≤ k → 12*Nat.clog 2 k ≤ k →
      (∀ g, Fits {address (binaryTag (width t)) (fun i => (L g i).val)}
        (18*t + 4100*unitCost k)) ∧
      Fits {address (binaryTag (width t)) (fun i => (L₀ i).val)} (4100*unitCost k) := by
  let k := Nat.log 2 (12*t)
  by_cases ok : 4096 ≤ k ∧ 12*Nat.clog 2 k ≤ k
  · have ht : 0 < t := by
      by_contra! h
      have := ok.1
      simp [k,show t = 0 by omega] at this
    have hi : 12*t < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at hi
    have bound := (aux_spec (show 2 ≤ 36*t by omega)).2
    have h : Scale k (width t) (36*t) := ⟨ok.1,ok.2,by unfold width; omega,by omega,by omega⟩
    choose L hl using packYes h
    obtain ⟨L₀,h₀⟩ := packNo h
    exact ⟨L,L₀,fun _ _ => ⟨hl,h₀⟩⟩
  · obtain ⟨⟨L⟩,⟨L₀⟩⟩ := connected_lists (yesNumber t) (noNumber t)
    exact ⟨L,L₀,fun a b => (ok ⟨a,b⟩).elim⟩

def referenceYes (t : ℕ) : YesOrders (yesNumber t) := (referenceLists t).choose

def referenceNo (t : ℕ) : NoOrder (noNumber t) := (referenceLists t).choose_spec.choose

/-- Finite prices in the reference order, not in an arbitrary permutation. -/
theorem reference_prices (t : ℕ) :
    let k := Nat.log 2 (12*t)
    4096 ≤ k → 12*Nat.clog 2 k ≤ k →
    noPrice (referenceNo t) 1 ≤ 4100*unitCost k ∧
    ∀ g, yesPrice (referenceYes t) g 1 ≤ 18*t + 4100*unitCost k := by
  intro k hk hj
  obtain ⟨hy,hn⟩ := (referenceLists t).choose_spec.choose_spec hk hj
  exact ⟨(scalarPrice_le _ _).mpr hn,fun g => (scalarPrice_le _ _).mpr (hy g)⟩

/-- Both bounds use the very same listings for all tolerances. -/
theorem reference_bounds (η : ℝ) (hη : 0 < η) :
    ∃ T : ℕ, ∀ t ≥ T, ReferenceBounds (referenceYes t) (referenceNo t) (η*t) := by
  obtain ⟨z,hz⟩ := exists_nat_gt (24 / η)
  obtain ⟨K,hK⟩ := uniform_error z
  refine ⟨2^K,?_⟩
  intro t ht
  let k := Nat.log 2 (12*t)
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  obtain ⟨big,batch,small⟩ := hK k hk
  obtain ⟨hy,hn⟩ := (referenceLists t).choose_spec.choose_spec big batch
  have le : (z+4) * (4100*unitCost k) ≤ 24*t := by
    have u := small.trans (Nat.pow_log_le_self 2 (show 12*t ≠ 0 by omega))
    refine (Nat.mul_le_mul_left (z+4) (show 4100*unitCost k ≤ 2*(3102*unitCost k) by omega)).trans ?_
    rw [mul_left_comm]; omega
  have err : (↑(4100*unitCost k : ℕ) : ℝ) ≤ η*t := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < z+4 by positivity)
    have huge := (div_lt_iff₀ hη).mp hz
    have a := (Nat.cast_le (α := ℝ)).mpr le
    push_cast at a ⊢
    rw [← mul_assoc (z+4 : ℝ) η]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith only [huge,hη]) (by positivity))
  refine ⟨fun g => ⟨_,hy g,?_⟩,⟨_,hn,err⟩⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add le_rfl err

/-- Theorem 8 for the fixed packed reference orders. -/
theorem reference_reversal (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, Reversal (referenceYes t) (referenceNo t) (ε*t) :=
  reversal_of_reference referenceYes referenceNo reference_bounds ε hε

#check referenceLists
#check reference_prices
#check reference_bounds
#check reference_reversal
#print axioms referenceLists
#print axioms reference_prices
#print axioms reference_bounds
#print axioms reference_reversal
end Multi.Prism
