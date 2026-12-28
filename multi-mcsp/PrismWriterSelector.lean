module

public import PrismWriter
public import ReferenceSelector
import all ReferenceSelector
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Multi.PrismWriter.Selector
open Finset Classical OrderReversal Prism Lookup Clone Reference

attribute [local instance high] Reference.tableEq

variable {D V : Type} {n N k m a o l s t : ℕ}

/-- This is the exact order, not a permutation chosen to lower the cost.
Addresses outside this interval return zero, including unused addresses. -/
def segment [Fintype D] (m o : ℕ) (L : List (Table D)) : Table (D ⊕ Addr m) :=
  fun b u => ∃ i : Fin L.length, matchBits Sum.inr (binaryCode _ (o+i.val)) b u ∧
    L.get i b (univ.filter fun x => Sum.inl x ∈ u)

section
variable [Fintype D]

theorem segment_append {A B : List (Table D)} (ha : Cost (segment m o A) s)
    (hb : Cost (segment m (o+A.length) B) t) : Cost (segment m o (A ++ B)) (s+t+1) := by
  have eq : segment m o (A ++ B) = either (segment m o A) (segment m (o+A.length) B) := by
    funext b u
    apply propext
    constructor
    · rintro ⟨i,h,g⟩
      have lt : i.val < A.length+B.length := i.isLt.trans_eq List.length_append
      by_cases hi : i.val < A.length
      · exact Or.inl ⟨⟨i.val,hi⟩,h,by simpa only [List.get_eq_getElem,List.getElem_append_left hi] using g⟩
      · have ge := le_of_not_gt hi
        refine Or.inr ⟨⟨i.val-A.length,by omega⟩,?_,?_⟩
        · simpa only [Nat.add_assoc,Nat.add_sub_of_le ge] using h
        · simpa only [List.get_eq_getElem,List.getElem_append_right ge] using g
    · rintro (⟨i,h,g⟩|⟨i,h,g⟩)
      · refine ⟨⟨i.val,by rw [List.length_append]; omega⟩,h,?_⟩
        simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using g
      · refine ⟨⟨A.length+i.val,by rw [List.length_append]; omega⟩,?_,?_⟩
        · simpa only [Nat.add_assoc] using h
        · rw [List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right _ _)]
          have eg : B.get ⟨A.length+i.val-A.length,by simp⟩ = B.get i :=
            congrArg B.get (Fin.ext (Nat.add_sub_cancel_left ..))
          rw [List.get_eq_getElem] at eg
          rwa [eg]
  rw [eq]
  exact combine ha hb Step.disj

theorem segment_address {A : List (Table D)} {f : Fin m → Table D}
    (eq : List.ofFn f = A) (h : Cost (segment m 0 A) s) :
    Fits {address (binaryTag m) f} s := by
  subst A
  have e : segment m 0 (List.ofFn f) = address (binaryTag m) f := by
    funext b u
    simp only [segment,address,List.get_eq_getElem,List.getElem_ofFn,zero_add]
    apply propext
    constructor
    · rintro ⟨i,hi,hf⟩
      let j : Fin m := ⟨i.val,by simpa using i.isLt⟩
      refine ⟨j,by simpa [j,matchBits,binaryTag,Finset.ext_iff] using hi,?_⟩
      exact Eq.mp (congrArg (f j b) (by ext; simp)) hf
    · rintro ⟨i,hi,hf⟩
      refine ⟨⟨i.val,by simp⟩,by simpa [matchBits,binaryTag,Finset.ext_iff] using hi,?_⟩
      exact Eq.mp (congrArg (f i b) (by ext; simp)) hf
  rw [e] at h
  obtain ⟨p,hp,np,ap⟩ := h
  exact ⟨p,hp,np,fun g hg => (mem_singleton.mp hg).symm ▸ ap⟩

omit [Fintype D] in
private theorem cost_le {f : Table D} (h : Cost f s) (le : s ≤ t) : Cost f t := by
  obtain ⟨p,hp,np,ap⟩ := h
  exact ⟨p,hp,np.trans le,ap⟩

private theorem finish {f : Fin l → Table D} (r : Reads m o f s) (lim : o+l ≤ m)
    {A : List (Table D)} (e : List.ofFn f = A) :
    Cost (segment m o A) (s+(2*Nat.clog 2 m+7)) := by
  subst A
  have eq : segment m o (List.ofFn f) = run m o f := by
    funext b u
    simp only [segment,run,hit,row,List.get_eq_getElem,List.getElem_ofFn]
    apply propext
    constructor
    · rintro ⟨i,hi,hf⟩
      exact ⟨⟨i.val,by simpa using i.isLt⟩,hi,hf⟩
    · rintro ⟨i,hi,hf⟩
      exact ⟨⟨i.val,by simp⟩,hi,hf⟩
  rw [eq]
  exact closeRun r lim

/-- Pay the full lookup only on the short run, using a monotone lookup to
translate the address after the dictionary. -/
private theorem shiftedRead (h : Scale k m N) {f : Fin N → Table D} (decode : Reads N 0 f s)
    (v : Fin l → Fin N) (hl : 2 ≤ l) (lim : o+l ≤ m) :
    Reads m o (fun i => f (v i)) (s+(l+unitCost k)+unitCost k) := by
  have hlm : l ≤ m := by omega
  have inner : Scale k l N := ⟨h.large,h.batch,hlm.trans h.mBound,h.nBound,h.pos⟩
  have outer : Scale k m l := ⟨h.large,h.batch,h.mBound,hlm.trans h.mBound,hl⟩
  exact orderedRead outer (directRead inner decode v le_rfl) id monotone_id lim

omit [Fintype D] in
private theorem flagLookup (h : Scale k m N) (pos : Addr m → D) (word : Fin m → Unit → Bool) :
    Fits (univ.image (binaryTable pos word)) (unitCost k) := by
  have hk := h.large
  have hj := h.batch
  have he : 0 < batchWidth k := by unfold batchWidth; omega
  have rate := dyadic_rate (by omega) hk hj h.mBound (show 1 ≤ k+4096 by omega)
  have cost : dyadicBudget k m 1 ≤ unitCost k := by
    have hj1 : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) (by omega)
    have extra := Nat.mul_le_mul_right (2^k) hj1
    have hm := h.mBound
    rw [unitCost,Nat.le_div_iff_mul_le (by omega : 0 < k),Nat.mul_comm,Nat.mul_assoc 1000000]
    rw [Nat.mul_assoc (48*4096+60)] at rate
    omega
  revert pos
  unfold Addr
  rw [← (address_rounding k m).1]
  intro pos
  obtain ⟨p,hp,np,all⟩ := binaryLookup pos word he
  rw [Fintype.card_unit] at np
  exact ⟨p,hp,np.trans ((unpadded_le _ _ _ _ he).trans cost),all⟩

private theorem flagRead (h : Scale k m N) (p : Fin l → Prop) (lim : o+l ≤ m) :
    Reads m o (fun i _ (_ : Finset D) => p i) (unitCost k) := by
  let w := fun (j : Fin m) (_ : Unit) => decide (∃ i, o+i.val = j.val ∧ p i)
  let pos := (Sum.inr : Addr m → W D m)
  obtain ⟨q,hq,nq,hg⟩ := flagLookup h pos w
  refine ⟨binaryTable pos w (),⟨q,hq,nq,hg _ (mem_image_of_mem _ (mem_univ ()))⟩,?_⟩
  intro i b u hu
  let j : Fin m := ⟨o+i.val,by omega⟩
  rw [binaryTable_at pos w () (Nat.le_pow_clog (by decide) m) j hu]
  simp [w,j,Fin.val_inj]
end

private theorem extend_mono (pos : 2 ≤ N) (v : Fin l → Fin N) (p : Fin l → Prop)
    (h : ∀ i j, i ≤ j → p i → p j → v i ≤ v j) :
    ∃ w : Fin l → Fin N, Monotone w ∧ ∀ i, p i → w i = v i := by
  let s := fun i => univ.filter (fun j => p j ∧ j ≤ i)
  let f := fun j => (v j).val
  have bound (i) : (s i).sup f ≤ N-1 := Finset.sup_le fun j _ => by unfold f; omega
  refine ⟨fun i => ⟨(s i).sup f, by have := bound i; omega⟩,?_,?_⟩
  · intro i j hij
    change (s i).sup f ≤ (s j).sup f
    apply Finset.sup_le
    intro r hr
    obtain ⟨hp,le⟩ := (mem_filter.mp hr).2
    exact le_sup (f := f) (mem_filter.mpr ⟨mem_univ _,hp,le.trans hij⟩)
  · intro i hi
    apply Fin.ext
    apply le_antisymm
    · change (s i).sup f ≤ (v i).val
      apply Finset.sup_le
      exact fun j hj => h j i (mem_filter.mp hj).2.2 (mem_filter.mp hj).2.1 hi
    · exact le_sup (f := f) (mem_filter.mpr ⟨mem_univ _,hi,le_rfl⟩)

/-- A bounded number of interleaved monotone subsequences costs only the
monotone lookups and one-bit membership flags, in the given order. -/
private theorem pieceRead {B : Type} [Fintype B] (h : Scale k m N)
    (v : Fin l → Fin N) (c : Fin l → B)
    (hc : ∀ i j, i ≤ j → c i = c j → v i ≤ v j) (lim : o+l ≤ m) :
    Reads m o (fun i => mono (code N (v i).rev ∩ univ))
      (3+Fintype.card B*(3*unitCost k+3)) := by
  let p (z : B) (i : Fin l) : Table (CodeBit N) :=
    fun b u => ¬(c i = z ∧ mono (code N (v i).rev ∩ univ) b u)
  have step (z : B) (_ : z ∈ univ) : Reads m o (p z) (3*unitCost k+2) := by
    obtain ⟨w,hm,he⟩ := extend_mono h.pos v (fun i => c i = z)
      (fun i j le hi hj => hc i j le (hi.trans hj.symm))
    have r := orderedRead h (labelRead N univ) w hm lim
    apply ((flagRead h (fun i => c i = z) lim).and r).not.change (by have := h.bounds.1; omega)
    intro i b u
    by_cases e : c i = z
    · simp only [p,neg,both,he i e]
    · simp [p,neg,both,e]
  exact (allRead univ p step).not.change (by
    rw [card_univ,show 3*unitCost k+2+1 = 3*unitCost k+3 by omega]; omega) (by simp [p,neg])

/-- The ordering of the original vertices and the supplied numbering of the
gadget. No consistency between the incident-edge choices is needed. -/
structure Layout (e : V ≃ Fin n) (M : Marks V (Fin a)) (σ : Vertex V (Fin a) ≃ Fin N) : Prop where
  marked : ∀ i, (e (M.mark i)).val = i.val
  cycle : M.next = finRotate a
  oldRank : ∀ v, (σ (old v)).rev.val = (e v).val
  newRank : ∀ i j, (σ (new i j)).rev.val = n+8*i.val+j.val

/-- A lane is a fixed displacement from the first (smaller) endpoint.
For the comparison graph these are the three layer differences. -/
def Lanes (e : V ≃ Fin n) (E : Finset (Finset V)) (a : ℕ) : Prop :=
  ∀ x y, {x,y} ∈ E → e x < e y → ∃ r : Fin 4, (e y).val = (e x).val + a*r.val

def representatives (e : V ≃ Fin n) (E : Finset (Finset V)) (M : Marks V (Fin a))
    (σ : Vertex V (Fin a) ≃ Fin N) :=
  (ordered (fun v => (e v).val) E).map fun f => edge (code N) ((rep M f).image σ)

private theorem sorted_head {x y : ℕ} (lt : x < y) :
    ∃ tail, ({x,y} : Finset ℕ).sort (· ≤ ·) = x :: tail := by
  let A : Finset ℕ := {x,y}
  have hx : x ∈ A.sort (· ≤ ·) := by simp [A]
  have hs := Finset.sortedLT_sort A
  change ∃ tail, A.sort (· ≤ ·) = x :: tail
  cases e : A.sort (· ≤ ·) with
  | nil => simp [e] at hx
  | cons z t =>
    have hz : z ∈ A := (Finset.mem_sort _).mp (by rw [e]; exact List.mem_cons_self)
    rw [e] at hs hx
    rcases List.mem_cons.mp hx with h|h
    · exact ⟨t,by rw [h]⟩
    · have h' := (List.sortedLT_cons.mp hs).1 x h
      simp only [A,mem_insert,mem_singleton] at hz
      omega

private theorem orderedEnds (e : V ≃ Fin n) {E : Finset (Finset V)} (hs : Graph E) :
    let L := ordered (fun v => (e v).val) E
    ∃ x y : Fin L.length → V, (∀ i, L.get i = {x i,y i}) ∧
      (∀ i, e (x i) < e (y i)) ∧ Monotone (e ∘ x) := by
  intro L
  let key := fun f : Finset V => (f.image (fun v => (e v).val)).sort (· ≤ ·)
  have ends (i : Fin L.length) :
      ∃ x y t, L.get i = {x,y} ∧ e x < e y ∧ key (L.get i) = (e x).val :: t := by
    have he : L.get i ∈ E := (ordered_mem ..).mp (List.get_mem ..)
    obtain ⟨x,y,hxy,hf⟩ := card_eq_two.mp (hs _ he)
    rcases lt_or_gt_of_ne (e.injective.ne hxy) with h|h
    · obtain ⟨t,ht⟩ := sorted_head (Fin.lt_def.mp h)
      exact ⟨x,y,t,hf,h,by simpa only [key,hf,image_insert,image_singleton] using ht⟩
    · rw [pair_comm] at hf
      obtain ⟨t,ht⟩ := sorted_head (Fin.lt_def.mp h)
      exact ⟨y,x,t,hf,h,by simpa only [key,hf,image_insert,image_singleton] using ht⟩
  choose x y t hxy hlt hk using ends
  refine ⟨x,y,hxy,hlt,?_⟩
  have pw : L.Pairwise (fun f g => key f ≤ key g) := by
    have h := List.pairwise_mergeSort (le := fun f g => decide (key f ≤ key g))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _) E.toList
    simp only [decide_eq_true_eq] at h
    exact h
  intro i j le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  have q : key (L.get i) ≤ key (L.get j) := List.pairwise_iff_get.mp pw i j lt
  rw [hk,hk] at q
  change (e (x i)).val ≤ (e (x j)).val
  rcases q.eq_or_lt with he|he
  · exact (List.cons.inj he).1.le
  · rcases List.cons_lt_cons_iff.mp he with h|h
    · exact h.le
    · exact h.1.le

variable {e : V ≃ Fin n} {E : Finset (Finset V)} {M : Marks V (Fin a)}
  {σ : Vertex V (Fin a) ≃ Fin N}

private theorem portClasses (layout : Layout e M σ) (f : Fin l → Finset V) (v : Fin l → V) :
    ∃ c : Fin l → Bool, ∀ i j, e (v i) ≤ e (v j) → c i = c j →
      (σ (port M (f i) (v i))).rev ≤ (σ (port M (f j) (v j))).rev := by
  let r i := (σ (port M (f i) (v i))).rev.val
  have flag (i) : ∃ b : Bool, r i = if b then n+8*(e (v i)).val+1 else (e (v i)).val := by
    rcases port_cases M (f i) (v i) with h|⟨j,hj,_,h⟩
    · refine ⟨false,?_⟩
      unfold r
      rw [h,layout.oldRank]
      rfl
    · refine ⟨true,?_⟩
      unfold r
      rw [h,layout.newRank,← hj,layout.marked]
      rfl
  choose c hc using flag
  refine ⟨c,fun i j le he => ?_⟩
  change r i ≤ r j
  rw [hc,hc,he]
  split <;> omega

private theorem repCost (h : Scale k m N) (layout : Layout e M σ)
    (hs : Graph E) (hl : 2 ≤ E.card) (lim : o+E.card ≤ m)
    (right : (E.card + 4*unitCost k ≤ s) ∨ (Lanes e E a ∧ 33*unitCost k ≤ s)) :
    Cost (segment m o (representatives e E M σ)) (s+11*unitCost k) := by
  let L := ordered (fun v => (e v).val) E
  have len : L.length = E.card := ordered_length ..
  have lim' : o+L.length ≤ m := by omega
  obtain ⟨x,y,ends,lt,sorted⟩ := orderedEnds e hs
  let u := fun i => (σ (port M (L.get i) (x i))).rev
  let v := fun i => (σ (port M (L.get i) (y i))).rev
  obtain ⟨c,hc⟩ := portClasses layout L.get x
  have left := pieceRead h u c (fun i j le eq => hc i j (sorted le) eq) lim'
  have dec := h.bounds.1
  have overhead := h.bounds.2.1
  have r : Reads m o (fun i => mono (code N (v i).rev ∩ univ)) s := by
    rcases right with direct|⟨lanes,small⟩
    · exact (shiftedRead h (labelRead N univ) v (by omega) lim').change
        (by omega) (fun _ _ _ => Iff.rfl)
    have mem (i) : {x i,y i} ∈ E := by
      rw [← ends]
      exact (ordered_mem ..).mp (List.get_mem ..)
    choose d hd using fun i => lanes (x i) (y i) (mem i) (lt i)
    obtain ⟨b,hb⟩ := portClasses layout L.get y
    have piece : ∀ i j, i ≤ j → (d i,b i) = (d j,b j) → v i ≤ v j := by
      intro i j le eq
      apply hb _ _ _ (congrArg Prod.snd eq)
      change (e (y i)).val ≤ (e (y j)).val
      rw [hd,hd,show d i = d j from congrArg Prod.fst eq]
      exact Nat.add_le_add_right (sorted le) _
    exact (pieceRead h v (fun i => (d i,b i)) piece lim').change
      (by simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega)
      (fun _ _ _ => Iff.rfl)
  have eq : List.ofFn (fun i => pairAt (u i) (v i)) = representatives e E M σ := by
    have a : (fun i => pairAt (u i) (v i)) =
        (fun f => edge (code N) ((rep M f).image σ)) ∘ L.get := by
      funext i
      let _ : DecidableEq (Fin a) := fun x y => propDecidable (x = y)
      simp only [Function.comp_apply,pairAt,u,v,Fin.rev_rev,rep]
      rw [show L.get i = _ from ends i,image_insert,image_singleton,image_insert,image_singleton]
    rw [a,← List.map_ofFn,List.ofFn_get]
    rfl
  exact cost_le (finish (pairRead left r) lim' eq)
    (by rw [Fintype.card_bool]; omega)

private def localPair (M : Marks V (Fin a)) (i : Fin a) (r : Fin 12) :
    Vertex V (Fin a) × Vertex V (Fin a) :=
  let x := new (V := V) i
  let y := new (V := V) (M.next i)
  match r.val with
  | 0 => (old (M.mark i),x 0)
  | 1 => (x 0,x 1)
  | 2 => (x 0,x 2)
  | 3 => (x 1,x 5)
  | 4 => (x 2,x 3)
  | 5 => (x 2,x 4)
  | 6 => (x 3,x 4)
  | 7 => (x 5,x 6)
  | 8 => (x 5,x 7)
  | 9 => (x 6,x 7)
  | 10 => (x 6,y 3)
  | _ => (x 7,y 4)

def blockAt (M : Marks V (Fin a)) (p : Fin (12*a)) :=
  let z : Fin 12 × Fin a := finProdFinEquiv.symm p
  (blockList M z.2)[z.1.val]'(show z.1.val < 12 from z.1.isLt)

def locals (M : Marks V (Fin a)) (σ : Vertex V (Fin a) ≃ Fin N) :=
  (List.ofFn (blockAt M)).map fun f => edge (code N) (f.image σ)

private theorem blockAt_eq (i : Fin a) (r : Fin 12) :
    blockAt M (finProdFinEquiv (r,i)) = {(localPair M i r).1,(localPair M i r).2} := by
  simp only [blockAt,Equiv.symm_apply_apply]
  fin_cases r <;> ext v <;> simp [blockList,localPair]

private theorem local_mono (layout : Layout e M σ) {i j : Fin a} (le : i ≤ j)
    (wrap : (i.val+1 < a) ↔ (j.val+1 < a)) (r : Fin 12) :
    (σ (localPair M i r).1).rev ≤ (σ (localPair M j r).1).rev ∧
    (σ (localPair M i r).2).rev ≤ (σ (localPair M j r).2).rev := by
  have nxt : M.next i ≤ M.next j := by
    rw [layout.cycle]
    cases a with
    | zero => exact Fin.elim0 i
    | succ a =>
      by_cases hi : i.val+1 < a+1
      · rw [finRotate_of_lt (Nat.lt_of_succ_lt_succ hi),
          finRotate_of_lt (Nat.lt_of_succ_lt_succ (wrap.mp hi))]
        exact Nat.succ_le_succ le
      · rw [show i = j by omega]
  have oldle : (σ (old (M.mark i))).rev ≤ (σ (old (M.mark j))).rev := by
    rw [Fin.le_def,layout.oldRank,layout.oldRank,layout.marked,layout.marked]
    exact le
  have newle (k : Fin 8) : (σ (new i k)).rev ≤ (σ (new j k)).rev := by
    rw [Fin.le_def,layout.newRank,layout.newRank]; omega
  have nextle (k : Fin 8) : (σ (new (M.next i) k)).rev ≤ (σ (new (M.next j) k)).rev := by
    rw [Fin.le_def,layout.newRank,layout.newRank]; omega
  fin_cases r
  · exact ⟨oldle,newle 0⟩
  · exact ⟨newle 0,newle 1⟩
  · exact ⟨newle 0,newle 2⟩
  · exact ⟨newle 1,newle 5⟩
  · exact ⟨newle 2,newle 3⟩
  · exact ⟨newle 2,newle 4⟩
  · exact ⟨newle 3,newle 4⟩
  · exact ⟨newle 5,newle 6⟩
  · exact ⟨newle 5,newle 7⟩
  · exact ⟨newle 6,newle 7⟩
  · exact ⟨newle 6,nextle 3⟩
  · exact ⟨newle 7,nextle 4⟩

private theorem localCost (h : Scale k m N) (layout : Layout e M σ) (lim : o+12*a ≤ m) :
    Cost (segment m o (locals M σ)) (196*unitCost k) := by
  let z : Fin (12*a) → Fin 12 × Fin a := finProdFinEquiv.symm
  let f := fun p => localPair M (z p).2 (z p).1
  let x := fun p => (σ (f p).1).rev
  let y := fun p => (σ (f p).2).rev
  let c := fun p => ((z p).1,decide ((z p).2.val+1 < a))
  have ord (p q) (le : p ≤ q) (same : c p = c q) : x p ≤ x q ∧ y p ≤ y q := by
    obtain ⟨r,i,ep⟩ : ∃ (r : Fin 12) (i : Fin a), finProdFinEquiv (r,i) = p :=
      ⟨(z p).1,(z p).2,Equiv.apply_symm_apply ..⟩
    obtain ⟨s,j,eq⟩ : ∃ (s : Fin 12) (j : Fin a), finProdFinEquiv (s,j) = q :=
      ⟨(z q).1,(z q).2,Equiv.apply_symm_apply ..⟩
    subst p q
    simp only [c,z,Equiv.symm_apply_apply,Prod.mk.injEq,decide_eq_decide] at same
    obtain ⟨rfl,wrap⟩ := same
    change i.val+a*r.val ≤ j.val+a*r.val at le
    simp only [x,y,f,z,Equiv.symm_apply_apply]
    exact local_mono layout (by omega) wrap r
  have left := pieceRead h x c (fun i j le eq => (ord i j le eq).1) lim
  have right := pieceRead h y c (fun i j le eq => (ord i j le eq).2) lim
  have eq : List.ofFn (fun p => pairAt (x p) (y p)) = locals M σ := by
    rw [locals,List.map_ofFn]
    congr 1
    funext p
    obtain ⟨⟨r,i⟩,rfl⟩ := (finProdFinEquiv : Fin 12 × Fin a ≃ _).surjective p
    simp only [Function.comp_apply,pairAt,x,y,f,z,Equiv.symm_apply_apply,Fin.rev_rev,
      blockAt_eq,image_insert,image_singleton]
  exact cost_le (finish (pairRead left right) lim eq) (by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have := h.bounds.2.1
    omega)

structure Limits (k m N : ℕ) : Prop where
  large : 4096 ≤ k
  batch : 12 * Nat.clog 2 k ≤ k
  mBound : m ≤ 4096 * 2^k
  nBound : N ≤ 4096 * 2^k
  pos : 2 ≤ N

private theorem Limits.scale (h : Limits k m N) : Scale k m N :=
  ⟨h.large,h.batch,h.mBound,h.nBound,h.pos⟩

theorem representative_cost (h : Limits k m N) (layout : Layout e M σ)
    (hs : Graph E) (hl : 2 ≤ E.card) (lim : o+E.card ≤ m) :
    Cost (segment m o (representatives e E M σ)) (E.card+15*unitCost k) :=
  cost_le (repCost h.scale layout hs hl lim (s := E.card+4*unitCost k) (.inl le_rfl)) (by omega)

theorem lane_cost (h : Limits k m N) (layout : Layout e M σ)
    (hs : Graph E) (hl : 2 ≤ E.card) (lim : o+E.card ≤ m) (lanes : Lanes e E a) :
    Cost (segment m o (representatives e E M σ)) (44*unitCost k) :=
  cost_le (repCost h.scale layout hs hl lim (s := 33*unitCost k) (.inr ⟨lanes,le_rfl⟩)) (by omega)

theorem local_cost (h : Limits k m N) (layout : Layout e M σ) (lim : o+12*a ≤ m) :
    Cost (segment m o (locals M σ)) (196*unitCost k) := localCost h.scale layout lim

def columns (A : List (Finset (CodeBit N))) (e : V ≃ Fin n) (E : Finset (Finset V))
    (M : Marks V (Fin a)) (σ : Vertex V (Fin a) ≃ Fin N) :=
  A.map mono ++ (representatives e E M σ ++ locals M σ)

theorem columns_cost (h : Limits k m N) (layout : Layout e M σ)
    (hs : Graph E) (hl : 2 ≤ E.card) (A : List (Finset (CodeBit N)))
    (lim : A.length+E.card+12*a ≤ m) (dict : Cost (segment m 0 (A.map mono)) s)
    {price : ℕ} (choice : price = E.card + 15*unitCost k ∨
      (Lanes e E a ∧ price = 44*unitCost k)) :
    Cost (segment m 0 (columns A e E M σ)) (s+price+196*unitCost k+2) := by
  let off := 0+(A.map mono).length
  have offEq : off = A.length := by simp [off]
  have rep : Cost (segment m off (representatives e E M σ)) price := by
    rcases choice with rfl|⟨lanes,rfl⟩
    · exact representative_cost h layout hs hl (by omega)
    · exact lane_cost h layout hs hl (by omega) lanes
  have len : (representatives e E M σ).length = E.card := by simp [representatives]
  have last := local_cost h layout
    (show off+(representatives e E M σ).length+12*a ≤ m by omega)
  exact cost_le (segment_append dict (segment_append rep last)) (by omega)

theorem writer_layout (d : Instance) : Layout (Equiv.refl (Fin d.n)) d.marks (numbering d.n d.a) := by
  refine ⟨fun _ => rfl,rfl,fun v => ?_,fun i j => ?_⟩
  · exact congrArg Fin.val (Fin.rev_rev (rank (a := d.a) (old v)))
  · exact congrArg Fin.val (Fin.rev_rev (rank (n := d.n) (new i j)))

theorem writer_columns (d : Instance) (A : List (Finset (CodeBit d.size))) :
    reference d A = columns A (Equiv.refl _) d.renamed d.marks (numbering d.n d.a) := by
  simp only [reference,referenceEdges,List.map_append,List.map_map,columns,representatives,locals]
  rfl

private theorem degree_count (d : Instance) : 2*d.E.card = 3*d.n := by
  have h : ∑ v : Fin d.n, #{e ∈ d.E | v ∈ e} = ∑ e ∈ d.E, e.card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_congr (rfl : d.E = d.E) (fun e he => d.simple e he)] at h
  simp [d.cubic] at h
  omega

theorem writer_limits (d : Instance) (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (lo : 2^k ≤ d.n) (hi : d.n < 2^(k+1)) :
    Limits k (base (constructed d)) d.size := by
  have hn : 8 ≤ d.n := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)).trans lo
  have hN : 2 ≤ d.size := by unfold Instance.size; omega
  have bound : d.size ≤ 3*d.n+6 := by unfold Instance.size Instance.a; omega
  have count := degree_count d
  have card := (constructed_spec d).2.2.2.1
  have small := (aux_spec hN).2
  rw [pow_succ] at hi
  refine ⟨hk,hj,?_,by omega,hN⟩
  change (aux d.size).card + (constructed d).card ≤ _
  unfold Instance.a at card
  omega

/-- The exact dictionary-first list printed in `PrismWriter.reference`.
The only separately supplied circuit computes the dictionary segment. -/
theorem writer_cost (d : Instance) (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k)
    (lo : 2^k ≤ d.n) (hi : d.n < 2^(k+1)) (A : List (Finset (CodeBit d.size)))
    (ha : A.toFinset = aux d.size) (nd : A.Nodup)
    (dict : Cost (segment (base (constructed d)) 0 (A.map mono)) s) :
    Cost (segment (base (constructed d)) 0 (reference d A)) (s+3*d.n/2+211*unitCost k+2) := by
  have sz := (constructed_spec d).2.2.2.1
  have count := degree_count d
  have hn := d.pos
  have eq : d.renamed.card = d.E.card := relabel_card ..
  have len : A.length = (aux d.size).card := by rw [← ha,List.toFinset_card_of_nodup nd]
  have lim : A.length + d.renamed.card + 12*d.a ≤ base (constructed d) := by
    change _ ≤ (aux d.size).card + (constructed d).card
    omega
  rw [writer_columns]
  exact cost_le (columns_cost (writer_limits d hk hj lo hi) (writer_layout d) d.renamed_simple
    (by omega) A lim dict (.inl rfl)) (by omega)

#check representative_cost
#check lane_cost
#check local_cost
#check writer_cost
#print axioms representative_cost
#print axioms lane_cost
#print axioms local_cost
#print axioms writer_cost

end Multi.PrismWriter.Selector
