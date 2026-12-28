module

public import PrismWriterDictionaryAffine
public import PermuteSelector

@[expose] public section
noncomputable section
namespace Multi.PrismWriter.DictionaryOrder
open Classical Finset Lookup

variable {n j k x y w : ℕ} {s : Fin 32}

abbrev Support (n : ℕ) := Finset (CodeBit n)
abbrev Boundary := Fin 256
abbrev Tag := Boundary ⊕ (Boundary × Fin 32)

def block (n j : ℕ) := Blocks.block (fun p : CodeBit n => index p / bits n) j

def mask (n j v : ℕ) :=
  let B := block n j
  (B.attach.filter fun x => v.testBit (B.equivFin x).val).image Subtype.val

theorem block_small (hn : 0 < bits n) (j : ℕ) : (block n j).card ≤ bits n := by
  have inj : Function.Injective (index (n := n)) := by
    rintro ⟨i,a⟩ ⟨l,b⟩ he
    simp only [index] at he
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  exact Blocks.block_card index inj hn j

private theorem mask_exists (A : Support n) (h : A ⊆ block n j) :
    ∃ v < 2^(block n j).card, mask n j v = A := by
  let B := block n j
  let e : B ≃ Fin B.card := B.equivFin
  let W := (univ : Finset (Fin B.card)).filter fun i => (e.symm i).val ∈ A
  obtain ⟨v,hv,_⟩ := binaryAddress id false W
  refine ⟨v.val,v.isLt,?_⟩
  have bit (x : B) : v.val.testBit (B.equivFin x).val = true ↔ x.val ∈ A := by
    simpa [e,binaryCode,W] using (hv (e x) (mem_univ _)).symm
  ext x
  change x ∈ (B.attach.filter fun z => v.val.testBit (B.equivFin z).val).image Subtype.val ↔ _
  simp only [mem_image,mem_filter,mem_attach,true_and,bit]
  exact ⟨by rintro ⟨z,hz,rfl⟩; exact hz,fun hx => ⟨⟨x,h hx⟩,hx,rfl⟩⟩

def Local (A : Support n) : Prop := ∃ j : Boundary, A ⊆ block n j.val

/-- Sorting tags fixes the otherwise unspecified order of blocks and
conditioned pieces. Within a tag sort by mask or least source rank. -/
def serial : Tag → ℕ
  | .inl j => j.val
  | .inr (j,b) => 256 + 32*j.val + b.val

theorem serial_injective : Function.Injective serial := by
  rintro (i|⟨i,b⟩) (j|⟨j,c⟩) he <;> simp only [serial] at he
  · exact congrArg Sum.inl (Fin.ext he)
  · omega
  · omega
  · have eq : i = j := Fin.ext (by omega)
    have eb : b = c := Fin.ext (by omega)
    rw [eq,eb]

def Entry (A : Support n) : Tag → ℕ → Prop
  | .inl j, v => A ⊆ block n j.val ∧ v < 2^(block n j.val).card ∧ mask n j.val v = A
  | .inr (j,b), v => ¬Local A ∧ (∀ i < j.val, ∀ r < n, part n i r ≠ A) ∧
      symbol n j.val v = b ∧ First n j.val v ∧ part n j.val v = A

private theorem through_eq (hw : 0 < bits n) (v : Fin n) (j : ℕ) :
    Blocks.through (fun p => index p / bits n) (code n v) j = part n j v.rev.val := by
  rw [part_eq j hw v.rev,Fin.rev_rev]
  ext p
  simp [Blocks.through]

theorem entry_exists (A : ↥(aux n)) : ∃ t r, Entry A.val t r := by
  by_cases loc : Local A.val
  · obtain ⟨j,hj⟩ := loc
    obtain ⟨v,hv,e⟩ := mask_exists _ hj
    exact ⟨.inl j,v,hj,hv,e⟩
  have hw : 0 < bits n := by
    by_contra! h
    exact loc ⟨0,fun _ _ => by simp [block,Blocks.block,Nat.eq_zero_of_le_zero h]⟩
  have mem := A.property
  let _ : DecidableEq (CodeBit n) := fun x y => propDecidable (x = y)
  simp only [aux,dictionaryOf,Fintype.card_fin,Blocks.family,mem_filter] at mem
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp mem.1
  have lt : i < 256 := mem_range.mp hi
  rcases mem_union.mp hi' with local' | pref
  · exact (loc ⟨⟨i,lt⟩,mem_powerset.mp local'⟩).elim
  obtain ⟨v,_,e⟩ := mem_image.mp pref
  let P := fun j => ∃ r < n, part n j r = A.val
  have ex : ∃ j, P j := ⟨i,v.rev.val,v.rev.isLt,(through_eq hw v i).symm.trans e⟩
  let j : Boundary := ⟨Nat.find ex,lt_of_le_of_lt
    (Nat.find_min' ex (show P i from ⟨v.rev.val,v.rev.isLt,(through_eq hw v i).symm.trans e⟩)) lt⟩
  obtain ⟨r,hr,he⟩ := Nat.find_spec ex
  obtain ⟨u,hu,eq⟩ := first_exists j.val hr
  refine ⟨.inr (j,symbol n j.val u),u,loc,?_,rfl,hu,eq.trans he⟩
  exact fun l hl x hx h => (Nat.find_min ex hl) ⟨x,hx,h⟩

def tag (A : ↥(aux n)) := (entry_exists A).choose
def rank (A : ↥(aux n)) := (entry_exists A).choose_spec.choose

theorem entry (A : ↥(aux n)) : Entry A.val (tag A) (rank A) :=
  (entry_exists A).choose_spec.choose_spec

theorem rank_lt (hn : 2 ≤ n) (A : ↥(aux n)) : rank A < n := by
  have h := entry A
  cases t : tag A with
  | inl j =>
    rw [t] at h
    have le := block_small (n := n) (Nat.log_pos (by decide) hn) j.val
    exact h.2.1.trans_le ((Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_log_le_self 2 (by omega)))
  | inr z =>
    rw [t] at h
    exact h.2.2.2.1.1

def key (A : ↥(aux n)) := serial (tag A) * n + rank A

/-- The dictionary list is defined at every size, including small widths
where a prefix can still be local or agree across successive boundaries. -/
def rows (n : ℕ) := (aux n).attach.toList.mergeSort (fun a b => decide (key a ≤ key b))

def words (n : ℕ) := (rows n).map Subtype.val

theorem mem_rows (A : ↥(aux n)) : A ∈ rows n := by simp [rows]

theorem words_set (n : ℕ) : (words n).toFinset = aux n := by
  ext A
  simp only [words,List.mem_toFinset,List.mem_map]
  exact ⟨by rintro ⟨u,_,rfl⟩; exact u.property,fun h => ⟨⟨A,h⟩,mem_rows _,rfl⟩⟩

theorem words_length (n : ℕ) : (words n).length = (aux n).card := by simp [words,rows]

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList (words n))).mp
  change (words n).toFinset.card = _
  rw [words_set,← words_length]
  rfl

theorem sorted (n : ℕ) : Monotone (key ∘ (rows n).get) := by
  have h := List.pairwise_mergeSort (le := fun a b : ↥(aux n) => decide (key a ≤ key b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun _ _ => le_total _ _)
    (aux n).attach.toList
  intro i j le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact of_decide_eq_true (List.pairwise_iff_get.mp h i j lt)

theorem rank_mono {i l : Fin (rows n).length} (le : i ≤ l)
    (same : tag ((rows n).get i) = tag ((rows n).get l)) :
    rank ((rows n).get i) ≤ rank ((rows n).get l) := by
  have h := sorted n le
  simp only [Function.comp_apply,key,same] at h
  omega

/-- With 128(w+1) positions, there are 128 full blocks and one last
128-coordinate block. Each successive boundary exposes a whole new symbol. -/
theorem cut_gap (hn : 128 ≤ bits n) (lt : j < k) (hk : k ≤ 128) :
    cut n j + 128 ≤ cut n k := by
  have l := Nat.mul_le_mul_right (bits n) (show j+1 ≤ 128 by omega)
  have r := Nat.mul_le_mul_right (bits n) (show j+1+1 ≤ k+1 by omega)
  rw [Nat.succ_mul] at r
  unfold cut length
  omega

theorem final_cut (hn : 128 ≤ bits n) (hj : 128 ≤ j) : cut n j = 32*length n := by
  have l := Nat.mul_le_mul_right (bits n) (show 129 ≤ j+1 by omega)
  unfold cut length
  omega

private theorem new_coordinate (hn : 128 ≤ bits n) (lt : j < k) (hk : k ≤ 128) (x : ℕ) :
    ∃ p ∈ part n k x, cut n j ≤ index p := by
  let i := (cut n j + 31)/32
  have gap := cut_gap hn lt hk
  have b : cut n k ≤ 32*length n := min_le_right .. 
  have hi : i < length n := by unfold i; omega
  let p : CodeBit n := (⟨i,hi⟩,⟨digit n i x,digit_lt ..⟩)
  have d := digit_lt (n := n) i x
  have e : index p = i*32 + digit n i x := rfl
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,rfl,?_⟩,?_⟩ <;> rw [e] <;> unfold i at * <;> omega

theorem part_ne (hn : 128 ≤ bits n) (lt : j < k) (hk : k ≤ 128) (x y : ℕ) :
    part n j x ≠ part n k y := by
  intro h
  obtain ⟨p,hp,le⟩ := new_coordinate hn lt hk y
  rw [← h] at hp
  exact (not_lt_of_ge le) (mem_filter.mp hp).2.2

private theorem nonlocal_part (hn : 128 ≤ bits n) (hj : 0 < j) (lim : j ≤ 128) (x : ℕ) :
    2 ≤ (part n j x).card ∧ ¬Local (part n j x) := by
  obtain ⟨p,hp,le⟩ := new_coordinate hn hj lim x
  have e : cut n 0 = bits n := by unfold cut length; omega
  rw [e] at le
  let q : CodeBit n := (⟨0,by change 0 < length n; unfold length; omega⟩,
    ⟨digit n 0 x,digit_lt ..⟩)
  have qlt : index q < bits n := by
    change 0*32 + digit n 0 x < bits n
    have := digit_lt (n := n) 0 x
    omega
  have hq : q ∈ part n j x := by
    have gap := cut_gap hn hj lim
    exact mem_filter.mpr ⟨mem_univ _,rfl,by omega⟩
  constructor
  · by_contra! h
    have eq := card_le_one.mp (show (part n j x).card ≤ 1 by omega) _ hp _ hq
    rw [eq] at le
    omega
  · rintro ⟨i,sub⟩
    have l : index p / bits n = i.val := (mem_filter.mp (sub hp)).2
    have r : index q / bits n = i.val := (mem_filter.mp (sub hq)).2
    rw [Nat.div_eq_of_lt qlt] at r
    have b : 1 ≤ index p / bits n := (Nat.le_div_iff_mul_le (by omega : 0 < bits n)).mpr
      (by simpa using le)
    omega

theorem part_aux (hn : 128 ≤ bits n) (hj : 0 < j) (lim : j ≤ 128) (hx : x < n) :
    part n j x ∈ aux n := by
  let v : Fin n := ⟨x,hx⟩
  have hw : 0 < bits n := by omega
  have e : Blocks.through (fun p => index p / bits n) (code n v.rev) j = part n j x := by
    rw [through_eq hw,Fin.rev_rev]
  let _ : DecidableEq (CodeBit n) := fun x y => propDecidable (x = y)
  simp only [aux,dictionaryOf,Fintype.card_fin,Blocks.family,mem_filter]
  refine ⟨mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_union.mpr
    (Or.inr (mem_image.mpr ⟨v.rev,mem_univ _,e⟩))⟩,(nonlocal_part hn hj lim x).1,v.rev,?_⟩
  rw [← e]
  exact filter_subset .. 

theorem part_coordinate (hn : 128 ≤ bits n) (j : Boundary) (hj : 0 < j.val)
    (lim : j.val ≤ 128) (hx : First n j.val x) (A : ↥(aux n)) (e : A.val = part n j.val x) :
    tag A = .inr (j,symbol n j.val x) ∧ rank A = x := by
  have h := entry A
  rw [e] at h
  cases t : tag A with
  | inl i =>
    rw [t] at h
    exact ((nonlocal_part hn hj lim x).2 ⟨i,h.1⟩).elim
  | inr z =>
    obtain ⟨i,b⟩ := z
    rw [t] at h
    obtain ⟨_,early,sym,first,eq⟩ := h
    rcases lt_trichotomy i.val j.val with lt|same|gt
    · exact (part_ne hn lt lim _ _ eq).elim
    · have h' := Fin.ext same
      subst i
      have r := first_unique first hx eq
      rw [r] at sym
      exact ⟨by rw [sym],r⟩
    · exact (early j.val gt x hx.1 rfl).elim

/-- Entries belonging to one piece. In a sorted list these form an interval. -/
def InPiece (j : Boundary) (s : Fin 32) (w : ℕ) (A : ↥(aux n)) : Prop :=
  tag A = .inr (j,s) ∧ width n (rank A) = w

theorem inPiece_iff (hn : 128 ≤ bits n) (j : Boundary) (hj : 0 < j.val) (lim : j.val ≤ 128)
    (A : ↥(aux n)) :
    InPiece j s w A ↔ ∃ x, Kept n j.val w s x ∧ A.val = part n j.val x := by
  constructor
  · rintro ⟨t,e⟩
    have h := entry A
    rw [t] at h
    exact ⟨rank A,⟨⟨h.2.2.2.1.1,e,h.2.2.1⟩,h.2.2.2.1⟩,h.2.2.2.2.symm⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨t,r⟩ := part_coordinate hn j hj lim hx.2 A e
    rw [hx.1.2.2] at t
    exact ⟨t,by rw [r,hx.1.2.1]⟩

theorem active (hn : 128 ≤ bits n) {A : ↥(aux n)} {j : Boundary} (ht : tag A = .inr (j,s)) :
    0 < j.val ∧ j.val ≤ 128 := by
  have h := entry A
  rw [ht] at h
  obtain ⟨loc,early,_,hr,eq⟩ := h
  constructor
  · by_contra! e
    apply loc
    refine ⟨0,?_⟩
    rw [← eq]
    intro p hp
    have lt := (mem_filter.mp hp).2.2
    have b : cut n j.val = bits n := by unfold cut length; rw [Nat.eq_zero_of_le_zero e]; omega
    rw [b] at lt
    exact mem_filter.mpr ⟨mem_univ _,Nat.div_eq_of_lt lt⟩
  · by_contra! e
    apply early 128 e _ hr.1
    rw [← eq]
    unfold part
    rw [final_cut hn le_rfl,final_cut hn e.le]

theorem piece_interval (hn : 2 ≤ n) {j : Boundary} {i l r : Fin (rows n).length}
    (il : i ≤ l) (lr : l ≤ r) (hi : InPiece j s w ((rows n).get i))
    (hr : InPiece j s w ((rows n).get r)) : InPiece j s w ((rows n).get l) := by
  have order {p q : Fin (rows n).length} (le : p ≤ q) :
      serial (tag ((rows n).get p)) ≤ serial (tag ((rows n).get q)) := by
    have h := sorted n le
    simp only [Function.comp_apply,key] at h
    by_contra! e
    have b := Nat.mul_le_mul_right n e
    rw [Nat.succ_mul] at b
    have := rank_lt hn ((rows n).get q)
    omega
  have t : tag ((rows n).get l) = .inr (j,s) := by
    apply serial_injective
    exact le_antisymm ((order lr).trans_eq (congrArg serial hr.1))
      ((congrArg serial hi.1).symm.trans_le (order il))
  have x := width_anti (rank_mono il (hi.1.trans t.symm)) (rank_lt hn _)
  have y := width_anti (rank_mono lr (t.trans hr.1.symm)) (rank_lt hn _)
  exact ⟨t,le_antisymm (x.trans_eq hi.2) (hr.2.symm.trans_le y)⟩

/-- In the actual sorted dictionary, each nonempty retained piece occupies
a consecutive run, in increasing binary basis coordinates. -/
theorem piece_order (hn : 128 ≤ bits n) {j : Boundary} {A : ↥(aux n)} (ha : InPiece j s w A) :
    ∃ d f, BasisOrder (Kept n j.val w s) d f ∧
      (∀ i l, i < 2^d → l < 2^d → ∀ p, digit n p (f (i ^^^ l)) =
        digit n p (f 0) ^^^ (digit n p (f i) ^^^ digit n p (f l))) ∧
      ∃ pos : Fin (2^d) → Fin (rows n).length, StrictMono pos ∧
        (∀ i, ((rows n).get (pos i)).val = part n j.val (f i.val)) ∧
        (∀ l, InPiece j s w ((rows n).get l) ↔ ∃ i, pos i = l) ∧
        (∀ i l r, pos i ≤ l → l ≤ pos r → ∃ u, pos u = l) := by
  obtain ⟨hj,lim⟩ := active hn ha.1
  obtain ⟨x,hx,_⟩ := (inPiece_iff hn j hj lim _).mp ha
  obtain ⟨d,f,order,_,_,aff⟩ := retained_basis (n := n) (j := j.val) (s := s) (w := w) ⟨x,hx⟩
  have mem (i : Fin (2^d)) := (order.image _).mpr ⟨i.val,i.isLt,rfl⟩
  let val (i : Fin (2^d)) : ↥(aux n) :=
    ⟨part n j.val (f i.val),part_aux hn hj lim (mem i).1.1⟩
  have atPos (i) := List.mem_iff_get.mp (mem_rows (val i))
  choose pos eq using atPos
  have coord (i) := part_coordinate hn j hj lim (mem i).2 ((rows n).get (pos i))
    (congrArg Subtype.val (eq i))
  have here (i) : InPiece j s w ((rows n).get (pos i)) :=
    (inPiece_iff hn j hj lim _).mpr ⟨_,mem i,congrArg Subtype.val (eq i)⟩
  have onto (l) : InPiece j s w ((rows n).get l) ↔ ∃ i, pos i = l := by
    constructor
    · intro h
      obtain ⟨u,hu,e⟩ := (inPiece_iff hn j hj lim _).mp h
      obtain ⟨i,hi,rfl⟩ := (order.image _).mp hu
      refine ⟨⟨i,hi⟩,?_⟩
      have nd : (rows n).Nodup := List.Nodup.of_map Subtype.val (words_nodup n)
      exact nd.get_inj_iff.mp ((eq _).trans (Subtype.ext e.symm))
    · rintro ⟨i,rfl⟩
      exact here i
  have hn' : 2 ≤ n := by
    by_contra! h
    have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl|rfl <;> simp [bits] at hn
  refine ⟨d,f,order,aff,pos,?_,fun i => congrArg Subtype.val (eq i),onto,?_⟩
  · intro i r lt
    by_contra! e
    have le := rank_mono e ((here r).1.trans (here i).1.symm)
    rw [(coord r).2,(coord i).2] at le
    exact (not_lt_of_ge le) (order.strict i.isLt r.isLt lt)
  · exact fun i l r lo hi => (onto _).mp (piece_interval hn' lo hi (here i) (here r))

#check piece_order
#print axioms piece_order
#check words_set
#check words_nodup
#check active
#check inPiece_iff
#check piece_interval
#print axioms words_set
#print axioms words_nodup
#print axioms active
#print axioms inPiece_iff
#print axioms piece_interval

end Multi.PrismWriter.DictionaryOrder
