import SenderDecoder

/-! The balanced itinerary as a structural decoder program. A designated
pair of variants uses the same two cells in both orientations, even though
its nonzero reflection code can change with the orientation. -/
namespace DepthThree.Sender.Decoder
open Finset Nested Placement A5Data A5Switch Equiv.Perm
noncomputable section

variable {a : ℕ} {chips : List (Chip a)}

/-- One forward copy for each outer reading, indexed as in the decoder.
The row and the column root share variant zero; the shift uses variant one. -/
structure Designation (chips : List (Chip a)) where
  index : Outer a ↪ Fin chips.length
  code : Fin a → Bool → Fin 15
  insertCode : Fin 15
  first : (index (.inl ())).val = 0
  insert_eq : chips.get (index (.inl ())) = fixed (fun s => if s.2 then insertCode.succ else 0)
  variant_eq : ∀ i b, chips.get (index (.inr (i,b))) = variant i (fun e => (code i e).succ) b

namespace Designation
variable (D : Designation chips)

lemma row (i : Fin a) (x : Bits a) : (chips.get (D.index (.inr (i,false)))).r x = x i := by
  rw [D.variant_eq]; rfl

lemma label (i : Fin a) (y : Bits a) : (chips.get (D.index (.inr (i,false)))).y y = !(y i) := by
  rw [D.variant_eq]; simp [variant]

lemma shift (i : Fin a) (s : Setting a) :
    (chips.get (D.index (.inr (i,true)))).p s = if s.1 i then (D.code i s.2).succ else 0 := by
  rw [D.variant_eq]; rfl

lemma flip (s : Setting a) :
    (chips.get (D.index (.inl ()))).p s = if s.2 then D.insertCode.succ else 0 := by
  rw [D.insert_eq]; rfl

lemma shift_enabled (i : Fin a) (s : Setting a) :
    (chips.get (D.index (.inr (i,true)))).p s ≠ 0 ↔ s.1 i = true := by
  rw [D.shift]; simp

lemma flip_enabled (s : Setting a) :
    (chips.get (D.index (.inl ()))).p s ≠ 0 ↔ s.2 = true := by
  rw [D.flip]; simp

end Designation

/-- Neither reflection can be disabled: a single emitted element squares
to the identity, whereas the required product has order five. -/
private lemma codes (h : ℕ) (c : G) (hc : Five c) :
    ∃ p q : Fin 15, emit h p.succ * emit h q.succ = c := by
  have ne (i) : emit h i ≠ c := by
    intro eq
    have sq := emit_sq h i
    rw [eq] at sq
    have ord := orderOf_dvd_iff_pow_eq_one.mpr
      (show (c : Equiv.Perm (Fin 5)) ^ 2 = 1 by rw [pow_two]; exact congrArg Subtype.val sq)
    rw [← lcm_cycleType,hc] at ord
    exact (by decide : ¬(5 : ℕ) ∣ 2) ord
  obtain ⟨p,q,eq⟩ := cycle_cells h c hc
  have hp : p ≠ 0 := by rintro rfl; rw [emit_off,one_mul] at eq; exact ne _ eq
  have hq : q ≠ 0 := by rintro rfl; rw [emit_off,mul_one] at eq; exact ne _ eq
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hp
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hq
  exact ⟨i,j,eq⟩

private def interval (a j d : ℕ) := univ.filter fun i : Fin a => j ≤ i.val ∧ i.val < j + 2^d

private lemma mem_interval {j d : ℕ} {i : Fin a} :
    i ∈ interval a j d ↔ j ≤ i.val ∧ i.val < j + 2^d := by simp [interval]

/-- Keep the forward variant witnesses through every commutator. No
choice of a witness depends on a data string or a logical setting. -/
private theorem balanced_tree (a h d j : ℕ) (c : Bool → G) (hc : ∀ b, Five (c b)) :
    ∃ L : List (Chip a), L.length ≤ 4*(2^d)^2 ∧ Tree h a (interval a j d) c L ∧
      ∀ i ∈ interval a j d, ∃ p : Bool → Fin 15, ∀ b, variant i (fun e => (p e).succ) b ∈ L := by
  induction d generalizing j c with
  | zero =>
    choose p q eq using fun b => codes h _ (hc b)
    rw [← funext eq]
    by_cases hj : j < a
    · let i : Fin a := ⟨j,hj⟩
      have one : interval a j 0 = {i} := by
        ext k; rw [mem_interval,mem_singleton,Fin.ext_iff]; simp only [i,pow_zero]; omega
      rw [one]
      refine ⟨_,le_rfl,Tree.literal i (fun b => (p b).succ) (fun b => (q b).succ),?_⟩
      intro k hk
      rw [mem_singleton.mp hk]
      exact ⟨p,fun b => by cases b <;> simp⟩
    · have empty : interval a j 0 = ∅ := by
        ext k; simp only [mem_interval,notMem_empty,iff_false]; omega
      rw [empty]
      exact ⟨_,by simp,Tree.pad (fun b => (p b).succ) (fun b => (q b).succ),by simp⟩
  | succ d ih =>
    choose u v hu hv eq using fun b => five_comm (c b) (hc b)
    obtain ⟨l,bl,tl,ml⟩ := ih j u hu
    obtain ⟨r,br,tr,mr⟩ := ih (j+2^d) v hv
    have split : interval a j (d+1) = interval a j d ∪ interval a (j+2^d) d := by
      ext i; simp only [mem_union,mem_interval,pow_succ]; omega
    rw [split,← funext eq]
    refine ⟨_,?_,tl.fork tr,?_⟩
    · simp only [List.length_append,List.length_reverse,pow_succ 2 d]
      nlinarith only [bl,br]
    intro i hi
    rcases mem_union.mp hi with left | right
    · obtain ⟨p,hp⟩ := ml i left
      exact ⟨p,fun b => by simp [hp]⟩
    · obtain ⟨p,hp⟩ := mr i right
      exact ⟨p,fun b => by simp [hp]⟩

private theorem designate (p q : Fin 15) (L : List (Chip a))
    (mem : ∀ i : Fin a, ∃ f : Bool → Fin 15, ∀ b, variant i (fun e => (f e).succ) b ∈ L) :
    Nonempty (Designation (insertion p.succ q.succ ++ L)) := by
  choose f hf using mem
  let l := insertion p.succ q.succ ++ L
  choose k hk using fun i b => List.mem_iff_get.mp
    (show variant i (fun e => (f i e).succ) b ∈ l from List.mem_append_right _ (hf i b))
  let pos : Outer a → Fin l.length := Sum.elim (fun _ => ⟨0,by simp [l,insertion]⟩)
    (Function.uncurry k)
  have separate (i b) : pos (.inl ()) ≠ pos (.inr (i,b)) := by
    intro e
    have h := congrArg l.get e
    change fixed (fun s : Setting a => if s.2 then p.succ else 0) = l.get (k i b) at h
    rw [hk] at h
    exact Bool.noConfusion (congrArg (fun z => z.r (fun _ => false)) h)
  have inj : Function.Injective pos := by
    rintro (⟨⟩|⟨i,b⟩) (⟨⟩|⟨j,d⟩) e
    · rfl
    · exact (separate _ _ e).elim
    · exact (separate _ _ e.symm).elim
    · have h : l.get (k i b) = l.get (k j d) := congrArg l.get e
      rw [hk,hk] at h
      have same := congrArg (fun z => z.r (fun t => decide (i = t))) h
      have bit := congrArg (fun z => z.y (fun _ => false)) h
      simp [variant] at same bit
      rw [same,bit]
  exact ⟨⟨⟨pos,inj⟩,f,p,rfl,rfl,hk⟩⟩

/-- The same short list has the structural program certificate and the
public, pairwise distinct occurrences for the decoder. -/
theorem program_itinerary (h : ℕ) (ha : 0 < a) (c : G) (hc : Five c) :
    ∃ chips : List (Chip a), chips.length ≤ 16*a^2+2 ∧ Program h c chips ∧
      Nonempty (Designation chips) := by
  let d := Nat.clog 2 a
  have lo : a ≤ 2^d := Nat.le_pow_clog (by decide : 1 < 2) a
  have hi : 2^d ≤ 2*a := by
    by_cases e : a = 1
    · simp [d,e]
    have le := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < a)
    have dp : 0 < d := by
      by_contra! hl
      rw [Nat.eq_zero_of_le_zero hl,pow_zero] at lo
      omega
    rw [← Nat.sub_add_cancel dp,pow_succ]
    exact (Nat.mul_le_mul_right _ le.le).trans_eq (mul_comm ..)
  let target : Bool → G := fun b => if b then c⁻¹ else c
  have ok : ∀ b, Five (target b) := by
    intro b; unfold target; split
    · exact goodClass_A5.inv_mem _ hc
    · exact hc
  obtain ⟨L,len,tree,mem⟩ := balanced_tree a h d 0 target ok
  have all : interval a 0 d = univ := by ext i; simp only [mem_interval,mem_univ,iff_true]; omega
  rw [all] at tree mem
  obtain ⟨p,q,pq⟩ := codes h c hc
  refine ⟨insertion p.succ q.succ ++ L,?_,⟨p.succ,q.succ,L,rfl,pq,tree⟩,
    designate p q L (fun i => mem i (mem_univ _))⟩
  rw [List.length_append,show (insertion (a := a) p.succ q.succ).length = 2 from rfl]
  nlinarith only [len,Nat.pow_le_pow_left hi 2]

#check program_itinerary
#print axioms program_itinerary
#check Designation.row
#print axioms Designation.row
#check Designation.label
#print axioms Designation.label
#check Designation.shift
#print axioms Designation.shift
#check Designation.flip
#print axioms Designation.flip
#check Designation.shift_enabled
#print axioms Designation.shift_enabled
#check Designation.flip_enabled
#print axioms Designation.flip_enabled

end
end DepthThree.Sender.Decoder
