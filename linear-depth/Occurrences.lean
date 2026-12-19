module
public import Experiments

/-! Occurrence advice is decoded by uniqueness, not efficiency: for a given
prefix and advice, any consistent completion yields the same list. Each slot
uses a comparison number, batch number, within-batch index and final answer.
The extra log R bits are absorbed by the polynomial width allowance. -/
@[expose] public section
noncomputable section
namespace JointProbes.Linear
open Separate Finset
open scoped Classical
variable {X Y K : Type} {R s t T b n k L : ℕ} {δ : ℝ} {P : Protocol X Y K R s t}

def number (S : Finset X) (x : X) := if h : x ∈ S then ((Fintype.equivFin S) ⟨x,h⟩).val else 0

theorem in_range {S : Finset X} {x : X} (h : x ∈ S) : number S x < S.card := by
  rw [number,dite_eq_left h]; simpa using ((Fintype.equivFin S) ⟨x,h⟩).isLt

theorem unique {S : Finset X} {x y : X} (h : x ∈ S) (k : y ∈ S) (eq : number S x = number S y) : x=y := by
  rw [number,number,dite_eq_left h,dite_eq_left k] at eq
  exact congrArg Subtype.val ((Fintype.equivFin S).injective (Fin.ext eq))

abbrev Slot (Y : Type) := ℕ × ℕ × ℕ × Y
abbrev Message (X Y K : Type) := K × Transcript X Y × Finset (Slot Y)

def library [Fintype X] [Fintype Y] [Fintype K] (T R s t L : ℕ) : Finset (Message X Y K) :=
  univ.image (fun m : K × Words (X × Y) t × Words (Fin T × Fin R × Fin s × Y) L =>
    (m.1,unpack _ m.2.1,((unpack _ m.2.2).map fun a =>
      (a.1.val,a.2.1.val,a.2.2.1.val,a.2.2.2)).toFinset))

def bits (n T R s : ℕ) := n+2+Nat.clog 2 (T*R*s+1)

theorem library_bound [Fintype X] [Fintype Y] [Fintype K] (hn : 2 ≤ n)
    (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1)) (keys : Fintype.card K ≤ 2^k) :
    (library (X := X) (Y := Y) (K := K) T R s t L).card ≤ 2^(aBits n k t + bits n T R s*L) := by
  apply card_image_le.trans
  rw [card_univ]
  simp only [Words,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,x,y]
  have h : 2^n*2^(n+1)+1 ≤ 2^(3*n) := by
    rw [← pow_add]
    have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+(n+1)+1 ≤ 3*n by omega)
    rw [pow_succ] at c; have := Nat.one_le_two_pow (n := n+(n+1)); omega
  have h' : T*(R*(s*2^(n+1)))+1 ≤ 2^(bits n T R s) := by
    rw [bits,pow_add 2 (n+2)]
    have u := Nat.le_pow_clog (by decide : 1<2) (T*R*s+1)
    apply le_trans _ (Nat.mul_le_mul_left _ u)
    rw [show n+2=n+1+1 by omega,pow_succ 2 (n+1)]
    nlinarith [Nat.one_le_two_pow (n := n+1),Nat.zero_le (T*R*s*2^(n+1))]
  apply (Nat.mul_le_mul keys (Nat.mul_le_mul (Nat.pow_le_pow_left h t) (Nat.pow_le_pow_left h' L))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold aBits; nlinarith

namespace Scheme
variable [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] (d : Scheme P T δ)

def batch (w : Outcome P T) (i r : ℕ) := (d.test w i).next ((d.test w i).hist (d.table w i) r)

theorem seen_iff (w : Outcome P T) (i b : ℕ) (x : X) :
    x ∈ d.seen w i b ↔ ∃ r < b, x ∈ d.batch w i r := by
  induction b with
  | zero => simp [seen,Program.seen]
  | succ b ih =>
    change x ∈ d.seen w i b ∪ d.batch w i b ↔ _
    rw [mem_union,ih]
    constructor
    · rintro (⟨r,h,u⟩|u)
      · exact ⟨r,by omega,u⟩
      · exact ⟨b,by omega,u⟩
    · rintro ⟨r,h,u⟩; rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|l
      · exact Or.inr u
      · exact Or.inl ⟨r,l,u⟩

theorem batch_bound (w : Outcome P T) (i : ℕ) (h : b<R) : (d.batch w i b).card ≤ s := by
  have sub : d.batch w i b ⊆ d.seen w i R := fun x hx => (d.seen_iff ..).mpr ⟨b,h,hx⟩
  exact (card_le_card sub).trans (P.bounded ..)

def first (w : Outcome P T) (b : ℕ) (x : X) :=
  if e : ∃ i, i<T ∧ x ∈ d.seen w i b then Nat.find e else 0

def time (w : Outcome P T) (b : ℕ) (x : X) :=
  if e : ∃ r, r<b ∧ x ∈ d.batch w (d.first w b x) r then Nat.find e else 0

theorem earliest {w : Outcome P T} {i : ℕ} {x : X} (hi : i<T) (h : x ∈ d.seen w i b) :
    d.first w b x ≤ i ∧ d.time w b x < b ∧ x ∈ d.batch w (d.first w b x) (d.time w b x) := by
  have e : ∃ j, j<T ∧ x ∈ d.seen w j b := ⟨i,hi,h⟩
  have a : x ∈ d.seen w (d.first w b x) b := by rw [first,dite_eq_left e]; exact (Nat.find_spec e).2
  have f := (d.seen_iff ..).mp a
  refine ⟨by rw [first,dite_eq_left e]; exact Nat.find_min' e ⟨hi,h⟩,?_⟩
  rw [time,dite_eq_left f]; exact Nat.find_spec f

def slot (w : Outcome P T) (b : ℕ) (x : X) : Slot Y :=
  let i := d.first w b x
  let r := d.time w b x
  (i,r,number (d.batch w i r) x,d.final w.1 x)

def message (w : Outcome P T) (b : ℕ) : Message X Y K :=
  let F := d.final w.1
  (P.winner F,(P.tree (P.winner F)).run F,(d.found w b).image (d.slot w b))

theorem present {w : Outcome P T} {x : X} (h : x ∈ d.found w b) :
    d.first w b x < T ∧ d.time w b x < b ∧ x ∈ d.batch w (d.first w b x) (d.time w b x) := by
  obtain ⟨j,hj,k⟩ := mem_biUnion.mp h
  obtain ⟨_,i,ij,m⟩ := mem_filter.mp k
  have hi := ij.trans_lt (mem_range.mp hj)
  obtain ⟨l,a⟩ := d.earliest hi m
  exact ⟨l.trans_lt hi,a⟩

theorem fits (w : Outcome P T) (hb : b ≤ R) (size : d.count b w ≤ L) :
    d.message w b ∈ library T R s t L := by
  obtain ⟨u,hu⟩ := encode _ (P.short (d.final w.1))
  let S := d.found w b
  let form := fun x : S =>
    let e := d.present x.property
    let i := d.first w b x.val
    let r := d.time w b x.val
    ((⟨i,e.1⟩ : Fin T),(⟨r,e.2.1.trans_le hb⟩ : Fin R),
      (⟨number (d.batch w i r) x.val,(in_range e.2.2).trans_le (d.batch_bound w i (e.2.1.trans_le hb))⟩ : Fin s),
      d.final w.1 x.val)
  obtain ⟨v,hv⟩ := encode (S.attach.toList.map form) (by rw [List.length_map,length_toList,card_attach]; exact size : _ ≤ L)
  refine mem_image.mpr ⟨(P.winner (d.final w.1),u,v),mem_univ _,?_⟩
  simp only [hu,hv,message,List.map_map]
  congr 2
  ext a
  simp only [List.mem_toFinset,List.mem_map,mem_toList,mem_attach,true_and,mem_image]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩
  · rintro ⟨x,h,rfl⟩; exact ⟨⟨x,h⟩,rfl⟩

variable {w u : Outcome P T} {i j r : ℕ}

theorem base_eq (h : prior j w = prior j u) (ij : i≤j) : d.state w.1 i = d.state u.1 i :=
  d.same fun k l => prior_agree h k (l.trans_le ij)

theorem test_eq (h : prior j w = prior j u) (m : d.message w b = d.message u b) (ij : i≤j) :
    d.test w i = d.test u i := by
  have e := congrArg Prod.snd h
  change w.2 = u.2 at e
  have q := congrArg Prod.fst m
  have z := congrArg (fun r => r.2.1) m
  unfold message at q z; dsimp only at q z
  unfold test Stage.survey
  rw [d.base_eq h ij,e,z,q]

theorem old_value (m : d.message w b = d.message u b) (hi : i<T) (hr : r≤b) {x : X}
    (path : x ∈ d.seen w i r) (found : x ∈ d.found w b)
    (earlier : ∀ a < i, ∀ c < b, d.batch w a c = d.batch u a c)
    (same : ∀ c<r, d.batch w i c = d.batch u i c) : d.final w.1 x = d.final u.1 x := by
  have a : x ∈ d.seen w i b := (d.test w i).mono (d.table w i) hr path
  obtain ⟨le,c,hx⟩ := d.earliest hi a
  have aligned : d.batch w (d.first w b x) (d.time w b x) = d.batch u (d.first w b x) (d.time w b x) := by
    rcases le.eq_or_lt with e|e
    · have f : ∃ a, a<b ∧ x ∈ d.batch w (d.first w b x) a := ⟨_,c,hx⟩
      obtain ⟨k,l,q⟩ := (d.seen_iff ..).mp path
      have z : d.time w b x ≤ k := by
        rw [time,dite_eq_left f]; exact Nat.find_min' f ⟨l.trans_le hr,by rw [e]; exact q⟩
      rw [e]; exact same _ (z.trans_lt l)
    · exact earlier _ e _ c
  have eq := congrArg (fun q => q.2.2) m
  change (d.found w b).image (d.slot w b) = (d.found u b).image (d.slot u b) at eq
  obtain ⟨y,hy,z⟩ := mem_image.mp (eq ▸ mem_image_of_mem (d.slot w b) found : d.slot w b x ∈ (d.found u b).image (d.slot u b))
  have g := (d.present hy).2.2
  simp only [slot,Prod.mk.injEq] at z
  obtain ⟨e,f,num,v⟩ := z
  rw [e,f,← aligned] at num g
  have yx := unique g hx num
  subst y; exact v.symm

theorem same_answer (m : d.message w b = d.message u b) (h : prior j w = prior j u)
    (ij : i≤j) (hj : j<T) (hr : r≤b) {x : X} (a : x ∈ d.seen w i r) (z : x ∈ d.seen u i r)
    (earlier : ∀ a < i, ∀ c < b, d.batch w a c = d.batch u a c)
    (same : ∀ c<r, d.batch w i c = d.batch u i c) : d.table w i x = d.table u i x := by
  have hi := ij.trans_lt hj
  have base (o : Outcome P T) (u : x ∈ d.seen o i r) (ne : x ∉ d.found o b) :
      d.final o.1 x = d.baseline o.1 i x :=
    d.unchanged o.1 i hi.le x fun k ik kt dx => ne (mem_biUnion.mpr
      ⟨k,mem_range.mpr kt,mem_filter.mpr ⟨dx,i,ik,(d.test o i).mono (d.table o i) hr u⟩⟩)
  have e : d.final w.1 x = d.final u.1 x := by
    by_cases l : x ∈ d.found w b
    · exact d.old_value m hi hr a l earlier same
    by_cases f : x ∈ d.found u b
    · exact (d.old_value m.symm hi hr z f (fun a e c g => (earlier a e c g).symm)
        (fun c g => (same c g).symm)).symm
    rw [base w a l,base u z f,baseline,baseline,d.base_eq h ij]
  have q := congrArg Prod.snd h
  change w.2 = u.2 at q
  unfold table; rw [d.base_eq h ij,q]; simp only [Stage.patch,e]

theorem identical (m : d.message w b = d.message u b) (h : prior j w = prior j u)
    (hj : j<T) (ij : i≤j) (hr : r≤b) : d.batch w i r = d.batch u i r := by
  induction i using Nat.strong_induction_on generalizing r with
  | ind i prev =>
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have same := fun c (l : c<r) => ih c l (l.le.trans hr)
      have equal := d.test_eq h m ij
      have hist : (d.test w i).hist (d.table w i) r = (d.test w i).hist (d.table u i) r := by
        apply Program.replay
        intro x hx
        have z : x ∈ d.seen u i r := by
          obtain ⟨k,l,g⟩ := (d.seen_iff w i r x).mp hx
          exact (d.seen_iff ..).mpr ⟨k,l,same k l ▸ g⟩
        exact d.same_answer m h ij hj hr hx z (fun a l c g => prev a l (l.le.trans ij) g.le) same
      unfold batch; rw [hist,equal]

def lists (w : Outcome P T) (j b : ℕ) := ((range T).filter (fun i => i ≤ j)).biUnion fun i => d.seen w i (b+1)

def predict (a : Message X Y K) (b j : ℕ) (p : Outcome P T) :=
  if e : ∃ w, prior j w = p ∧ d.message w b = a then d.lists e.choose j b else ∅

theorem list_size (a : Message X Y K) (lt : b<R) (j : ℕ) (p : Outcome P T) :
    (d.predict a b j p).card ≤ T*s := by
  unfold predict; split
  · rename_i e
    have short (i : ℕ) : (d.seen e.choose i (b+1)).card ≤ s :=
      (card_le_card ((d.test e.choose i).mono (d.table e.choose i) lt)).trans (P.bounded ..)
    apply (card_biUnion_le ..).trans
    apply (sum_le_sum (g := fun _ => s) fun i _ => short i).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))
  · simp

theorem predicts (w : Outcome P T) (b : ℕ) (x : X) (hx : x ∈ d.found w (b+1)) :
    ∃ j ∈ range T, x ∈ d.D w.1 j ∧ x ∈ d.predict (d.message w b) b j (prior j w) := by
  obtain ⟨j,hj,g⟩ := mem_biUnion.mp hx
  obtain ⟨dx,i,ij,z⟩ := mem_filter.mp g
  refine ⟨j,hj,dx,?_⟩
  have e : ∃ u, prior j u = prior j w ∧ d.message u b = d.message w b := ⟨w,rfl,rfl⟩
  rw [predict,dite_eq_left e]
  refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (ij.trans_lt (mem_range.mp hj)),ij⟩,?_⟩
  obtain ⟨r,l,a⟩ := (d.seen_iff ..).mp z
  refine (d.seen_iff ..).mpr ⟨r,l,?_⟩
  rw [d.identical e.choose_spec.2 e.choose_spec.1 (mem_range.mp hj) ij (Nat.le_of_lt_succ l)]
  exact a

abbrev Ticket (T s : ℕ) := Fin T × Fin (T*s)

def requests {m : ℕ} (a : Message X Y K) (b : ℕ) (f : Fin m → Ticket T s)
    (j : ℕ) (p : Outcome P T) :=
  (d.predict a b j p).filter fun x =>
    ∃ k, (f k).1.val = j ∧ (f k).2.val = number (d.predict a b j p) x

def multiplicity {m : ℕ} (f : Fin m → Ticket T s) (j : ℕ) := #{k | (f k).1.val = j}

theorem issue {m : ℕ} (w : Outcome P T) (hr : b < R) (size : m ≤ d.count (b+1) w) :
    ∃ f : Fin m → Ticket T s, ∀ j ∈ range T,
      d.process.matchesRows (d.requests (d.message w b) b f) (multiplicity f) j w := by
  obtain ⟨S,subset⟩ := powersetCard_nonempty.mpr size
  obtain ⟨sub,card⟩ := mem_powersetCard.mp subset
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans card)).symm
  let a := d.message w b
  let rows := fun j => d.predict a b j (prior j w)
  let x := fun k => (e k).val
  have row (k : Fin m) : ∃ j : Fin T, x k ∈ d.D w.1 j.val ∧ x k ∈ rows j.val := by
    obtain ⟨j,h,m⟩ := d.predicts w b _ (sub (e k).property)
    exact ⟨⟨j,mem_range.mp h⟩,m⟩
  choose stage good using row
  let f := fun k => (stage k,(⟨number (rows (stage k).val) (x k),
    (in_range (good k).2).trans_le (d.list_size a hr _ _)⟩ : Fin (T*s)))
  refine ⟨f,fun j _ => ?_⟩
  let I := univ.filter fun k => (stage k).val = j
  have eq : d.requests a b f j (prior j w) = I.image x := by
    ext y; rw [requests,mem_filter,mem_image]
    constructor
    · rintro ⟨h,k,l,r⟩
      change (stage k).val = j at l
      subst j
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩,unique (good k).2 h r⟩
    · rintro ⟨k,h,rfl⟩
      have l := (mem_filter.mp h).2
      subst j
      exact ⟨(good k).2,k,rfl,rfl⟩
  change (d.requests a b f j (prior j w)).card = I.card ∧ d.requests a b f j (prior j w) ⊆ d.D w.1 j
  rw [eq]
  refine ⟨card_image_of_injective _ (fun i k h => e.injective (Subtype.ext h)),?_⟩
  intro y hy
  obtain ⟨k,h,rfl⟩ := mem_image.mp hy
  rw [← (mem_filter.mp h).2]; exact (good k).1

omit [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] in
theorem used {m : ℕ} (f : Fin m → Ticket T s) : ∑ j ∈ range T, multiplicity f j = m := by
  rw [show (∑ j ∈ range T, multiplicity f j) =
      (univ.filter (fun k => (f k).1.val ∈ range T)).card from
    sum_card_fiberwise_eq_card_filter univ (range T) (fun k => (f k).1.val)]
  simp

theorem one_batch (hn : 2 ≤ n) (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1))
    (keys : Fintype.card K ≤ 2^k) (hr : b<R) (L m : ℕ) :
    prob d.law (fun w => d.count b w ≤ L ∧ m < d.count (b+1) w) ≤
      (2:ℝ)^(aBits n k t+bits n T R s*L)*(100*(T:ℝ)^2*s*δ)^m := by
  let lib : Finset (Message X Y K × (Fin m → Ticket T s)) := library T R s t L ×ˢ univ
  have le := d.process.multi_tail (by have := d.pos; positivity) d.all_sets lib
    (fun f => d.requests f.1 b f.2) (fun f => multiplicity f.2) m (fun f _ => used f.2)
  have high : prob d.law (fun w => d.count b w ≤ L ∧ m < d.count (b+1) w) ≤
      (lib.card:ℝ)*(100*δ)^m := by
    apply le_trans _ le
    change _ ≤ mass d.law.wt _
    rw [← prob_mass]
    apply prob_mono
    rintro w ⟨l,r⟩
    obtain ⟨f,h⟩ := d.issue w hr r.le
    exact ⟨(d.message w b,f),mem_product.mpr ⟨d.fits w hr.le l,mem_univ _⟩,h⟩
  apply high.trans
  unfold lib
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have bound : ((library (X := X) (Y := Y) (K := K) T R s t L).card:ℝ) ≤
      2^(aBits n k t+bits n T R s*L) := by exact_mod_cast library_bound hn x y keys
  rw [mul_assoc,← mul_pow]
  have eq : (Fintype.card (Ticket T s):ℝ)*(100*δ) = 100*(T:ℝ)^2*s*δ := by
    simp only [Ticket,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]; ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right bound (by have := d.pos; positivity)

include d in
theorem tail_bound (hn : 2 ≤ n) (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1))
    (keys : Fintype.card K ≤ 2^k) (cap : ℕ → ℕ)
    (decay : ∀ i < R, (2:ℝ)^(aBits n k t+bits n T R s*cap i)*(100*(T:ℝ)^2*s*δ)^cap (i+1) ≤ 1/2^n) :
    0.004*((T:ℝ)-t) ≤ cap R + T*(U s t:ℝ)*(R/2^n) := by
  let fail := fun i w => d.count i w ≤ cap i ∧ cap (i+1) < d.count (i+1) w
  have first (w : Outcome P T) (h : cap R < d.count R w) : ∃ i ∈ range R, fail i w := by
    by_contra no
    apply h.not_ge
    suffices ok : ∀ i ≤ R, d.count i w ≤ cap i from ok R le_rfl
    intro i
    induction i with
    | zero =>
      have z : d.found w 0 = ∅ := by
        ext; simp [found,seen,Program.seen]
      rw [count,z,card_empty]; exact fun _ => Nat.zero_le _
    | succ i ih => exact fun l => le_of_not_gt fun a => no ⟨i,mem_range.mpr l,ih (by omega),a⟩
  have t₀ : prob d.law (fun w => cap R < d.count R w) ≤ R/(2:ℝ)^n := by
    rw [prob_mass]
    apply (cover_le _ d.law.pos _ _ fail first).trans
    apply (sum_le_sum (g := fun _ => 1/(2:ℝ)^n) fun i hi =>
      (prob_mass d.law (fail i)).symm.le.trans
        ((d.one_batch hn x y keys (mem_range.mp hi) _ _).trans (decay _ (mem_range.mp hi)))).trans
    rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one]
  apply d.discovery.trans
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t₀ (by positivity)))
  unfold prob
  rw [← Law.scale,← d.law.const (cap R:ℝ),← Law.add]
  apply Law.mono; intro w
  by_cases h : cap R < d.count R w
  · rw [yes h,mul_one]
    have := d.max_count w R
    exact_mod_cast (by omega : d.count R w ≤ cap R+T*U s t)
  · rw [no h,mul_zero,add_zero]; exact_mod_cast le_of_not_gt h

#print axioms issue
#print axioms one_batch
#print axioms tail_bound
#print axioms predicts
#print axioms fits
#print axioms library_bound
end Scheme
end JointProbes.Linear
