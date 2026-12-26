import NestedDeletion

/-! Physical pin budgets for a sender protected for `δ + 2*p + 1` layers.
`δ = 1` means a single left peel before the `p` pairs.  Count all vertices
in each candidate degree band, a conservative bound for its two layers. -/
namespace DepthThree.Sender
open Finset
noncomputable section

variable {W C s p M δ h d : ℕ} {V : Type*} [DecidableEq V]

/-- Parallel pins have separate indices. Only consecutive-layer incidence is
used: the bounds in fact apply to walks of the specified lengths in any graph. -/
structure Wiring (V : Type*) (W : ℕ) where
  src : Fin W → V
  dst : Fin W → V

def pins (f : Fin W → V) (x : V) := (univ.filter fun i => f i = x).card

theorem pins_sum (f : Fin W → V) (X : Finset V) :
    ∑ x ∈ X, pins f x = (univ.filter fun i => f i ∈ X).card :=
  sum_card_fiberwise_eq_card_filter _ _ _

theorem pins_le (f : Fin W → V) (X : Finset V) : ∑ x ∈ X, pins f x ≤ W :=
  (pins_sum f X).le.trans ((card_filter_le ..).trans (by simp))

/-- Select one physical site per occurrence, including repeated reads, in
arbitrary disjoint slots. No assumption of uniform physical fanout. -/
theorem physical_slots {ι : Type*} [Fintype ι] (f : Fin W → V) (slot : ι → Finset V)
    (dis : ∀ i j, i ≠ j → Disjoint (slot i) (slot j))
    (r : ℕ) (pos : 0 < r) (wide : ∀ i, r ≤ (slot i).card) :
    ∃ pick : ι → V, (∀ i, pick i ∈ slot i) ∧ Function.Injective pick ∧
      (∑ x ∈ univ.image pick, pins f x) * r ≤ W := by
  choose pick mem cheap using fun i => exists_min_image (slot i) (pins f)
    (card_pos.mp (pos.trans_le (wide i)))
  have inj : Function.Injective pick := by
    intro i j he
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (mem i) (he.symm ▸ mem j)
  refine ⟨pick,mem,inj,?_⟩
  rw [sum_image inj.injOn, sum_mul]
  refine le_trans ?_ (pins_le f (univ.biUnion slot))
  rw [sum_biUnion (fun i _ j _ ne => dis i j ne)]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ pins f (pick i) * (slot i).card := Nat.mul_le_mul_left _ (wide i)
    _ = ∑ _ ∈ slot i, pins f (pick i) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum (cheap i)

namespace Wiring
variable (G : Wiring V W)

def deg (x : V) := pins G.src x + pins G.dst x
def load (X : Finset V) := ∑ x ∈ X, G.deg x
def band [Fintype V] (lo hi : ℕ) := univ.filter fun x => lo ≤ G.deg x ∧ G.deg x < hi

theorem load_le (X : Finset V) : G.load X ≤ 2*W := by
  unfold load deg
  rw [sum_add_distrib, two_mul]
  exact Nat.add_le_add (pins_le _ _) (pins_le _ _)

variable [Fintype V]
lemma light_band (F : ℕ → ℕ) (grow : ∀ x, x ≤ F x) (b N : ℕ) (npos : 0 < N) :
    ∃ u, b ≤ u ∧ F u ≤ F^[N] b ∧ G.load (G.band u (F u)) * N ≤ 2*W := by
  let a := fun i => F^[i] b
  have step (i : ℕ) : a (i+1) = F (a i) := Function.iterate_succ_apply' ..
  have mono : Monotone a := monotone_nat_of_le_succ fun i => (grow _).trans_eq (step i).symm
  let I := fun i => G.band (a i) (a (i+1))
  have apart {i j : ℕ} (hij : i < j) : Disjoint (I i) (I j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_filter.mp hx).2.2.not_ge ((mono hij).trans (mem_filter.mp hy).2.1)
  have dis : (↑(range N) : Set ℕ).PairwiseDisjoint I := by
    intro i _ j _ ne
    exact (lt_or_gt_of_ne ne).elim apart fun h => (apart h).symm
  obtain ⟨i,hi,mi⟩ := exists_min_image (range N) (fun i => G.load (I i))
    (nonempty_range_iff.mpr npos.ne')
  refine ⟨a i,mono (Nat.zero_le i), (step i).symm.le.trans (mono (mem_range.mp hi)), ?_⟩
  rw [← step]
  calc
    _ = ∑ _ ∈ range N, G.load (I i) := by simp [I, mul_comm]
    _ ≤ ∑ j ∈ range N, G.load (I j) := sum_le_sum mi
    _ = G.load ((range N).biUnion I) := (sum_biUnion dis).symm
    _ ≤ _ := G.load_le _

end Wiring

/-- `A₀(b) = b^C`; one pair uses `b^C` bands, with the whole inner
recurrence run at each *lower* endpoint before taking the next `C`th power. -/
def envelope (C : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b ^ C
  | p+1, b => (fun u => (envelope C p u)^C)^[b^C] b

theorem envelope_ge (cp : 0 < C) (p b : ℕ) : b ≤ envelope C p b := by
  induction p generalizing b with
  | zero => exact Nat.le_self_pow cp.ne' b
  | succ p ih =>
    rw [envelope]
    generalize b^C = j
    induction j with
    | zero => exact le_rfl
    | succ j hj =>
      rw [Function.iterate_succ_apply']
      exact hj.trans ((ih _).trans (Nat.le_self_pow cp.ne' _))

def ceilingWidth (C M δ p s : ℕ) := if δ = 0 then envelope C p s else
  (fun u => (envelope C p u)^C)^[M] s

namespace Wiring
variable (G : Wiring V W)

section
variable [Fintype V]
/-- `f j` bounds earlier small degrees on the left and *later* small
degrees on the right. The final common stop threshold is `(f p ^ C)^C`. -/
structure Bands (C s p M δ : ℕ) where
  f : ℕ → ℕ
  mono : Monotone f
  start : s ≤ f 0
  bound : f p ^ C ≤ ceilingWidth C M δ p s
  single : δ ≠ 0 → G.load (G.band (f 0) ((f p ^ C)^C)) * M ≤ 2*W
  pair : ∀ j < p, G.load (G.band (f (j+1)) ((f p ^ C)^C)) * f j ^ C ≤ 2*W

lemma band_mono {x y z : ℕ} (h : y ≤ z) : G.load (G.band x y) ≤ G.load (G.band x z) := by
  refine sum_le_sum_of_subset fun v hv => ?_
  obtain ⟨_,l,r⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_univ _,l,r.trans_le h⟩

private lemma pairs (cp : 0 < C) (sp : 0 < s) (p : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ f 0 = s ∧ f p ^ C ≤ envelope C p s ∧
      ∀ j < p, G.load (G.band (f (j+1)) ((f p ^ C)^C)) * f j ^ C ≤ 2*W := by
  induction p generalizing s with
  | zero => exact ⟨fun _ => s,monotone_const,rfl,le_rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ p ih =>
    obtain ⟨u,su,top,bill⟩ := G.light_band (fun u => (envelope C p u)^C)
      (fun x => (envelope_ge cp p x).trans (Nat.le_self_pow cp.ne' _)) s (s^C) (by positivity)
    obtain ⟨g,mg,g0,gp,step⟩ := ih (sp.trans_le su)
    let f := fun j : ℕ => if j = 0 then s else g (j-1)
    have suc (j : ℕ) : f (j+1) = g j := by simp [f]
    have mf : Monotone f := by
      apply monotone_nat_of_le_succ
      intro j
      cases j with
      | zero => rw [suc, g0]; exact su
      | succ j => rw [suc, suc (j+1)]; exact mg (Nat.le_succ _)
    have room := gp.trans ((Nat.le_self_pow cp.ne' _).trans top)
    refine ⟨f,mf,rfl,by rw [suc]; exact room,?_⟩
    intro j hj
    rw [suc, suc]
    cases j with
    | zero =>
      rw [g0]
      exact (Nat.mul_le_mul_right _ (G.band_mono (Nat.pow_le_pow_left gp C))).trans bill
    | succ j => rw [suc]; exact step j (by omega)

theorem choose_bands (cp : 0 < C) (sp : 0 < s) (mp : 0 < M) (δ p : ℕ) :
    Nonempty (G.Bands C s p M δ) := by
  by_cases hδ : δ = 0
  · obtain ⟨f,mf,f0,fp,step⟩ := G.pairs cp sp p
    exact ⟨⟨f,mf,f0.ge,by simpa [ceilingWidth,hδ] using fp,
      fun h => (h hδ).elim,step⟩⟩
  obtain ⟨u,su,top,bill⟩ := G.light_band (fun u => (envelope C p u)^C)
    (fun x => (envelope_ge cp p x).trans (Nat.le_self_pow cp.ne' _)) s M mp
  obtain ⟨f,mf,f0,fp,step⟩ := G.pairs cp (sp.trans_le su) p
  refine ⟨⟨f,mf,su.trans_eq f0.symm,?_,?_,step⟩⟩
  · rw [ceilingWidth, ite_eq_right hδ]
    exact fp.trans ((Nat.le_self_pow cp.ne' _).trans top)
  · intro _
    rw [f0]
    exact (Nat.mul_le_mul_right _ (G.band_mono (Nat.pow_le_pow_left fp C))).trans bill

end

/-- Fanout and backward fanin neighborhoods, counting distinct vertices but
charging actual pin multiplicity. -/
def nextSet (X : Finset V) := (univ.filter fun i => G.src i ∈ X).image G.dst
def prevSet (X : Finset V) := (univ.filter fun i => G.dst i ∈ X).image G.src

lemma next_le (X : Finset V) : (G.nextSet X).card ≤ ∑ x ∈ X, pins G.src x := by
  rw [pins_sum]; exact card_image_le
lemma next_load (X : Finset V) : (G.nextSet X).card ≤ G.load X :=
  (G.next_le X).trans (sum_le_sum fun _ _ => Nat.le_add_right ..)
lemma prev_load (X : Finset V) : (G.prevSet X).card ≤ G.load X := by
  refine le_trans ?_ (sum_le_sum (s := X) fun x _ => Nat.le_add_left (pins G.dst x) (pins G.src x))
  rw [pins_sum]; exact card_image_le

lemma light_load (X : Finset V) (b : ℕ) (small : ∀ x ∈ X, G.deg x < b) :
    G.load X ≤ X.card * b := by
  simpa [load] using sum_le_card_nsmul X G.deg b (fun x hx => (small x hx).le)

/-- `anc b i T` goes back `i+1` pins through `i` small internal vertices. -/
def anc (b : ℕ) : ℕ → Finset V → Finset V
  | 0, T => G.prevSet T
  | i+1, T => anc b i ((G.prevSet T).filter fun x => G.deg x < b)

lemma anc_le (b i : ℕ) (T : Finset V) : (G.anc b i T).card ≤ G.load T * b ^ i := by
  induction i generalizing T with
  | zero => simpa [anc] using G.prev_load T
  | succ i ih =>
    rw [anc, pow_succ', ← mul_assoc]
    refine (ih _).trans (Nat.mul_le_mul_right _ ?_)
    exact (G.light_load _ b (fun _ hx => (mem_filter.mp hx).2)).trans
      (Nat.mul_le_mul_right _ ((card_filter_le ..).trans (G.prev_load T)))

/-- Zero-based contacts: index zero is layer one. A stop is counted but does
not pass activity on to its fanout. -/
def hit (X S : Finset V) : ℕ → Finset V
  | 0 => G.nextSet X
  | i+1 => G.nextSet (hit X S i \ S)

lemma cross {X T : Finset V} {x : V} (hx : x ∈ G.nextSet X) (ht : x ∈ T) :
    ∃ y ∈ X, y ∈ G.prevSet T := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨G.src i,(mem_filter.mp hi).2,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩⟩

lemma backtrack {X S : Finset V} (b i : ℕ) (T : Finset V) (x : V)
    (small : ∀ j < i, ∀ y ∈ G.hit X S j \ S, G.deg y < b)
    (hx : x ∈ G.hit X S i) (ht : x ∈ T) : ∃ y ∈ X, y ∈ G.anc b i T := by
  induction i generalizing T x with
  | zero => exact G.cross hx ht
  | succ i ih =>
    rw [hit] at hx
    obtain ⟨y,hy,hp⟩ := G.cross hx ht
    rw [anc]
    exact ih _ y (fun j hj => small j (by omega)) (mem_sdiff.mp hy).1
      (mem_filter.mpr ⟨hp,small i (by omega) y hy⟩)

variable [Fintype V]

namespace Bands
variable {G : Wiring V W} (B : G.Bands C s p M δ)

def width := B.f p ^ C
def stops := univ.filter fun x => B.width ^ C ≤ G.deg x
def medium (i : ℕ) := G.band (B.f i) (B.width ^ C)
def first := if δ = 0 then ∅ else G.prevSet (B.medium 0)
def purge := B.first ∪ (range p).biUnion fun j => G.anc (B.f j) (δ+j) (B.medium (j+1))
def contacts (X : Finset V) := (range (δ+2*p+1)).biUnion (G.hit X B.stops)

lemma base (i : ℕ) : s ≤ B.f i := B.start.trans (B.mono (Nat.zero_le _))

theorem stop_bill : B.stops.card * B.width ^ C ≤ 2*W := by
  calc
    _ = ∑ _ ∈ B.stops, B.width ^ C := by simp
    _ ≤ G.load B.stops := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ _ := G.load_le _

lemma first_bill (mp : 0 < M) : B.first.card ≤ 2*W / M := by
  by_cases hδ : δ = 0
  · simp [first,hδ]
  rw [first,ite_eq_right hδ]
  exact (G.prev_load _).trans ((Nat.le_div_iff_mul_le mp).mpr (B.single hδ))

/-- Each medium bill pays at most `h` powers of the *starting* endpoint,
leaving `d` powers of the previous sender width for the final estimate. -/
lemma amplified (sp : 0 < s) (c : h + d ≤ C) (j : ℕ) (hj : j < p) (i : ℕ) (hi : i ≤ h) :
    G.load (B.medium (j+1)) * B.f j ^ i * s ^ d ≤ 2*W := by
  have bp := sp.trans_le (B.base j)
  rw [mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ ?_) (B.pair j hj)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (B.base j) d)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right bp (by omega)

theorem purge_bill (sp : 0 < s) (mp : 0 < M) (c : h+d ≤ C) (depth : δ+2*p+1 ≤ h) :
    B.purge.card ≤ 2*W/M + p*(2*W/s^d) := by
  refine (card_union_le ..).trans (Nat.add_le_add (B.first_bill mp) (card_biUnion_le.trans ?_))
  calc
    _ ≤ ∑ _ ∈ range p, 2*W/s^d := by
      refine sum_le_sum fun j hj => (G.anc_le _ _ _).trans
        ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
      have lt := mem_range.mp hj
      exact B.amplified sp c j lt _ (by omega)
    _ = _ := by simp

/-- Induct on the first nonsmall vertex. Deletions are of physical ancestors;
a gate reached through a stopped path is not charged as a live sender. -/
lemma left_small (parity : δ ≤ 1) {X : Finset V} (safe : Disjoint X B.purge)
    (i : ℕ) (hi : i < δ+p) (x : V) (hx : x ∈ G.hit X B.stops i \ B.stops) :
    G.deg x < B.f (i+1-δ) := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    obtain ⟨hit,nstop⟩ := mem_sdiff.mp hx
    by_contra! lo
    have med : x ∈ B.medium (i+1-δ) := mem_filter.mpr ⟨mem_univ _,lo,lt_of_not_ge
      (fun ge => nstop (mem_filter.mpr ⟨mem_univ _,ge⟩))⟩
    by_cases single : i < δ
    · have i0 : i = 0 := by omega
      subst i
      rw [show 0+1-δ = 0 by omega] at med
      obtain ⟨y,hy,prev⟩ := G.cross hit med
      apply disjoint_left.mp safe hy
      exact mem_union_left _ (by simpa [first,show δ ≠ 0 by omega] using prev)
    let j := i-δ
    rw [show i+1-δ = j+1 by unfold j; omega] at med
    have small (a : ℕ) (ha : a < i) (v : V) (hv : v ∈ G.hit X B.stops a \ B.stops) :
        G.deg v < B.f j :=
      (ih a ha (by omega) v hv).trans_le (B.mono (by unfold j; omega))
    obtain ⟨y,hy,prev⟩ := G.backtrack (B.f j) i _ x small hit med
    apply disjoint_left.mp safe hy
    apply mem_union_right
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (by unfold j; omega),?_⟩
    rw [show δ+j = i by unfold j; omega]
    exact prev

lemma left_count (parity : δ ≤ 1) {X : Finset V} (safe : Disjoint X B.purge)
    (i : ℕ) (hi : i ≤ δ+p) :
    (G.hit X B.stops i).card ≤ (∑ x ∈ X, pins G.src x) * B.f p ^ i := by
  induction i with
  | zero => simpa [hit] using G.next_le X
  | succ i ih =>
    rw [hit,pow_succ,← mul_assoc]
    refine (G.next_load _).trans ((G.light_load _ (B.f p) ?_).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (ih (by omega)))))
    intro x hx
    exact (B.left_small parity safe i (by omega) x hx).trans_le (B.mono (by omega))

lemma forward (X : Finset V) (i j : ℕ) :
    (G.hit X B.stops (i+1)).card ≤ (G.hit X B.stops i).card * B.f j + G.load (B.medium j) := by
  let Y := G.hit X B.stops i \ B.stops
  rw [hit]
  refine (G.next_load Y).trans ?_
  unfold load
  rw [← sum_filter_add_sum_filter_not Y (fun x => G.deg x < B.f j)]
  refine Nat.add_le_add ((G.light_load _ _ (fun _ hx => (mem_filter.mp hx).2)).trans
    (Nat.mul_le_mul_right _ ((card_filter_le ..).trans (card_le_card sdiff_subset)))) ?_
  refine sum_le_sum_of_subset fun x hx => ?_
  obtain ⟨hx,ge⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt ge,lt_of_not_ge
    (fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,he⟩))⟩

/-- Work from the middle towards the unchecked last layer. The potential
reserves the remaining small fanouts, bounded by `f (p-j)` rather than `f p`. -/
lemma right_count (sp : 0 < s) (parity : δ ≤ 1) (c : h+d ≤ C) (depth : δ+2*p+1 ≤ h)
    {X : Finset V} (safe : Disjoint X B.purge) (j : ℕ) (hj : j ≤ p) :
    (G.hit X B.stops (δ+p+j)).card * B.f (p-j) ^ (p-j) * s^d ≤
      (∑ x ∈ X, pins G.src x) * B.width + j*(2*W) := by
  have bp := sp.trans_le (B.base p)
  induction j with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_zero, zero_mul]
    rw [mul_assoc]
    refine (Nat.mul_le_mul_right _ (B.left_count parity safe (δ+p) le_rfl)).trans ?_
    rw [mul_assoc, ← mul_assoc (B.f p ^ (δ+p)), ← pow_add]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (B.base p) d)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right bp (by omega)
  | succ j ih =>
    let a := p-(j+1)
    have eq : p-j = a+1 := by unfold a; omega
    have prior := ih (by omega)
    rw [eq,pow_succ'] at prior
    rw [← add_assoc,add_mul,one_mul,← add_assoc _ (j*(2*W)) _]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (B.forward X (δ+p+j) (a+1)))).trans ?_
    rw [add_mul,add_mul]
    refine Nat.add_le_add ?_ (B.amplified sp c a (by unfold a; omega) a (by unfold a; omega))
    rw [mul_assoc _ (B.f (a+1)) (B.f a ^ a)]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (B.mono (Nat.le_succ a)) a)))).trans prior

theorem contact_bill (sp : 0 < s) (parity : δ ≤ 1) (c : h+d ≤ C) (depth : δ+2*p+1 ≤ h)
    {X : Finset V} (safe : Disjoint X B.purge) :
    (B.contacts X).card * s^d ≤ (δ+2*p+1) *
      ((∑ x ∈ X, pins G.src x) * B.width + p*(2*W)) := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  let bound := (∑ x ∈ X, pins G.src x) * B.width + p*(2*W)
  have total : (δ+2*p+1) * bound = ∑ _ ∈ range (δ+2*p+1), bound := by simp
  rw [total]
  refine sum_le_sum fun i hi => ?_
  have il := mem_range.mp hi
  by_cases hl : i ≤ δ+p
  · refine (Nat.mul_le_mul_right _ (B.left_count parity safe i hl)).trans ?_
    rw [mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ (p*(2*W)))
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (B.base p) d)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (sp.trans_le (B.base p)) (by omega)
  · let j := i-(δ+p)
    have hj : j ≤ p := by unfold j; omega
    have rr := B.right_count sp parity c depth safe j hj
    rw [show δ+p+j = i by unfold j; omega] at rr
    have bp := sp.trans_le (B.base (p-j))
    refine le_trans ?_ (rr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _))
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))

end Bands

/-- Slot placement after the purge. Includes the first-owner case by
taking a single layer and no stops in the definition of `reach`. -/
def reach (t : ℕ) (S X : Finset V) := (range t).biUnion (G.hit X S)

def Spec (C M d t s r : ℕ) (D : Finset V) : Prop :=
  s^C ≤ r ∧ r ≤ ceilingWidth C M ((t-1)%2) ((t-1)/2) s ∧
  ∃ S : Finset V, S.card * r^C ≤ 2*W ∧
    ∀ X, Disjoint X D →
      (G.reach t S X).card * s^d ≤ t * ((∑ x ∈ X, pins G.src x) * r + (t-1)/2 * (2*W))

/-- Choose a width and forbidden sites *before* the owner slots are supplied. -/
theorem one_owner (sp : 0 < s) (mp : 0 < M) (c : h+d ≤ C) {t : ℕ} (tp : 1 ≤ t)
    (depth : t ≤ h) :
    ∃ r D, G.Spec C M d t s r D ∧ D.card ≤ 2*W/M + (t-1)/2*(2*W/s^d) := by
  let δ := (t-1)%2
  let p := (t-1)/2
  have eq : δ+2*p+1 = t := by unfold δ p; omega
  have dep := eq.le.trans depth
  obtain ⟨B⟩ := G.choose_bands (C := C) (by omega) sp mp δ p
  refine ⟨B.width,B.purge,⟨Nat.pow_le_pow_left (B.base p) C,B.bound,B.stops,
    B.stop_bill,fun X safe => ?_⟩, B.purge_bill sp mp c dep⟩
  have hhit := B.contact_bill sp (by unfold δ; omega) c dep safe
  unfold Bands.contacts at hhit
  rw [eq] at hhit
  exact hhit

omit [Fintype V] in
lemma Spec.enlarge {t r : ℕ} {D E : Finset V} (spec : G.Spec C M d t s r D)
    (sub : D ⊆ E) : G.Spec C M d t s r E := by
  obtain ⟨lo,hi,S,bill,hits⟩ := spec
  exact ⟨lo,hi,S,bill,fun X hx => hits X (Disjoint.mono_right sub hx)⟩

/-- All orders use one common deletion set. `r 1` is the first-owner width,
`M` the number of single bands, and `d` the slack in the exponent `C`. -/
theorem sender_budget (sp : 0 < s) (mp : 0 < M) (hp : 0 < h) (c : h+d ≤ C) :
    ∃ (r : ℕ → ℕ) (D : Finset V), r 1 = s ∧
      D.card ≤ (h-1)*(2*W/M + h*(2*W/s^d)) ∧
      ∀ t, 2 ≤ t → t ≤ h → G.Spec C M d t (r (t-1)) (r t) D := by
  let unit := 2*W/M + h*(2*W/s^d)
  suffices step : ∀ j : ℕ, 1 ≤ j → j ≤ h →
      ∃ (r : ℕ → ℕ) (D : Finset V), r 1 = s ∧ s ≤ r j ∧ D.card ≤ (j-1)*unit ∧
        ∀ t, 2 ≤ t → t ≤ j → G.Spec C M d t (r (t-1)) (r t) D by
    obtain ⟨r,D,init,_,bill,all⟩ := step h hp le_rfl
    exact ⟨r,D,init,bill,all⟩
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro _ depth
    by_cases j0 : j = 0
    · subst j
      exact ⟨fun _ => s,∅,rfl,le_rfl,by simp,fun _ lo hi => by omega⟩
    obtain ⟨r,D,init,last,bill,all⟩ := ih (by omega) (by omega)
    obtain ⟨w,E,good,extra⟩ := G.one_owner (sp.trans_le last) mp c (by omega) depth
    have stepw := last.trans ((Nat.le_self_pow (by omega : C ≠ 0) _).trans good.1)
    refine ⟨Function.update r (j+1) w,D ∪ E,by simpa [j0] using init,by simpa using stepw,?_,?_⟩
    · have cost : E.card ≤ unit := by
        refine extra.trans (Nat.add_le_add_left (Nat.mul_le_mul (by omega) ?_) _)
        apply (Nat.le_div_iff_mul_le (by positivity : 0 < s^d)).mpr
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left last d)).trans (Nat.div_mul_le_self _ _)
      refine (card_union_le ..).trans ((Nat.add_le_add bill cost).trans_eq ?_)
      rw [show j+1-1 = j-1+1 by omega,add_mul,one_mul]
    · intro t lo hi
      rw [Function.update_of_ne (by omega : t-1 ≠ j+1)]
      by_cases top : t = j+1
      · subst t
        rw [Function.update_self, Nat.add_sub_cancel]
        exact Spec.enlarge G good subset_union_right
      · rw [Function.update_of_ne top]
        exact Spec.enlarge G (all t lo (by omega)) subset_union_left

/-- Specialization to `s=z²` and `M=1000hz`. Both the single and paired
contributions cost at most `n/500` over all owners, with integer floors. -/
theorem retained_sites {z : ℕ} (raw : Finset V) (hp : 0 < h) (large : 1000*h*h ≤ z)
    (wire : W ≤ z*raw.card) (c : h+d ≤ C) (dp : 0 < d) :
    ∃ (r : ℕ → ℕ) (D : Finset V), r 1 = z^2 ∧ 250*D.card ≤ raw.card ∧
      249*raw.card ≤ 250*(raw \ D).card ∧
      ∀ t, 2 ≤ t → t ≤ h → G.Spec C (1000*h*z) d t (r (t-1)) (r t) D := by
  have zp : 0 < z := lt_of_lt_of_le (by positivity) large
  obtain ⟨r,D,init,bill,all⟩ := G.sender_budget (by positivity : 0 < z^2)
    (by positivity : 0 < 1000*h*z) hp c
  have pin : 2*W ≤ raw.card * (2*z) := (Nat.mul_le_mul_left 2 wire).trans_eq (by ring)
  have single : 500*h*(2*W/(1000*h*z)) ≤ raw.card := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*z)
    exact le_trans (le_of_eq (by ring)) ((Nat.div_mul_le_self _ (1000*h*z)).trans pin)
  have paired : 500*h*h*(2*W/(z^2)^d) ≤ raw.card := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*z)
    calc
      _ = (2*W/(z^2)^d) * (1000*h*h*z) := by ring
      _ ≤ (2*W/(z^2)^d) * (z^2)^d := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right z large).trans (by rw [← sq]; exact Nat.le_self_pow dp.ne' _))
      _ ≤ _ := (Nat.div_mul_le_self ..).trans pin
  have total := Nat.mul_le_mul_left 500 (bill.trans
    (Nat.mul_le_mul_right _ (Nat.sub_le h 1)))
  rw [← mul_assoc,mul_add,← mul_assoc (500*h)] at total
  have bd : 250*D.card ≤ raw.card := by omega
  have kept : raw.card ≤ (raw \ D).card + D.card := by
    rw [card_sdiff]
    have := card_le_card (inter_subset_left (s₁ := D) (s₂ := raw))
    omega
  exact ⟨r,D,init,bd,by omega,all⟩

section Slots
omit [Fintype V]
variable {ι : Type*} [Fintype ι] {r t a b : ℕ} {D : Finset V}

/-- The first owner has no stops. Every first gate reached is paid by a
physical pin, irrespective of the number of occurrences of its bit. -/
theorem first_owner (slot : ι → Finset V)
    (dis : ∀ i j, i ≠ j → Disjoint (slot i) (slot j)) (rp : 0 < r)
    (wide : ∀ i, r ≤ (slot i).card) :
    ∃ pick : ι → V, (∀ i, pick i ∈ slot i) ∧ Function.Injective pick ∧
      (G.reach 1 ∅ (univ.image pick)).card * r ≤ W := by
  obtain ⟨pick,mem,inj,charge⟩ := physical_slots G.src slot dis r rp wide
  refine ⟨pick,mem,inj,?_⟩
  simpa [reach,hit] using (Nat.mul_le_mul_right r (G.next_le (univ.image pick))).trans charge

/-- `a=1,b=r` for full-width slots, `a=40,b=r/20` for outer bands
when `r≥40`. Choose after all owners' purges have been combined. -/
theorem owner_slots (spec : G.Spec C M d t s r D) (slot : ι → Finset V)
    (dis : ∀ i j, i ≠ j → Disjoint (slot i) (slot j)) (safe : ∀ i, Disjoint (slot i) D)
    (bp : 0 < b) (wide : ∀ i, b ≤ (slot i).card) (ratio : r ≤ a*b) :
    ∃ (S : Finset V) (pick : ι → V), S.card * r^C ≤ 2*W ∧
      (∀ i, pick i ∈ slot i) ∧ Function.Injective pick ∧
      (∑ x ∈ univ.image pick, pins G.src x) * r ≤ a*W ∧
      (G.reach t S (univ.image pick)).card * s^d ≤ t * (a*W + (t-1)/2*(2*W)) := by
  obtain ⟨_,_,S,stop,hits⟩ := spec
  obtain ⟨pick,mem,inj,charge⟩ := physical_slots G.src slot dis b bp wide
  have cost : (∑ x ∈ univ.image pick, pins G.src x) * r ≤ a*W := by
    refine (Nat.mul_le_mul_left _ ratio).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ charge
  refine ⟨S,pick,stop,mem,inj,cost,?_⟩
  have free : Disjoint (univ.image pick) D := by
    refine disjoint_left.mpr fun x hx => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact disjoint_left.mp (safe i) (mem i)
  exact (hits _ free).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right cost _))

end Slots
end Wiring

/-! Physical counts in retained order. `w i = r (h-i)` reads widths from
the root down. `desc i` counts children at distance `i+1` in one cell. -/
section Counting

def allowance (h : ℕ) := 2^(h+12) * h

def desc (H : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => w 0 / (H * w 1)
  | i+1 => desc H w i * (w (i+1) / w (i+2))

structure Fits (H h : ℕ) (w : ℕ → ℕ) : Prop where
  pos : ∀ i < h, 0 < w i
  outer : H * w 1 ≤ w 0
  inner : ∀ i, i+2 < h → w (i+2) ≤ w (i+1)

/-- The adjacent ratios needed for the physical floors follow from the
actual lower endpoints; the upper endpoint is used separately to fit `n`. -/
theorem fit_widths {G : Wiring V W} {D : Finset V} {r : ℕ → ℕ}
    (hh : 2 ≤ h) (cp : 2 ≤ C) (start : allowance h ≤ r 1)
    (all : ∀ t, 2 ≤ t → t ≤ h → G.Spec C M d t (r (t-1)) (r t) D) :
    Fits (allowance h) h (fun i => r (h-i)) := by
  have ap : 0 < allowance h := by unfold allowance; positivity
  have lower (t : ℕ) (lo : 1 ≤ t) (hi : t ≤ h) : allowance h ≤ r t := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht : t = 0
      · subst t; exact start
      have step := (all (t+1) (by omega) hi).1
      rw [Nat.add_sub_cancel] at step
      exact (ih (by omega) (by omega)).trans ((Nat.le_self_pow (by omega : C ≠ 0) _).trans step)
  refine ⟨fun i hi => ap.trans_le (lower _ (by omega) (by omega)), ?_, ?_⟩
  · have w := lower (h-1) (by omega) (by omega)
    simp only [Nat.sub_zero]
    refine (Nat.mul_le_mul_right _ w).trans ?_
    rw [← sq]
    exact (Nat.pow_le_pow_right (ap.trans_le w) cp).trans (all h hh le_rfl).1
  · intro i hi
    have step := (all (h-(i+1)) (by omega) (by omega)).1
    rw [show h-(i+1)-1 = h-(i+2) by omega] at step
    exact (Nat.le_self_pow (by omega : C ≠ 0) _).trans step

private lemma floor_half {x y : ℕ} (yp : 0 < y) (le : y ≤ x) : x ≤ 2 * (x/y*y) := by
  have p : 1 ≤ x/y := (Nat.le_div_iff_mul_le yp).mpr (by simpa)
  have l := Nat.mul_le_mul_right y p
  have eq := Nat.mod_add_div x y
  rw [mul_comm y] at eq
  have := Nat.mod_lt x yp
  omega

variable {H : ℕ} {w : ℕ → ℕ}

lemma cell_count (hp : 0 < H) (shape : Fits H h w) (i : ℕ) (hi : i+1 < h) :
    H * (desc H w i * w (i+1)) ≤ w 0 ∧
    w 0 ≤ 2^(i+1) * (H * (desc H w i * w (i+1))) := by
  induction i with
  | zero =>
    have := shape.pos 1 hi
    rw [desc, mul_left_comm H, pow_one]
    exact ⟨Nat.div_mul_le_self .., floor_half (by positivity) shape.outer⟩
  | succ i ih =>
    obtain ⟨lo,up⟩ := ih (by omega)
    have step := floor_half (shape.pos (i+2) hi) (shape.inner i hi)
    rw [desc, mul_assoc (desc H w i)]
    refine ⟨le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))) lo,
      up.trans ?_⟩
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step))).trans_eq
      (by rw [pow_succ]; ring)

/-- Counts at every non-root level, with no divisibility assumptions. -/
theorem node_count (hp : 0 < H) (shape : Fits H h w) (i : ℕ) (hi : i+1 < h)
    (n : ℕ) (fits : w 0 ≤ n) :
    let N := n / w 0 * desc H w i
    H * N * w (i+1) ≤ n ∧ n ≤ 2^(i+2) * H * N * w (i+1) := by
  obtain ⟨lo,up⟩ := cell_count hp shape i hi
  dsimp only
  constructor
  · calc
      _ = n / w 0 * (H * (desc H w i * w (i+1))) := by ring
      _ ≤ n := (Nat.mul_le_mul_left _ lo).trans (Nat.div_mul_le_self ..)
  · refine (floor_half (shape.pos 0 (by omega)) fits).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ up)).trans_eq (by rw [pow_succ]; ring)

/-- One `2^(h+2)` occurrence allowance per internal level, and a second
bottom allowance for the base pairs. Even both copies fit in one band. -/
theorem column_space (hh : 2 ≤ h) (shape : Fits (allowance h) h w) :
    2^(h+2) * ((∑ i ∈ range (h-1), desc (allowance h) w i * w (i+1)) +
      desc (allowance h) w (h-2) * w (h-1)) ≤ w 0 / 20 := by
  have hp : 0 < allowance h := by unfold allowance; positivity
  let block := fun i => desc (allowance h) w i * w (i+1)
  have each (i : ℕ) (hi : i < h-1) : 2^(h+2) * block i * 20 * h ≤ w 0 := by
    refine le_trans ?_ (cell_count hp shape i (by omega)).1
    calc
      _ = (2^(h+2) * 20 * h) * block i := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by rw [show h+12 = h+2+10 by omega, pow_add _ (h+2) 10]
            exact Nat.mul_le_mul_left _ (by decide)))
  have bottom := each (h-2) (by omega)
  unfold block at bottom
  rw [show h-2+1 = h-1 by omega] at bottom
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h)
  rw [mul_add, add_mul, add_mul, mul_sum, sum_mul, sum_mul]
  refine le_trans (Nat.add_le_add (sum_le_sum fun i hi => each i (mem_range.mp hi)) bottom) ?_
  rw [sum_const,card_range,smul_eq_mul,← Nat.succ_mul,show (h-1).succ = h by omega,mul_comm]

/-- Prefix plus twelve bands per cell; the floor losses only help. -/
theorem cell_space {n r kept : ℕ} (rp : 40 ≤ r) (fits : r ≤ n) (stock : 249*n ≤ 250*kept) :
    1 + n/r * (12*(r/20)) ≤ kept ∧ r ≤ 40*(r/20) := by
  have bill : n/r * (12*(r/20)) * 20 ≤ 12*n := by
    calc
      _ = 12 * (n/r * (r/20*20)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans (Nat.div_mul_le_self ..))
  omega

end Counting

/-! Encoding bit slots. An embedding charges a distinct bit of a state at
an actual reached gate. The contact and stop sets can come from different
owners. These bounds do not posit independence of any replies. -/
open Nested
variable {n k ℓ : ℕ}
omit [DecidableEq V]

/-- A sender may speak at its parent's contacts and at its own stops. -/
theorem sender_cost (slots : Finset (Fin n)) (contacts stops : Finset V) (l : ℕ)
    (pay : ↥slots ↪ (↥contacts ⊕ ↥stops) × Fin ℓ)
    {A B : ℕ} (sp : 0 < s) (bill : contacts.card * s^d ≤ A) (stop : stops.card * s^C ≤ B) :
    Bank.cost slots l ≤ 2 ^ ((A / s^d + B / s^C)*ℓ + l) := by
  have count : slots.card ≤ (contacts.card + stops.card)*ℓ := by
    simpa using Fintype.card_le_of_injective _ pay.injective
  have bits := count.trans (Nat.mul_le_mul_right ℓ (Nat.add_le_add
    ((Nat.le_div_iff_mul_le (by positivity)).mpr bill)
    ((Nat.le_div_iff_mul_le (by positivity)).mpr stop)))
  unfold Bank.cost
  split
  · exact Nat.one_le_pow _ _ (by decide)
  · exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right bits _)

/-- Outer stop accounting supplies the outer exponent in the release
inequality. This applies to one joint state per stop, or a larger per-stop
bit allowance for separate senders. -/
theorem outer_room {T : Type*} (B : Bank n k T) (S : Finset V)
    {r nodes loss : ℕ} (rp : 0 < r) (stop : S.card * r^C ≤ 2*W)
    (pay : ↥(B.slotsᶜ) ↪ ↥S × Fin ℓ) (positive : 1 ≤ loss) (few : 4*nodes ≤ 2^k)
    (room : 4 * 2 ^ ((2*W/r^C)*ℓ) * loss ≤ 2 ^ (k/256)) :
    nodes * 16 ^ k + 2 ^ B.slotsᶜ.card * Bank.price k ((k/32+1)/4) loss < 2 ^ k * 16 ^ k := by
  have count : B.slotsᶜ.card ≤ S.card * ℓ := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective _ pay.injective
  have bits := count.trans (Nat.mul_le_mul_right ℓ ((Nat.le_div_iff_mul_le (by positivity)).mpr stop))
  exact Bank.room_of_bits positive few ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) bits))).trans room)

#check physical_slots
#check Wiring.choose_bands
#print axioms physical_slots
#print axioms Wiring.choose_bands
#check Wiring.Bands.contact_bill
#check Wiring.sender_budget
#check Wiring.retained_sites
#check Wiring.first_owner
#check Wiring.owner_slots
#check fit_widths
#check node_count
#check column_space
#check cell_space
#check sender_cost
#check outer_room
#print axioms Wiring.Bands.contact_bill
#print axioms Wiring.sender_budget
#print axioms Wiring.retained_sites
#print axioms Wiring.first_owner
#print axioms Wiring.owner_slots
#print axioms fit_widths
#print axioms node_count
#print axioms column_space
#print axioms cell_space
#print axioms sender_cost
#print axioms outer_room
end
end DepthThree.Sender
