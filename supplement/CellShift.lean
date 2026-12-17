import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite reduction from successful ordered factor pairs to partial shifts.
The circuit is an arbitrary function C, including on incorrect inputs. Only
positive odd outputs in the upper half of the word range have to be factors
on the designated successes. All counts are over distinct integers. -/
namespace CellShift
open Finset

abbrev Cell := ℕ × ℕ
abbrev Bin := Cell × ℕ

def cell (B H s n : ℕ) : Cell := (n % 2^s, n / (2^s * (B*H)))

def cells (s K : ℕ) := range (2^s) ×ˢ range K

def key (B H s : ℕ) (C : ℕ → ℕ) (n : ℕ) : Bin := (cell B H s n, C n)

def fiber {α : Type} [DecidableEq α] (S : Finset ℕ) (f : ℕ → α) (z : α) :=
  S.filter (fun n => f n = z)

structure Success (B : ℕ) (C : ℕ → ℕ) (n : ℕ) : Prop where
  small : n < B*B
  odd : Odd (C n)
  lower : B ≤ 2 * C n
  upper : C n < B
  divides : C n ∣ n

variable {B H s K r : ℕ} {C : ℕ → ℕ} {S : Finset ℕ}

/-- Swapping the two factors is the only possible ambiguity given a successful
output, even without primality or distinctness of the factors. -/
theorem ordered_products (P : Finset (ℕ × ℕ))
    (valid : ∀ z ∈ P, Odd z.1 ∧ B ≤ 2*z.1 ∧ z.1 < B ∧
      Odd z.2 ∧ B ≤ 2*z.2 ∧ z.2 < B ∧ (C (z.1*z.2) = z.1 ∨ C (z.1*z.2) = z.2)) :
    ∃ S : Finset ℕ, P.card ≤ 2 * S.card ∧ ∀ n ∈ S, Success B C n := by
  let prod (z : ℕ × ℕ) := z.1*z.2
  let T := P.image prod
  have ht (n : ℕ) (hn : n ∈ T) : Success B C n := by
    obtain ⟨⟨x,y⟩, hz, rfl⟩ := mem_image.mp hn
    obtain ⟨ox, lx, ux, oy, ly, uy, hc⟩ := valid _ hz
    change Success B C (x*y)
    rcases hc with h | h
    · change C (x*y) = x at h
      exact ⟨Nat.mul_lt_mul'' ux uy, h.symm ▸ ox, by rw [h]; exact lx,
        by rw [h]; exact ux, by rw [h]; exact Nat.dvd_mul_right _ _⟩
    · change C (x*y) = y at h
      exact ⟨Nat.mul_lt_mul'' ux uy, h.symm ▸ oy, by rw [h]; exact ly,
        by rw [h]; exact uy, by rw [h]; exact Nat.dvd_mul_left _ _⟩
  refine ⟨T, card_le_mul_card_image_of_maps_to (f := prod)
    (fun _ hz => mem_image_of_mem _ hz) 2 ?_, ht⟩
  intro n hn
  have pos : 0 < C n := by obtain ⟨u,hu⟩ := (ht n hn).odd; omega
  have sub : P.filter (fun z => prod z = n) ⊆ {(C n, n / C n), (n / C n, C n)} := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    change x*y = n at he
    have hc : C (x*y) = x ∨ C (x*y) = y := (valid _ hp).2.2.2.2.2.2
    rw [he] at hc
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rcases hc with hx | hy
    · exact Or.inl ⟨hx.symm, Nat.mul_left_cancel pos (by rw [Nat.mul_div_cancel' (ht n hn).divides, hx, he])⟩
    · exact Or.inr ⟨Nat.mul_left_cancel pos (by rw [Nat.mul_div_cancel' (ht n hn).divides, hy, mul_comm, he]), hy.symm⟩
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem cell_mem (hb : 0 < B) (hh : 0 < H) (tile : B = K * 2^s * H)
    {n : ℕ} (hn : n < B*B) : cell B H s n ∈ cells s K := by
  refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity : 0 < 2^s)),
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^s * (B*H))).mpr ?_)⟩
  calc n < B*B := hn
       _ = (K * 2^s * H) * B := congrArg (· * B) tile
       _ = K * (2^s * (B*H)) := by ring

/-- Same cell gives both a congruence and a strict interval bound. -/
theorem stride {n m q : ℕ} (hb : 0 < B) (hh : 0 < H) (hq : Odd q)
    (lo : B ≤ 2*q) (dn : q ∣ n) (dm : q ∣ m) (lt : n < m)
    (same : cell B H s n = cell B H s m) :
    ∃ d : ℕ, 0 < d ∧ d < 2*H ∧ m-n = 2^s * (d*q) := by
  have he : n ≡ m [MOD 2^s] := congrArg Prod.fst same
  have high : n / (2^s * (B*H)) = m / (2^s * (B*H)) := congrArg Prod.snd same
  have div := ((Nat.coprime_two_left.mpr hq).pow_left s).mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' lt.le).mp he) (Nat.dvd_sub dm dn)
  obtain ⟨d,hd⟩ := div
  have eq : m-n = 2^s * (d*q) := by rw [hd]; ring
  refine ⟨d, Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hd; omega), ?_, eq⟩
  let t := 2^s * (B*H)
  have top := Nat.lt_mul_div_succ m (by positivity : 0 < t)
  change n / t = m / t at high
  rw [← high, mul_add, mul_one] at top
  have span : m-n < t := by have := Nat.mul_div_le n t; omega
  rw [eq] at span
  have dq : d*q < B*H := Nat.lt_of_mul_lt_mul_left span
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  exact dq.trans_le ((Nat.mul_le_mul_right H lo).trans_eq (by ring))

/-- At most 2H successes per bin: encode every element by its stride from
the smallest one, with zero reserved for that smallest element. -/
theorem multiplicity (hb : 0 < B) (hh : 0 < H)
    (ok : ∀ n ∈ S, Success B C n) (z : Bin) :
    (fiber S (key B H s C) z).card ≤ 2*H := by
  let F := fiber S (key B H s C) z
  obtain h | h := F.eq_empty_or_nonempty
  · change F.card ≤ _; simp [h]
  obtain ⟨n,hn,hmin⟩ := exists_min_image F id h
  obtain ⟨hnS,hnz⟩ := mem_filter.mp hn
  have sub : F ⊆ (range (2*H)).image (fun d => n + 2^s * (d * C n)) := by
    intro m hm
    have le : n ≤ m := hmin m hm
    rcases le.eq_or_lt with he | lt
    · exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [he]⟩
    obtain ⟨hmS,hmz⟩ := mem_filter.mp hm
    have hc : C n = C m := congrArg Prod.snd (hnz.trans hmz.symm)
    obtain ⟨d,_,du,eq⟩ := stride hb hh (ok n hnS).odd (ok n hnS).lower (ok n hnS).divides
      (show C n ∣ m by rw [hc]; exact (ok m hmS).divides) lt
      (show cell B H s n = cell B H s m from congrArg Prod.fst (hnz.trans hmz.symm))
    exact mem_image.mpr ⟨d, mem_range.mpr du, by omega⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

def richBins {α : Type} [DecidableEq α] (D : Finset α) (S U : Finset ℕ)
    (f : ℕ → α) (L m : ℕ) :=
  D.filter fun z => m < (fiber S f z).card ∧ (fiber U f z).card ≤ L

/-- Charge sparse bins (singletons for m = 1) to the bin count and heavy
bins to disjoint fibers of the full input set U, including wrong answers. -/
theorem trim {α : Type} [DecidableEq α] (D : Finset α) (U : Finset ℕ) (f : ℕ → α)
    (m : ℕ) {L M : ℕ} (hl : 0 < L) (maps : ∀ n ∈ S, f n ∈ D)
    (cap : ∀ z, (fiber S f z).card ≤ M) :
    S.card ≤ D.card * m + M * (U.card / L + (richBins D S U f L m).card) := by
  let heavy := D.filter fun z => L < (fiber U f z).card
  let live := richBins D S U f L m
  have bound : heavy.card ≤ U.card / L := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    calc heavy.card * L = ∑ _z ∈ heavy, L := by simp
         _ ≤ ∑ z ∈ heavy, (fiber U f z).card := sum_le_sum fun z hz => (mem_filter.mp hz).2.le
         _ ≤ U.card := by unfold fiber; rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
  have each (z : α) (hz : z ∈ D) : (fiber S f z).card ≤
      m + M * ((if z ∈ heavy then 1 else 0) + (if z ∈ live then 1 else 0)) := by
    by_cases hs : m < (fiber S f z).card
    · have hc := cap z
      by_cases hu : L < (fiber U f z).card
      · have he : z ∈ heavy := mem_filter.mpr ⟨hz,hu⟩
        rw [ite_eq_left he]; split <;> omega
      · have he : z ∈ live := mem_filter.mpr ⟨hz,hs,le_of_not_gt hu⟩
        rw [ite_eq_left he]; split <;> omega
    · omega
  have subh : heavy ⊆ D := filter_subset _ _
  have subl : live ⊆ D := filter_subset _ _
  have total := sum_le_sum each
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum, sum_add_distrib,
    sum_boole, sum_boole, filter_mem_eq_inter, filter_mem_eq_inter,
    inter_eq_right.mpr subh, inter_eq_right.mpr subl, Nat.cast_id, Nat.cast_id] at total
  rw [card_eq_sum_card_fiberwise (f := f) (t := D) maps]
  exact total.trans (Nat.add_le_add_left (Nat.mul_le_mul_left M (Nat.add_le_add_right bound _)) _)

/-- The candidate relation checks order but not correctness of either factor. -/
def diffs (U : Finset ℕ) (f : ℕ → Bin) (z : Bin) :=
  let F := fiber U f z
  ((F ×ˢ F).filter fun p => p.1 < p.2).image fun p => p.2-p.1

theorem mem_diffs {U : Finset ℕ} {f : ℕ → Bin} {z : Bin} {v : ℕ} :
    v ∈ diffs U f z ↔ ∃ n ∈ fiber U f z, ∃ m ∈ fiber U f z, n < m ∧ m-n = v := by
  constructor
  · intro h
    obtain ⟨⟨n,m⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨hm,lt⟩ := mem_filter.mp hp
    exact ⟨n,(mem_product.mp hm).1,m,(mem_product.mp hm).2,lt,he⟩
  · rintro ⟨n,hn,m,hm,lt,he⟩
    exact mem_image.mpr ⟨(n,m),mem_filter.mpr ⟨mem_product.mpr ⟨hn,hm⟩,lt⟩,he⟩

theorem diffs_bound {U : Finset ℕ} {f : ℕ → Bin} {z : Bin}
    (h : (fiber U f z).card ≤ H^3) : (diffs U f z).card ≤ H^6 := by
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  rw [card_product, show H^6 = H^3 * H^3 by ring]
  exact Nat.mul_le_mul h h

def factors (B H s : ℕ) (C : ℕ → ℕ) (S : Finset ℕ) (c : Cell) (d a : ℕ) :=
  let f := key B H s C
  (range B).filter fun q => 0 < d ∧ d*q / B = a ∧
    2^s * (d*q) ∈ diffs S f (c,q) ∧ (fiber (range (B*B)) f (c,q)).card ≤ H^3

/-- Pigeonhole the cell, positive stride coefficient, and high part of d*q
at once. A nontrivial conclusion for r = B / poly(log B) uses H polynomial
in log B and S of density at least an inverse polynomial in log B. -/
theorem extract (hb : 0 < B) (hh : 0 < H) (tile : B = K * 2^s * H)
    (ok : ∀ n ∈ S, Success B C n)
    (many : (2^s*K)*B + 2*H * (B*B / H^3 + (2^s*K)*((2*H)*(2*H))*r) < S.card) :
    ∃ c ∈ cells s K, ∃ d < 2*H, ∃ a < 2*H, r < (factors B H s C S c d a).card := by
  let D := cells s K ×ˢ range B
  let U := range (B*B)
  let f := key B H s C
  let L := richBins D S U f (H^3) 1
  let T := cells s K ×ˢ (range (2*H) ×ˢ range (2*H))
  let group (t : Cell × ℕ × ℕ) := (factors B H s C S t.1 t.2.1 t.2.2).image (t.1, ·)
  have maps (n : ℕ) (hn : n ∈ S) : f n ∈ D :=
    mem_product.mpr ⟨cell_mem hb hh tile (ok n hn).small, mem_range.mpr (ok n hn).upper⟩
  have trimBound := trim D U f 1 (by positivity : 0 < H^3) maps (multiplicity hb hh ok)
  rw [mul_one] at trimBound
  have cover : L ⊆ T.biUnion group := by
    rintro ⟨c,q⟩ hz
    obtain ⟨hd,hs,hu⟩ := mem_filter.mp hz
    obtain ⟨hc,hq⟩ := mem_product.mp hd
    obtain ⟨n,hn,m,hm,ne⟩ := one_lt_card.mp hs
    have ord : ∃ n ∈ fiber S f (c,q), ∃ m ∈ fiber S f (c,q), n < m := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨n,hn,m,hm,h⟩
      · exact ⟨m,hm,n,hn,h⟩
    obtain ⟨x,hx,y,hy,lt⟩ := ord
    obtain ⟨hxS,hxz⟩ := mem_filter.mp hx
    obtain ⟨hyS,hyz⟩ := mem_filter.mp hy
    have eqx : C x = q := congrArg Prod.snd hxz
    have eqy : C y = q := congrArg Prod.snd hyz
    obtain ⟨d,dp,du,de⟩ := stride hb hh (ok x hxS).odd (ok x hxS).lower (ok x hxS).divides
      (show C x ∣ y by rw [eqx, ← eqy]; exact (ok y hyS).divides) lt
      (show cell B H s x = cell B H s y from congrArg Prod.fst (hxz.trans hyz.symm))
    rw [eqx] at de
    have ha : d*q / B < 2*H := (Nat.div_lt_iff_lt_mul hb).mpr
      (Nat.mul_lt_mul'' du (mem_range.mp hq))
    refine mem_biUnion.mpr ⟨(c,d,d*q / B), mem_product.mpr ⟨hc,
      mem_product.mpr ⟨mem_range.mpr du,mem_range.mpr ha⟩⟩, mem_image.mpr ⟨q,?_,rfl⟩⟩
    exact mem_filter.mpr ⟨hq,dp,rfl,mem_diffs.mpr ⟨x,hx,y,hy,lt,de⟩,hu⟩
  by_contra! small
  have cap (t : Cell × ℕ × ℕ) (ht : t ∈ T) : (group t).card ≤ r := by
    obtain ⟨hc,hd⟩ := mem_product.mp ht
    exact card_image_le.trans (small _ hc _ (mem_range.mp (mem_product.mp hd).1)
      _ (mem_range.mp (mem_product.mp hd).2))
  have total : L.card ≤ T.card * r := by
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    simpa using sum_le_sum cap
  have bound := trimBound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2*H)
    (Nat.add_le_add_left total _)) _)
  exact many.not_ge (by simpa only [D, T, U, cells, card_product, card_range] using bound)

/-- With the upper part frozen, a pinned word uniquely determines the
factor output even when d is even. -/
theorem pinned_unique {d q q' : ℕ} (hd : 0 < d)
    (high : d*q / B = d*q' / B) (low : d*q % B = d*q' % B) : q = q' := by
  apply Nat.mul_left_cancel hd
  calc d*q = d*q % B + B * (d*q / B) := (Nat.mod_add_div _ _).symm
       _ = d*q' % B + B * (d*q' / B) := by rw [high,low]
       _ = d*q' := Nat.mod_add_div _ _

theorem shift_bit {b i : ℕ} (hi : i < b) (s y : ℕ) :
    (2^s*y).testBit (i+s) = (y % 2^b).testBit i := by
  simp [Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow, hi]

/-- A common pinned high part and a large set of low words; each has the
true shift among the differences computed using *all* inputs. -/
theorem words {c : Cell} {d a : ℕ}
    (ok : ∀ n ∈ S, Success B C n)
    (many : r < (factors B H s C S c d a).card) :
    ∃ W : Finset ℕ, r < W.card ∧ ∀ w ∈ W, ∃ q < B, 0 < d ∧ d*q / B = a ∧ d*q % B = w ∧
      let R := diffs (range (B*B)) (key B H s C) (c,q)
      2^s * (d*q) ∈ R ∧ R.card ≤ H^6 ∧ ∀ v ∈ R, v < B*B := by
  let Q := factors B H s C S c d a
  let f (q : ℕ) := d*q % B
  have inj : Set.InjOn f ↑Q := by
    intro q hq p hp eq
    obtain ⟨_,hd,h,_⟩ := mem_filter.mp hq
    exact pinned_unique hd (h.trans (mem_filter.mp hp).2.2.1.symm) eq
  refine ⟨Q.image f, by rw [card_image_of_injOn inj]; exact many, ?_⟩
  intro w hw
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
  obtain ⟨hqb,hd,ha,ht,hu⟩ := mem_filter.mp hq
  refine ⟨q,mem_range.mp hqb,hd,ha,rfl,?_,diffs_bound hu,?_⟩
  · obtain ⟨n,hn,m,hm,lt,he⟩ := mem_diffs.mp ht
    have lift (x : ℕ) (hx : x ∈ fiber S (key B H s C) (c,q)) :
        x ∈ fiber (range (B*B)) (key B H s C) (c,q) :=
      mem_filter.mpr ⟨mem_range.mpr (ok x (mem_filter.mp hx).1).small,(mem_filter.mp hx).2⟩
    exact mem_diffs.mpr ⟨n,lift n hn,m,lift m hm,lt,he⟩
  · intro v hv
    obtain ⟨n,_,m,hm,_,rfl⟩ := mem_diffs.mp hv
    exact (Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hm).1)

/-- A short interval of normalized stride coordinates, recorded with an
explicit inverse. -/
theorem coordinates (hb : 0 < B) (hh : 0 < H) (ok : ∀ n ∈ S, Success B C n)
    {c : Cell} {q : ℕ} (h : (fiber S (key B H s C) (c,q)).Nonempty) :
    ∃ n : ℕ, ∃ f : ℕ → ℕ, ∀ x ∈ fiber S (key B H s C) (c,q),
      f x < 2*H ∧ x = n + 2^s * (f x * q) := by
  obtain ⟨n,hn,hmin⟩ := exists_min_image _ id h
  obtain ⟨hnS,hnz⟩ := mem_filter.mp hn
  have eqn : C n = q := congrArg Prod.snd hnz
  have pos : 0 < 2^s * q := by
    have : 0 < q := by rw [← eqn]; have := (ok n hnS).lower; omega
    positivity
  refine ⟨n, fun x => (x-n)/(2^s*q), ?_⟩
  intro x hx
  have le : n ≤ x := hmin x hx
  rcases le.eq_or_lt with he | lt
  · simp [he,hh]
  obtain ⟨hxS,hxz⟩ := mem_filter.mp hx
  have eqx : C x = q := congrArg Prod.snd hxz
  obtain ⟨d,_,du,de⟩ := stride hb hh (ok n hnS).odd (ok n hnS).lower (ok n hnS).divides
    (show C n ∣ x by rw [eqn, ← eqx]; exact (ok x hxS).divides) lt
    (show cell B H s n = cell B H s x from congrArg Prod.fst (hnz.trans hxz.symm))
  rw [eqn] at de
  have hd : (x-n)/(2^s*q) = d := by rw [de, show 2^s * (d*q) = 2^s*q*d by ring,
    Nat.mul_div_cancel_left _ pos]
  simp only [hd]
  exact ⟨du, by omega⟩

/-- Two rich bins of the same output, at shifts s and zero, admit a
common positive coefficient. No multiplier is needed to compare the gaps. -/
theorem equal_gap (hb : 0 < B) (hh : 0 < H) (ok : ∀ n ∈ S, Success B C n)
    {c e : Cell} {q : ℕ}
    (many : 4*H < (fiber S (key B H s C) (c,q)).card *
      (fiber S (key B H 0 C) (e,q)).card) :
    ∃ d : ℕ, 0 < d ∧ d < 2*H ∧ 2^s * (d*q) ∈ diffs S (key B H s C) (c,q) ∧
      d*q ∈ diffs S (key B H 0 C) (e,q) := by
  let A := fiber S (key B H s C) (c,q)
  let D := fiber S (key B H 0 C) (e,q)
  have pos : 0 < A.card * D.card := lt_of_le_of_lt (Nat.zero_le _) many
  have ha : 0 < A.card := by by_contra! h; rw [show A.card = 0 by omega, zero_mul] at pos; omega
  have hd : 0 < D.card := by by_contra! h; rw [show D.card = 0 by omega, mul_zero] at pos; omega
  obtain ⟨x,f,hf⟩ := coordinates hb hh ok (card_pos.mp ha)
  obtain ⟨y,g,hg⟩ := coordinates hb hh ok (card_pos.mp hd)
  have qp : 0 < q := by
    obtain ⟨n,hn⟩ := card_pos.mp ha
    have eq : C n = q := congrArg Prod.snd (mem_filter.mp hn).2
    have := (ok _ (mem_filter.mp hn).1).lower
    omega
  have maps : Set.MapsTo (fun z : ℕ × ℕ => f z.1 + g z.2) ↑(A ×ˢ D) ↑(range (4*H)) := by
    rintro ⟨u,v⟩ hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact mem_range.mpr (show f u + g v < 4*H by have := (hf u hu).1; have := (hg v hv).1; omega)
  have hcard : (range (4*H)).card < (A ×ˢ D).card := by rw [card_product,card_range]; exact many
  obtain ⟨⟨u,v⟩,h₁,⟨w,z⟩,h₂,ne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard maps
  change f u + g v = f w + g z at he
  obtain ⟨hu,hv⟩ := mem_product.mp h₁
  obtain ⟨hw,hz⟩ := mem_product.mp h₂
  have diff : f u ≠ f w := by
    intro eq
    have eq' : g v = g z := by omega
    apply ne
    exact Prod.ext (by change u = w; rw [(hf u hu).2, (hf w hw).2, eq])
      (by change v = z; rw [(hg v hv).2, (hg z hz).2, eq'])
  have step (u v w z : ℕ) (hu : u ∈ A) (hv : v ∈ D) (hw : w ∈ A) (hz : z ∈ D)
      (he : f u + g v = f w + g z) (lt : f u < f w) :
      ∃ d : ℕ, 0 < d ∧ d < 2*H ∧ 2^s * (d*q) ∈ diffs S (key B H s C) (c,q) ∧
        d*q ∈ diffs S (key B H 0 C) (e,q) := by
    let d := f w - f u
    have dp : 0 < d := Nat.sub_pos_of_lt lt
    have eq₁ : f w = f u + d := by unfold d; omega
    have eq₂ : g v = g z + d := by unfold d; omega
    have e₁ : w = u + 2^s * (d*q) := by
      rw [(hf w hw).2, (hf u hu).2, eq₁]; ring
    have e₂ : v = z + d*q := by rw [(hg v hv).2, (hg z hz).2, eq₂]; ring
    have pos₁ : 0 < 2^s * (d*q) := by positivity
    have pos₂ : 0 < d*q := by positivity
    exact ⟨d,dp,(Nat.sub_le _ _).trans_lt (hf w hw).1,
      mem_diffs.mpr ⟨u,hu,w,hw,by omega,by omega⟩,
      mem_diffs.mpr ⟨z,hz,v,hv,by omega,by omega⟩⟩
  rcases lt_or_gt_of_ne diff with h | h
  · exact step u v w z hu hv hw hz he h
  · exact step w z u v hw hz hu hv he.symm h

section TwoCells

variable {m t J n : ℕ}

private theorem output_cap (hb : 0 < B) (ok : ∀ x ∈ S, Success B C x) (q : ℕ) :
    (fiber S C q).card ≤ 2*B := by
  have sub : fiber S C q ⊆ (range (2*B)).image (q * ·) := by
    intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    have h := ok x hs
    have lo := h.lower
    have div := h.divides
    rw [he] at lo div
    have qp : 0 < q := by omega
    have small : x < (2*B)*q := by
      calc x < B*B := h.small
           _ ≤ B*(2*q) := Nat.mul_le_mul_left B lo
           _ = (2*B)*q := by ring
    exact mem_image.mpr ⟨x/q,mem_range.mpr ((Nat.div_lt_iff_lt_mul qp).mpr small),
      Nat.mul_div_cancel' div⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

def richCells (B H s K m : ℕ) (C : ℕ → ℕ) (S : Finset ℕ) (q : ℕ) :=
  richBins (cells s K) (fiber S C q) (fiber (range (B*B)) C q) (cell B H s) (H^3) m

private theorem iterated_fiber (U : Finset ℕ) (q : ℕ) (c : Cell) :
    fiber (fiber U C q) (cell B H s) c = fiber U (key B H s C) (c,q) := by
  ext x
  simp only [fiber,mem_filter,key,Prod.mk.injEq]
  exact ⟨fun ⟨⟨a,b⟩,d⟩ => ⟨a,d,b⟩,fun ⟨a,d,b⟩ => ⟨⟨a,b⟩,d⟩⟩

/-- For each output with many true inputs and few total inputs, many
cells are rich. This estimate applies separately at each shift. -/
theorem rich_count (hb : 0 < B) (hh : 0 < H) (tile : B = K * 2^s * H)
    (ok : ∀ x ∈ S, Success B C x) {q : ℕ}
    (many : (2^s*K)*m + 2*H * (J/H^3 + t) < (fiber S C q).card)
    (few : (fiber (range (B*B)) C q).card ≤ J) :
    t < (richCells B H s K m C S q).card := by
  have maps (x : ℕ) (hx : x ∈ fiber S C q) : cell B H s x ∈ cells s K :=
    cell_mem hb hh tile (ok x (mem_filter.mp hx).1).small
  have cap (c : Cell) : (fiber (fiber S C q) (cell B H s) c).card ≤ 2*H := by
    rw [iterated_fiber]
    exact multiplicity hb hh ok _
  have h := trim (cells s K) (fiber (range (B*B)) C q) (cell B H s) m
    (by positivity : 0 < H^3) maps cap
  rw [show (cells s K).card = 2^s*K by simp [cells]] at h
  by_contra! small
  exact many.not_ge (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.div_le_div_right few) small)) _))

/-- Pigeonhole both cells by counting *all* incidences, not by choosing
a single pair of cells for each output. -/
private theorem shared_index {α : Type} [DecidableEq α] (D : Finset α)
    (Q : Finset ℕ) (A : ℕ → Finset α) (sub : ∀ q ∈ Q, A q ⊆ D)
    (enough : D.card * r < ∑ q ∈ Q, (A q).card) :
    ∃ z ∈ D, r < (Q.filter fun q => z ∈ A q).card := by
  by_contra! small
  have eq (q : ℕ) (hq : q ∈ Q) : (A q).card = ∑ z ∈ D, if z ∈ A q then (1 : ℕ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (sub q hq),Nat.cast_id]
  apply enough.not_ge
  rw [sum_congr rfl eq, sum_comm]
  simpa only [card_filter,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum small

/-- Candidate pairs are the two ordered differences produced by the
unrestricted preimages in the chosen bins. -/
def gapPairs (B H s : ℕ) (C : ℕ → ℕ) (c e : Cell) (q : ℕ) :=
  let U := range (B*B)
  diffs U (key B H 0 C) (e,q) ×ˢ diffs U (key B H s C) (c,q)

private theorem lift_diff (ok : ∀ x ∈ S, Success B C x)
    {f : ℕ → Bin} {z : Bin} {v : ℕ} (hv : v ∈ diffs S f z) :
    v ∈ diffs (range (B*B)) f z := by
  obtain ⟨x,hx,y,hy,lt,he⟩ := mem_diffs.mp hv
  have lift (x : ℕ) (h : x ∈ fiber S f z) : x ∈ fiber (range (B*B)) f z :=
    mem_filter.mpr ⟨mem_range.mpr (ok x (mem_filter.mp h).1).small,(mem_filter.mp h).2⟩
  exact mem_diffs.mpr ⟨x,lift x hx,y,lift y hy,lt,he⟩

/-- A pair of fixed cells works for many outputs. The same family of
outputs is rich at both scales, but the underlying successes may differ.
Here J caps total preimages per output, m is the sparse-cell cutoff, t is
a lower bound for each rich-cell count, and n for the rich-output count. -/
theorem two_cells (hb : 0 < B) (hh : 0 < H) (hj : 0 < J) (tile : B = K * 2^s * H)
    (ok : ∀ x ∈ S, Success B C x) (gap : 4*H < (m+1)*(m+1))
    (many : B * ((2^s*K)*m + 2*H * (J/H^3 + t)) + 2*B * (B*B/J + n) < S.card)
    (density : (2^s*K)*(2^s*K)*r < n*(t*t)) :
    ∃ c ∈ cells s K, ∃ e ∈ cells 0 (2^s*K), ∃ Q ⊆ range B, r < Q.card ∧
      ∀ q ∈ Q, (gapPairs B H s C c e q).card ≤ H^12 ∧
        ∃ d : ℕ, 0 < d ∧ d < 2*H ∧ (d*q, 2^s * (d*q)) ∈ gapPairs B H s C c e q := by
  let U := range (B*B)
  let F := (2^s*K)*m + 2*H * (J/H^3 + t)
  let Q := richBins (range B) S U C J F
  have hq : n < Q.card := by
    have maps (x : ℕ) (hx : x ∈ S) : C x ∈ range B := mem_range.mpr (ok x hx).upper
    have h := trim (range B) U C F hj maps (output_cap hb ok)
    rw [card_range, show U.card = B*B from card_range _] at h
    by_contra! small
    exact many.not_ge (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left small _)) _))
  let D := cells s K ×ˢ cells 0 (2^s*K)
  let A (q : ℕ) := richCells B H s K m C S q ×ˢ richCells B H 0 (2^s*K) m C S q
  have sub (q : ℕ) (_ : q ∈ Q) : A q ⊆ D := by
    intro z hz
    obtain ⟨hc,he⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨(mem_filter.mp hc).1,(mem_filter.mp he).1⟩
  have h0 : B = (2^s*K) * 2^0 * H := by rw [pow_zero,mul_one,mul_comm (2^s),← tile]
  have each (q : ℕ) (hq : q ∈ Q) : t*t ≤ (A q).card := by
    obtain ⟨_,large,few⟩ := mem_filter.mp hq
    have a := rich_count hb hh tile ok (m := m) (t := t) (J := J) large few
    have b := rich_count hb hh h0 ok (m := m) (t := t) (J := J) (q := q)
      (by simpa only [pow_zero,one_mul] using large) few
    unfold A; rw [card_product]
    exact Nat.mul_le_mul a.le b.le
  have enough : D.card * r < ∑ q ∈ Q, (A q).card := by
    have card : D.card = (2^s*K)*(2^s*K) := by simp [D,cells]
    rw [card]
    apply density.trans_le
    apply (Nat.mul_le_mul_right (t*t) hq.le).trans
    simpa using sum_le_sum each
  obtain ⟨⟨c,e⟩,hz,hr⟩ := shared_index D Q A sub enough
  obtain ⟨hc,he⟩ := mem_product.mp hz
  refine ⟨c,hc,e,he,Q.filter (fun q => (c,e) ∈ A q),
    (filter_subset _ _).trans (filter_subset _ _),hr,?_⟩
  intro q h
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp h).2
  obtain ⟨_,a,a'⟩ := mem_filter.mp h₁
  obtain ⟨_,b,b'⟩ := mem_filter.mp h₂
  rw [iterated_fiber] at a a' b b'
  obtain ⟨d,dp,du,ds,d0⟩ := equal_gap hb hh ok (gap.trans_le (Nat.mul_le_mul a b))
  refine ⟨?_,d,dp,du,mem_product.mpr ⟨lift_diff ok d0,lift_diff ok ds⟩⟩
  unfold gapPairs
  rw [card_product,show H^12 = H^6*H^6 by ring]
  exact Nat.mul_le_mul (diffs_bound b') (diffs_bound a')

end TwoCells

#print axioms two_cells
#print axioms words
#print axioms shift_bit
#print axioms equal_gap
#print axioms ordered_products
#print axioms stride
#print axioms multiplicity
#print axioms trim
#print axioms extract
end CellShift
