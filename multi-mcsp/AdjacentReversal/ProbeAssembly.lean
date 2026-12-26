module

public import AdjacentReversal.Assembly
public import AdjacentReversal.JointProbe
import all AdjacentReversal.Assembly

namespace Multi.AdjacentReversal.Histogram
noncomputable section
open Finset Classical

attribute [local instance] tableEq

variable {D : Type} {m r t h p j : ℕ} {η : Bool}

@[expose] public section

/-- Coordinate arrays, indexed by colour, coordinate, name and probe position. -/
abbrev ColourArrays (m p : ℕ) (D : Type) := Fin 4 → Fin 3 → Fin (4 ^ m) → Fin p → Table D

def vertexProbe (A : ColourArrays m p D) (c : Fin 4) (z : Grid m) (i : Fin p) : Table D :=
  both (A c 0 z.1 i) (both (A c 1 z.2 i) (A c 2 (xorFin z.1 z.2) i))

/-- Apply `swap` to the increasing colour pair. The direction tag reverses
    both endpoints, independently of the geometric source of the edge. -/
def takeRight (swap : Fin 4 → Fin 4 → Bool) (dir side : Bool) (c d : Fin 4) : Bool :=
  if c < d then (swap c d != dir) != side else !((swap d c != dir) != side)

/-- `false` denotes the first endpoint. For a properly coloured edge the
    witness at each position is unique. No other edge data selects a direction. -/
def orientedBits (A : ColourArrays m p D) (cell : Vertex r η → Grid m)
    (swap : Fin 4 → Fin 4 → Bool) (e : Bool × Finset (Vertex r η))
    (i : Bool × Fin p) : Table D := fun b R =>
  ∃ u ∈ e.2, ∃ v ∈ e.2, colour u ≠ colour v ∧
    takeRight swap e.1 i.1 (colour u) (colour v) = false ∧ vertexProbe A (colour u) (cell u) i.2 b R

theorem orientedBits_pair (A : ColourArrays m p D) (cell : Vertex r η → Grid m)
    (swap : Fin 4 → Fin 4 → Bool) (dir : Bool) (u v : Vertex r η) (hne : colour u ≠ colour v)
    (i : Bool × Fin p) :
    orientedBits A cell swap (dir, {u, v}) i =
      if takeRight swap dir i.1 (colour u) (colour v) then vertexProbe A (colour v) (cell v) i.2
      else vertexProbe A (colour u) (cell u) i.2 := by
  have hflip : takeRight swap dir i.1 (colour v) (colour u) =
      !takeRight swap dir i.1 (colour u) (colour v) := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [takeRight, h, not_lt.mpr h.le]
    · simp [takeRight, h, not_lt.mpr h.le]
  funext b R
  apply propext
  cases hs : takeRight swap dir i.1 (colour u) (colour v) <;>
    simp [orientedBits, hne, Ne.symm hne, hflip, hs]

end

private def low (j : ℕ) : Fin (2 ^ (2 * j)) ≃ Fin (4 ^ j) :=
  finCongr (four_pow_eq_two_pow j).symm

private def liftName (hj : j ≤ m) (a : Fin (4 ^ (m - j))) (x : Fin (4 ^ j)) : Fin (4 ^ m) :=
  ⟨a.val * 4 ^ j + x.val, aligned_coord_lt hj a x⟩

private def shift (ff : FFSquare j) (next : Bool) (x : Fin (4 ^ j)) :=
  if next then ff.mulγ x else x

private def atCell (hj : j ≤ m) (hi : Grid (m - j)) (ff : FFSquare j) (next : Bool)
    (ab : Grid j) : Grid m :=
  (liftName hj hi.1 (shift ff next ab.1), liftName hj hi.2 (shift ff next ab.2))

private theorem atCell_xor (hj : j ≤ m) (hi : Grid (m - j)) (ff : FFSquare j) (next : Bool)
    (a b : Fin (2 ^ (2 * j))) :
    let z := atCell hj hi ff next (low j a, low j b)
    xorFin z.1 z.2 = liftName hj (xorFin hi.1 hi.2) (shift ff next (low j (xor2 a b))) := by
  have he : low j (xor2 a b) = xorFin (low j a) (low j b) := by
    apply Fin.ext; simp only [low, finCongr_apply, Fin.val_cast, xor2_val, xorFin_val]
  have hs : shift ff next (xorFin (low j a) (low j b)) =
      xorFin (shift ff next (low j a)) (shift ff next (low j b)) := by
    cases next <;> simp [shift, ff.mulγ_xor]
  dsimp only
  rw [he, hs]
  exact Fin.ext (xorFin_aligned m j hj hi.1 hi.2 _ _)

private def factor (A : ColourArrays m p D) (hj : j ≤ m) (ff : FFSquare j)
    (c d : Fin 4) (next : Bool) (right : Bool → Bool) (t : Fin 3) (high : Fin (4 ^ (m - j)))
    (x : Fin (2 ^ (2 * j))) (i : Bool × Fin p) : Table D :=
  if right i.1 then A d t (liftName hj high (shift ff next (low j x))) i.2
  else A c t (liftName hj high (low j x)) i.2

private theorem factor_bits (A : ColourArrays m p D) (hj : j ≤ m) (hi : Grid (m - j))
    (ff : FFSquare j) (c d : Fin 4) (next : Bool) (right : Bool → Bool)
    (xy : Fin (2 ^ (2 * j)) × Fin (2 ^ (2 * j))) (i : Bool × Fin p) :
    let f := factor A hj ff c d next right
    let ab := (low j xy.1, low j xy.2)
    squareBits (f 0 hi.1) (f 1 hi.2) (f 2 (xorFin hi.1 hi.2)) xy i =
      if right i.1 then vertexProbe A d (atCell hj hi ff next ab) i.2
      else vertexProbe A c (atCell hj hi ff false ab) i.2 := by
  dsimp only
  funext b R
  cases hr : right i.1 <;> simp only [squareBits, factor, hr, Bool.false_eq_true, ↓reduceIte,
    vertexProbe, atCell_xor] <;> rfl

private def locOf (ff : FFSquare j) :
    (Fin (2 ^ (2 * j)) × Fin (2 ^ (2 * j))) ≃ Fin (4 ^ j * 4 ^ j) :=
  ((low j).prodCongr (low j)).trans ff.order.symm

private theorem order_locOf (ff : FFSquare j) (xy : Fin (2 ^ (2 * j)) × Fin (2 ^ (2 * j))) :
    ff.order (locOf ff xy) = (low j xy.1, low j xy.2) := ff.order.apply_symm_apply _

variable (P : Multi.AdjacentReversal.SqPartition m r t h)

private def itemFF (it : P.DescItem) := ffOf it.1.val.2.1.val (mem_filter.mp it.1.property).2

private def itemDesc (it : P.DescItem) :=
  let rs := it.1.val
  let hj := (mem_filter.mp it.1.property).2
  (bulkDescs rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj) (isEndOf _ hj)).get it.2

private def idxOf (it : P.DescItem)
    (xy : Fin (2 ^ (2 * it.1.val.2.1.val)) × Fin (2 ^ (2 * it.1.val.2.1.val))) : P.BulkIdx :=
  ⟨it.1, it.2, locOf (itemFF P it) xy⟩

private def itemSquare (η : Bool) (A : ColourArrays m p D) (swap : Fin 4 → Fin 4 → Bool)
    (dirs : Finset Bool) (z : ↥dirs × P.DescItem) :
    ProbeSquare (Bool × Fin p) (Bool × Finset (Vertex r η)) D :=
  let it := z.2
  let j := it.1.val.2.1.val
  let hi := quadOrder (m - j) it.1.val.2.2
  let d := itemDesc P it
  let f := factor A (j := j) (by dsimp only [j]; omega) (itemFF P it) d.1 d.2.1 d.2.2.1
    (fun side => takeRight swap z.1.val side d.1 d.2.1)
  { d := 2 * j
    mask := fun x => d.2.2.2 (low j x)
    f := f 0 hi.1
    g := f 1 hi.2
    h := f 2 (xorFin hi.1 hi.2)
    edge := fun xy => (z.1.val, P.toEdge η (idxOf P it xy)) }

private theorem item_active (it : P.DescItem)
    (xy : Fin (2 ^ (2 * it.1.val.2.1.val)) × Fin (2 ^ (2 * it.1.val.2.1.val))) :
    xy ∈ squareRecords (fun x => (itemDesc P it).2.2.2 (low _ x)) ↔
      P.isAct (idxOf P it xy) = true := by
  change _ ↔ (itemDesc P it).2.2.2 ((itemFF P it).order (locOf (itemFF P it) xy)).1 = true
  simp only [squareRecords, mem_filter, mem_univ, true_and, order_locOf]

private theorem item_points (hr : r ≤ 4 ^ m * 4 ^ m) (cell : Vertex r η → Grid m)
    (it : P.DescItem) (loc : Fin (4 ^ it.1.val.2.1.val * 4 ^ it.1.val.2.1.val))
    (ha : P.isAct ⟨it.1, it.2, loc⟩ = true) :
    let hj : it.1.val.2.1.val ≤ m := by omega
    let hi := quadOrder (m - it.1.val.2.1.val) it.1.val.2.2
    let ff := itemFF P it
    let desc := itemDesc P it
    ∃ u v, P.toEdge η ⟨it.1, it.2, loc⟩ = {u, v} ∧
      colour u = desc.1 ∧ colour v = desc.2.1 ∧
      SqPartition.qCell hr cell u = atCell hj hi ff false (ff.order loc) ∧
      SqPartition.qCell hr cell v = atCell hj hi ff desc.2.2.1 (ff.order loc) := by
  rcases it with ⟨⟨rs, hrs⟩, idx⟩
  intro hj hi ff desc
  have hj1 : 1 ≤ rs.2.1.val := (mem_filter.mp hrs).2
  change desc.2.2.2 (ff.order loc).1 = true at ha
  refine ⟨_, _, rfl, rfl, rfl, ?_, ?_⟩
  · have hq := P.qCell_sq hr cell rs hrs loc desc.1
    exact Prod.ext (Fin.ext hq.1) (Fin.ext hq.2)
  · by_cases hn : desc.2.2.1 = true
    · have hm := bulkDescs_mask_props rs.1 rs.2.1.val rs.2.2.val (f3Of _ hj1) (isEndOf _ hj1)
        desc (List.get_mem _ idx) _ ha
      have hnz : loc.val < 4 ^ rs.2.1.val * (4 ^ rs.2.1.val - 1) := by
        by_contra! hge
        exact hm.1 ((ff.zero_row_iff loc).mpr hge)
      have hne : loc.val % (4 ^ rs.2.1.val - 1) + 1 < 4 ^ rs.2.1.val - 1 := by
        have h4 : 4 ≤ 4 ^ rs.2.1.val := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 4) hj1
        have hlt := Nat.mod_lt loc.val (show 0 < 4 ^ rs.2.1.val - 1 by omega)
        by_contra! hge
        have ht := (isEndOf_spec _ hj1 loc hnz).mpr (by omega)
        exact Bool.false_ne_true ((hm.2 hn).symm.trans ht)
      have hnext := loc_next_lt_sq hj1 hnz
      have hq := P.qCell_sq hr cell rs hrs ⟨loc.val + 1, hnext⟩ desc.2.1
      dsimp only at hq
      have hs := ff.run_step loc hnz hne
      change (ffOf _ hj1).order _ = _ at hs
      rw [hs] at hq
      rw [dite_eq_left ⟨hn, hnext⟩, hn]
      exact Prod.ext (Fin.ext hq.1) (Fin.ext hq.2)
    · have hq := P.qCell_sq hr cell rs hrs loc desc.2.1
      rw [dite_eq_right (fun a => hn a.1), Bool.eq_false_iff.mpr hn]
      exact Prod.ext (Fin.ext hq.1) (Fin.ext hq.2)

private theorem edge_ne {G : Finset (Finset (Vertex r η))} (hg : Graph G) (hp : Proper G)
    {u v : Vertex r η} (he : ({u, v} : Finset _) ∈ G) : colour u ≠ colour v := by
  refine hp _ he _ (by simp) _ (by simp) ?_
  intro huv
  have := hg _ he
  simp [huv] at this

variable (A : ColourArrays m p D) (swap : Fin 4 → Fin 4 → Bool) (dirs : Finset Bool)

private theorem item_bits (hr : r ≤ 4 ^ m * 4 ^ m) (cell : Vertex r η → Grid m)
    {G : Finset (Finset (Vertex r η))} (hg : Graph G) (hp : Proper G) (hb : P.E_bulk η ⊆ G)
    (z : ↥dirs × P.DescItem)
    (xy : Fin (2 ^ (2 * z.2.1.val.2.1.val)) × Fin (2 ^ (2 * z.2.1.val.2.1.val)))
    (ha : xy ∈ squareRecords (itemSquare P η A swap dirs z).mask) :
    let q := itemSquare P η A swap dirs z
    squareBits q.f q.g q.h xy = orientedBits A (SqPartition.qCell hr cell) swap (q.edge xy) := by
  have hact := (item_active P z.2 xy).mp ha
  have hmem := hb (mem_image_of_mem (P.toEdge η) (show idxOf P z.2 xy ∈ P.actIdx from
    mem_filter.mpr ⟨mem_univ _, hact⟩))
  obtain ⟨u, v, he, hu, hv, hcu, hcv⟩ :=
    item_points P hr cell z.2 (locOf (itemFF P z.2) xy) hact
  change P.toEdge η (idxOf P z.2 xy) = {u, v} at he
  rw [he] at hmem
  rw [order_locOf] at hcu hcv
  funext i
  dsimp only [itemSquare]
  rw [factor_bits, he, orientedBits_pair A _ swap _ u v (edge_ne hg hp hmem), hu, hv, hcu, hcv]

private theorem item_bij (η : Bool) :
    let sq := itemSquare P η A swap dirs
    Set.BijOn (fun a : (z : ↥dirs × P.DescItem) × Fin (2 ^ (sq z).d) × Fin (2 ^ (sq z).d) =>
      (sq a.1).edge a.2)
      ↑(univ.sigma fun z => squareRecords (sq z).mask) ↑(dirs ×ˢ P.E_bulk η) := by
  intro sq
  constructor
  · rintro ⟨⟨dir, it⟩, xy⟩ ha
    have hact := (item_active P it xy).mp (mem_sigma.mp ha).2
    exact mem_product.mpr ⟨dir.property, mem_image_of_mem (P.toEdge η)
      (show idxOf P it xy ∈ P.actIdx from mem_filter.mpr ⟨mem_univ _, hact⟩)⟩
  constructor
  · rintro ⟨⟨dir, it⟩, xy⟩ ha ⟨⟨dir', it'⟩, xy'⟩ hb he
    have hd : dir = dir' := Subtype.ext (congrArg Prod.fst he)
    subst dir'
    have hi := P.toEdge_inj (η := η) (idxOf P it xy) (idxOf P it' xy')
      ((item_active P it xy).mp (mem_sigma.mp ha).2)
      ((item_active P it' xy').mp (mem_sigma.mp hb).2) (congrArg Prod.snd he)
    let unpack (x : P.BulkIdx) :
        (z : ↥dirs × P.DescItem) × Fin (2 ^ (sq z).d) × Fin (2 ^ (sq z).d) :=
      ⟨(dir, ⟨x.1, x.2.1⟩), (locOf (itemFF P ⟨x.1, x.2.1⟩)).symm x.2.2⟩
    have hinv (a : P.DescItem) (b) :
        unpack (idxOf P a b) = ⟨(dir, a), b⟩ := by
      rcases a with ⟨rs, i⟩
      simp only [unpack, idxOf, Equiv.symm_apply_apply]
    exact (hinv it xy).symm.trans ((congrArg unpack hi).trans (hinv it' xy'))
  · rintro ⟨dir, e⟩ he
    obtain ⟨hd, hb⟩ := mem_product.mp he
    obtain ⟨⟨rs, i, loc⟩, hx, rfl⟩ := mem_image.mp hb
    let it : P.DescItem := ⟨rs, i⟩
    let xy := (locOf (itemFF P it)).symm loc
    have hidx : idxOf P it xy = ⟨rs, i, loc⟩ := by
      simp only [idxOf, xy, Equiv.apply_symm_apply, it]
    refine ⟨⟨(⟨dir, hd⟩, it), xy⟩, mem_sigma.mpr ⟨mem_univ _, (item_active P it xy).mpr ?_⟩, ?_⟩
    · rw [hidx]; exact (mem_filter.mp hx).2
    · exact congrArg (fun x => (dir, P.toEdge η x)) hidx

variable {U : Finset (Table D)}

private theorem has_factor (hA : ∀ c t x i, Has U (A c t x i))
    (hj : j ≤ m) (ff : FFSquare j) (c d : Fin 4) (next : Bool) (right : Bool → Bool)
    (t : Fin 3) (high : Fin (4 ^ (m - j))) (x : Fin (2 ^ (2 * j))) (i : Bool × Fin p) :
    Has U (factor A hj ff c d next right t high x i) := by
  unfold factor
  split <;> exact hA _ _ _ _

private theorem assembly_cover (hr : r ≤ 4 ^ m * 4 ^ m) (cell : Vertex r η → Grid m)
    {G : Finset (Finset (Vertex r η))} (hg : Graph G) (hp : Proper G) (hb : P.E_bulk η ⊆ G)
    (hA : ∀ c t x i, Has U (A c t x i)) :
    let old := SqPartition.qCell hr cell
    let disp := (P.E_bulk η).filter fun e => ∃ v ∈ e, cell v ≠ old v
    ProbeCover U (itemSquare P η A swap dirs) (dirs ×ˢ G) (dirs ×ˢ P.E_bulk η) (dirs ×ˢ disp)
      (orientedBits A old swap) (orientedBits A cell swap) := by
  intro old disp
  have hd : disp ⊆ P.E_bulk η := filter_subset _ _
  refine ⟨product_subset_product (Subset.refl _) hb, product_subset_product (Subset.refl _) hd,
    item_bij P A swap dirs η, item_bits P A swap dirs hr cell hg hp hb, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨dir, e⟩ he
    obtain ⟨hbulk, hnot⟩ := mem_sdiff.mp he
    obtain ⟨hdir, he⟩ := mem_product.mp hbulk
    have heq (v) (hv : v ∈ e) : old v = cell v := by
      by_contra hne
      exact hnot (mem_product.mpr ⟨hdir, mem_filter.mpr ⟨he, v, hv, Ne.symm hne⟩⟩)
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (hg _ (hb he))
    have hne := edge_ne hg hp (hb he)
    funext i
    rw [orientedBits_pair A old swap dir u v hne, orientedBits_pair A cell swap dir u v hne,
      heq u (by simp), heq v (by simp)]
  · intro z x i; dsimp only [itemSquare]; apply has_factor A hA
  · intro z x i; dsimp only [itemSquare]; apply has_factor A hA
  · intro z x i; dsimp only [itemSquare]; apply has_factor A hA
  · rintro ⟨dir, e⟩ he i
    have hmem : e ∈ G := by
      rcases mem_union.mp he with h | h
      · exact hb (hd (mem_product.mp h).2)
      · exact (mem_product.mp (mem_sdiff.mp h).1).2
    obtain ⟨u, v, _, rfl⟩ := card_eq_two.mp (hg _ hmem)
    rw [orientedBits_pair A cell swap dir u v (edge_ne hg hp hmem)]
    split <;> exact probe_triple_fits (hA _ _ _ _) (hA _ _ _ _) (hA _ _ _ _)

private theorem item_sides :
    ∑ it : P.DescItem, 4 ^ it.1.val.2.1.val ≤ 1800 * 4 ^ m := by
  calc
    _ = ∑ rs ∈ P.S_big.attach, ∑ _i : Fin (bulkDescs rs.val.1 rs.val.2.1.val rs.val.2.2.val
          (f3Of _ (mem_filter.mp rs.property).2) (isEndOf _ (mem_filter.mp rs.property).2)).length,
          4 ^ rs.val.2.1.val := by
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun _ _ => rfl
    _ ≤ ∑ rs ∈ P.S_big.attach, 10 * 4 ^ rs.val.2.1.val := by
      refine sum_le_sum fun rs _ => ?_
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (bulkDescs_length_le _ _ _ _ _)
    _ = ∑ rs ∈ P.S_big, 10 * 4 ^ rs.2.1.val := by rw [← sum_attach P.S_big]
    _ = ∑ j ∈ Icc 1 m, ∑ rs ∈ P.S_big.filter (fun rs => rs.2.1.val = j), 10 * 4 ^ rs.2.1.val := by
      rw [← sum_biUnion]
      · congr 1; ext rs
        simp only [mem_biUnion, mem_Icc, mem_filter, SqPartition.S_big]
        constructor
        · intro ⟨ha, hj⟩; exact ⟨rs.2.1.val, ⟨hj, by omega⟩, ⟨ha, hj⟩, rfl⟩
        · rintro ⟨_, _, ⟨ha, hj⟩, _⟩; exact ⟨ha, hj⟩
      · intro j₁ _ j₂ _ hne
        exact disjoint_left.mpr fun rs h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    _ ≤ ∑ j ∈ Icc 1 m, 90 * (10 * 4 ^ j) := by
      refine sum_le_sum fun j hj => ?_
      have hj' : j < m + 1 := by have := (mem_Icc.mp hj).2; omega
      have hcnt : #{rs ∈ P.S_big | rs.2.1.val = j} ≤ 90 := by
        refine le_trans (card_le_card ?_) (P.cnt ⟨j, hj'⟩)
        intro rs hrs
        obtain ⟨hbig, hjeq⟩ := mem_filter.mp hrs
        exact mem_filter.mpr ⟨(mem_filter.mp hbig).1, Fin.ext hjeq⟩
      calc
        _ = ∑ _rs ∈ P.S_big.filter (fun rs => rs.2.1.val = j), 10 * 4 ^ j :=
          sum_congr rfl fun rs hrs => by rw [(mem_filter.mp hrs).2]
        _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcnt
    _ ≤ _ := by rw [← mul_sum, ← mul_sum]; have := sum_four_pow_le m; omega

private theorem tagged_sides (η : Bool) :
    ∑ z, 2 ^ (itemSquare P η A swap dirs z).d ≤ dirs.card * (1800 * 4 ^ m) := by
  rw [Fintype.sum_prod_type]
  simp only [itemSquare, ← four_pow_eq_two_pow, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (item_sides P)

private theorem records_lt {k : ℕ} (hr : r + 6 ≤ 4 ^ m * 4 ^ m) (hk : 6 * m + 4 ≤ k)
    {G : Finset (Finset (Vertex r η))} (hg : G.card ≤ 2 * (4 * r + if η then 6 else 0)) :
    (dirs ×ˢ G).card < 2 ^ k := by
  have hd : dirs.card ≤ 2 := (card_le_univ _).trans_eq Fintype.card_bool
  rw [card_product]
  refine lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul hd hg) ?_)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have he : 2 ^ (6 * m + 4) = 16 * (4 ^ m * 4 ^ m * 4 ^ m) := by
    rw [pow_add, show 6 * m = 2 * m + 2 * m + 2 * m by ring,
      pow_add, pow_add, ← four_pow_eq_two_pow]; ring
  have h6 : (if η then 6 else 0) ≤ 6 := by cases η <;> simp
  have hx := Nat.le_mul_of_pos_right (4 ^ m * 4 ^ m) (by positivity : 0 < 4 ^ m)
  omega

private theorem assembly_histogram (hr : r + 6 ≤ 4 ^ m * 4 ^ m) (cell : Vertex r η → Grid m)
    (hcell_blk : ∀ (v : Fin r) (c : Fin 4), cell (.inl (v, c)) = cell (.inl (v, 0)))
    (hcell_disp : #{v : Fin r | cell (.inl (v, 0)) ≠ quadOrder m ⟨v.val, by omega⟩} ≤ 4 * 4 ^ m)
    {G : Finset (Finset (Vertex r η))} (hg : Graph G) (hproper : Proper G)
    (hdeg : ∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3)
    (hcard : G.card ≤ 2 * (4 * r + if η then 6 else 0))
    (hb : P.E_bulk η ⊆ G) (hx : (G \ P.E_bulk η).card ≤ 4500 * 4 ^ m)
    {k : ℕ} (hk : 6 * m + 4 ≤ k) (hp : p ≤ k) (hA : ∀ c t x i, Has U (A c t x i)) :
    ∃ out : Finset (Bool × Fin p) → Word D k,
      FitsExt U (univ.biUnion fun s => wordSet (out s))
        (4 ^ p * ((1 + dirs.card * (6396 * 4 ^ m)) * (100 * (k + 1) ^ 2))) ∧
      ∀ s b R, wordNat (out s) b R =
        #{e ∈ dirs ×ˢ G | probeSupport (orientedBits A cell swap) b R e = s} := by
  have hr' : r ≤ 4 ^ m * 4 ^ m := by omega
  let disp := (P.E_bulk η).filter fun e => ∃ v ∈ e, cell v ≠ SqPartition.qCell hr' cell v
  have hd : disp.card ≤ 48 * 4 ^ m :=
    E_disp_card_le hr' cell hcell_blk hcell_disp G (P.E_bulk η) hb hdeg
  let sq := itemSquare P η A swap dirs
  have hw : ∀ z, 3 * (sq z).d + 1 ≤ k := by
    intro z
    change 3 * (2 * z.2.1.val.2.1.val) + 1 ≤ k
    omega
  have hc : Fintype.card (Bool × Fin p) = 2 * p := by simp
  have cov := assembly_cover P A swap dirs hr' cell hg hproper hb hA
  obtain ⟨out, ho, eo⟩ := joint_probe_histogram_fits cov hc hw (records_lt dirs hr hk hcard)
  refine ⟨out, ho.mono_len ((jointProbeCost_le sq _ hp hw).trans ?_), eo⟩
  have hdiff : dirs ×ˢ G \ dirs ×ˢ P.E_bulk η = dirs ×ˢ (G \ P.E_bulk η) := by
    ext e
    simp only [mem_sdiff, mem_product]
    tauto
  have hs : ∑ z, 2 ^ (sq z).d ≤ dirs.card * (1800 * 4 ^ m) := tagged_sides P A swap dirs η
  have hf := Nat.mul_le_mul_left dirs.card hd
  have he := Nat.mul_le_mul_left dirs.card hx
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  rw [hdiff, card_product, card_product]
  change 1 + (2 * (dirs.card * disp.card) + dirs.card * (G \ P.E_bulk η).card) +
    (∑ z, 2 ^ (sq z).d) ≤ _
  nlinarith only [hf, he, hs]

/-- The same cheap graph works for every probe family, input type, fixed
    colour convention and direction set. Use `{false}` for one orientation
    and `univ` to count both. Array generation is charged outside `FitsExt`. -/
public theorem cheap_probe_histogram_fits {d : ℕ}
    (hm : 2 ≤ m) (hr4 : 4 ≤ r) (hr : r + 6 ≤ 4 ^ m * 4 ^ m)
    (hd : d < (4 * r + if η then 6 else 0) / 6)
    (cell : Vertex r η → Grid m)
    (hcell_blk : ∀ (v : Fin r) (c : Fin 4), cell (.inl (v, c)) = cell (.inl (v, 0)))
    (hcell_disp : #{v : Fin r | cell (.inl (v, 0)) ≠ quadOrder m ⟨v.val, by omega⟩} ≤ 4 * 4 ^ m) :
    ∃ G : Finset (Finset (Vertex r η)),
      Graph G ∧ Prism.Connected G ∧ Proper G ∧
      (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧
      ExactCover G (2 * r + (if η then 3 else 0) + (d + 1)) ∧
      ∀ {D : Type} {p k : ℕ}, 6 * m + 4 ≤ k → p ≤ k →
        ∀ (A : ColourArrays m p D) (swap : Fin 4 → Fin 4 → Bool) (dirs : Finset Bool)
          (U : Finset (Table D)), (∀ c t x i, Has U (A c t x i)) →
        ∃ out : Finset (Bool × Fin p) → Word D k,
          FitsExt U (univ.biUnion fun s => wordSet (out s))
            (4 ^ p * ((1 + dirs.card * (6396 * 4 ^ m)) * (100 * (k + 1) ^ 2))) ∧
          ∀ s b R, wordNat (out s) b R =
            #{e ∈ dirs ×ˢ G | probeSupport (orientedBits A cell swap) b R e = s} := by
  have hD : d + 1 ≤ (4 * r + if η then 6 else 0) / 6 := hd
  have hspec := exactParams_spec hr4 hD
  rcases hpar : exactParams r η (d + 1) with ⟨e, t, h, s⟩
  rw [hpar] at hspec
  obtain ⟨_, _, hsum, _, _⟩ := hspec
  obtain ⟨Q⟩ := exists_sqPartition (m := m) (r := r) (t := t) (h := h) (by omega) (by omega)
  let G := cycleMatchingGraph ((canonPos r η).trans (permVertex (fun _ => Q.π))) (exactMatching hr4 hD)
  obtain ⟨hg, hconn, hproper, hdeg, hcover⟩ := exactGraph_perm_props hr4 hD Q.π
  have hcard : G.card ≤ 2 * (4 * r + if η then 6 else 0) := by
    rw [two_mul]
    dsimp only [G, cycleMatchingGraph]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp))
      (card_image_le.trans (by simp)))
  refine ⟨G, hg, hconn, hproper, hdeg, hcover, ?_⟩
  intro D p k hk hp A swap dirs U hA
  exact assembly_histogram Q A swap dirs hr cell hcell_blk hcell_disp hg hproper hdeg hcard
    (Q.E_bulk_sub hr4 hD hpar hsum) (Q.E_rem_card_le hm hr4 hD hpar hsum hdeg) hk hp hA

private theorem joint_at_level {cell : Vertex r η → Grid m} (hs : Sep2 (label cell))
    (ha : Dictionary (label cell) (auxGrid cell)) {G : Finset (Finset (Vertex r η))}
    (hg : Graph G) (hp : Proper G) {l : ℕ} (hl : ExactCover G l) (s : ℕ) :
    Fits (Multi.targets (label cell) (auxGrid cell) G) s ↔ (auxGrid cell).card + G.card + l ≤ s := by
  rw [joint_cost_sep2 hs hg hp ha]
  constructor
  · rintro ⟨C, hc, hcost⟩
    exact le_trans (Nat.add_le_add_left (hl.2 C hc) _) hcost
  · obtain ⟨C, hc, he⟩ := hl.1
    exact fun h => ⟨C, hc, by rwa [he]⟩

/-- Fixed cells for every level. Compare exact joint prices at the adjacent
    cover levels and charge generation, histogram and postprocessing together.
    The processor can reuse generated tables and all histogram words. -/
public theorem theorem_11_probe_graph (η : Bool)
    (hm : 2 ≤ m) (hrlo : 4 * 4 ^ m ≤ r) (hr : r + 6 ≤ 4 ^ m * 4 ^ m) :
    let n := 4 * r + if η then 6 else 0
    ∃ cell : Vertex r η → Grid m, ValidCells cell ∧
      ∀ d < n / 6, let l := 2 * r + (if η then 3 else 0) + d
        ∃ G : Finset (Finset (Vertex r η)),
          Graph G ∧ Prism.Connected G ∧ Proper G ∧
          (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧ ExactCover G (l + 1) ∧
          (∀ s, Fits (Multi.targets (label cell) (auxGrid cell) G) s ↔
            (auxGrid cell).card + G.card + (l + 1) ≤ s) ∧
          (∀ H ∈ familyY r η d, ∀ s, Fits (Multi.targets (label cell) (auxGrid cell) H) s ↔
            (auxGrid cell).card + H.card + l ≤ s) ∧
          ∀ {D : Type} {p k gen : ℕ}, 6 * m + 4 ≤ k → p ≤ k →
            ∀ (A : ColourArrays m p D) (swap : Fin 4 → Fin 4 → Bool) (dirs : Finset Bool)
              (U : Finset (Table D)), FitsExt ∅ U gen → (∀ c t x i, Has U (A c t x i)) →
            ∃ out : Finset (Bool × Fin p) → Word D k,
              (∀ s b R, wordNat (out s) b R =
                #{e ∈ dirs ×ˢ G | probeSupport (orientedBits A cell swap) b R e = s}) ∧
              ∀ (T : Finset (Table D)) (post : ℕ),
                FitsExt (U ∪ univ.biUnion fun s => wordSet (out s)) T post →
                Fits T (gen + 4 ^ p * ((1 + dirs.card * (6396 * 4 ^ m)) * (100 * (k + 1) ^ 2)) + post) := by
  intro n
  have hr4 : 4 ≤ r := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hrlo
  obtain ⟨cell, hv, _, hblk, hdisp⟩ := exists_cheapCells (η := η) hm hrlo hr
  have hs := label_sep2 hv
  have ha := auxGrid_dictionary (by omega) cell
  refine ⟨cell, hv, ?_⟩
  intro d hd l
  obtain ⟨G, hg, hconn, hproper, hdeg, hcover, hhist⟩ :=
    cheap_probe_histogram_fits hm hr4 hr hd cell hblk hdisp
  refine ⟨G, hg, hconn, hproper, hdeg, hcover, joint_at_level hs ha hg hproper hcover, ?_, ?_⟩
  · intro H hH
    obtain ⟨hg', _, hp', _, hc'⟩ := (mem_filter.mp hH).2
    exact joint_at_level hs ha hg' hp' hc'
  · intro D p k gen hk hp A swap dirs U hu hA
    obtain ⟨out, ho, eo⟩ := hhist hk hp A swap dirs U hA
    refine ⟨out, eo, ?_⟩
    intro T post hpost
    rw [add_assoc]
    exact (hu.trans' ((ho.trans' hpost).mono_base subset_union_right)).to_fits

end
end Multi.AdjacentReversal.Histogram
