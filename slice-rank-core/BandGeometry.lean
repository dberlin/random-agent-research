module

public import BandLatticeBudget
public import BandRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band.Geometry
open Classical Finset TensorBasis SliceCore.Block.Band.Lattice

/-- Band `n` has high coordinates in `(base q n, base q n + q]`. -/
def base (q n : ℕ) := 2*q + n*q

def edge (C q n L : ℕ) := 27 * (n*q)^2 ≤ C * (q+1-L)^3

/-- Integer inversion of the height inequality; zero if even the first site fails. -/
def side (C q n : ℕ) := Nat.findGreatest (edge C q n) (q+1)

variable {C q n L x y z i j : ℕ}

theorem side_max (h : L ≤ q+1) (e : edge C q n L) : L ≤ side C q n :=
  le_of_not_gt fun lt => Nat.findGreatest_is_greatest lt h e

theorem side_edge (h : 0 < side C q n) : edge C q n (side C q n) := by
  by_contra bad
  have h' : ∀ l ≤ q+1, ¬edge C q n l := by
    intro l hl e
    exact bad (Nat.findGreatest_spec hl e)
  exact h.ne' (Nat.findGreatest_eq_zero_iff.mpr fun l _ hl => h' l hl)

theorem side_le : side C q n ≤ q+1 := Nat.findGreatest_le _

theorem positive_side (hq : 0 < q) (hn : 0 < n) : side C q n ≤ q := by
  by_contra! h
  have e := side_edge (C := C) (n := n) (by omega : 0 < side C q n)
  unfold edge at e
  rw [Nat.sub_eq_zero_of_le h] at e
  have : 0 < 27 * (n*q)^2 := by positivity
  simp at e
  omega

theorem side_anti (h : i ≤ j) : side C q j ≤ side C q i := by
  by_cases pos : 0 < side C q j
  · exact side_max side_le ((Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right q h) 2)).trans (side_edge pos))
  omega

def width : ℕ → ℝ
  | 0 => 1
  | 1 => stepP
  | k+2 => dyadicWidth k

theorem width_nonneg (k : ℕ) : 0 ≤ width k := by
  obtain ⟨hk,hr,hm,hp,_⟩ := constants
  match k with
  | 0 => exact zero_le_one
  | 1 => exact hk.trans (hr.trans (hm.trans hp))
  | k+2 => exact (dyadicWidth_bounds k).1

theorem width_anti : Antitone width := by
  apply antitone_nat_of_succ_le
  intro k
  match k with
  | 0 => exact constants.2.2.2.2.trans (by norm_num [width])
  | 1 => exact (dyadicWidth_bounds 0).2
  | k+2 =>
    change dyadicWidth (k+1) ≤ dyadicWidth k
    rw [dyadicWidth,pow_succ,← div_div]
    exact div_le_self (dyadicWidth_bounds k).1 (by norm_num)

def pending : ℕ → Portion
  | 0 => fun _ _ _ => True
  | 1 => stepTail
  | k+2 => tailPortion (dyadicWidth k)

def part : ℕ → Portion
  | 0 => corePortion
  | 1 => steppedPortion
  | k+2 => shellPortion (dyadicWidth k)

theorem part_iff (k : ℕ) (l w v : ℝ) : part k l w v ↔ pending k l w v ∧ ¬pending (k+1) l w v := by
  match k with
  | 0 => simp [part,pending,corePortion]
  | 1 => simp [part,pending,steppedPortion,dyadicWidth]
  | k+2 => simp [part,pending,shellPortion,dyadicWidth,pow_succ,div_div]

private theorem nest (k : ℕ) {l w v : ℝ} (hl : 0 ≤ l) : pending (k+1) l w v → pending k l w v := by
  match k with
  | 0 => exact fun _ => trivial
  | 1 =>
    obtain ⟨_,hr,hm,hp,_⟩ := constants
    intro h
    have e : w < stepK*l := by simpa [pending,tailPortion,dyadicWidth] using h
    have a := e.trans_le (mul_le_mul_of_nonneg_right (hr.trans hm) hl)
    exact ⟨a.trans_le (mul_le_mul_of_nonneg_right hp hl),Or.inr a⟩
  | k+2 => exact fun h => lt_of_lt_of_le h (mul_le_mul_of_nonneg_right
      (width_anti (Nat.le_succ (k+2))) hl)

def site (L k x y : ℕ) := part k L ((L : ℝ) - max (x : ℝ) y) (min (x : ℝ) y)

private theorem pending_mono {M u v : ℕ} (hl : L ≤ M) (hx : u ≤ x) (hy : v ≤ y) (k : ℕ)
    (h : pending k M ((M : ℝ) - max (u : ℝ) v) (min (u : ℝ) v)) :
    pending k L ((L : ℝ) - max (x : ℝ) y) (min (x : ℝ) y) := by
  have l : (L : ℝ) ≤ M := by exact_mod_cast hl
  have a : (u : ℝ) ≤ x := by exact_mod_cast hx
  have b : (v : ℝ) ≤ y := by exact_mod_cast hy
  have shift (t : ℝ) (ht : t ≤ 1) (e : (M : ℝ) - max (u : ℝ) v < t*M) :
      (L : ℝ) - max (x : ℝ) y < t*L := by
    linarith only [max_le_max a b,e,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr l)]
  obtain ⟨hk,hr,hm,hp,h1⟩ := constants
  match k with
  | 0 => trivial
  | 1 =>
    obtain ⟨r,s⟩ := h
    refine ⟨shift _ (by linarith only [h1]) r,s.imp (fun e => ?_) (shift _ (by linarith only [hp,h1]))⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left l (hk.trans hr)) (e.trans_le (min_le_min a b))
  | k+2 => exact shift _ ((dyadicWidth_bounds k).2.trans (by linarith only [h1])) h

private theorem site_before {M u v : ℕ} (hl : L ≤ M) (hx : u ≤ x) (hy : v ≤ y)
    (s : site L i x y) (t : site M j u v) : j ≤ i := by
  by_contra! lt
  have h := (part_iff _ _ _ _).mp t |>.1
  have back (k : ℕ) (le : i+1 ≤ k) : pending k M ((M : ℝ) - max (u : ℝ) v) (min (u : ℝ) v) →
      pending (i+1) M ((M : ℝ) - max (u : ℝ) v) (min (u : ℝ) v) := by
    induction k, le using Nat.le_induction with
    | base => exact id
    | succ k _ ih => exact fun e => ih (nest k (Nat.cast_nonneg M) e)
  exact ((part_iff _ _ _ _).mp s).2 (pending_mono hl hx hy _ (back j lt h))

theorem site_exists (hl : L ≤ q+1) (hx : 0 < x) (hy : 0 < y) (sum : x+y ≤ L) :
    ∃ k < 2 * Nat.sqrt q + 2, site L k x y := by
  let P k := pending k L ((L : ℝ) - max (x : ℝ) y) (min (x : ℝ) y)
  have endp : ¬P (2 * Nat.sqrt q + 2) := by
    intro h
    have e : (x,y) ∈ omitted L (tailPortion (dyadicWidth (2 * Nat.sqrt q))) 0 0 :=
      mem_omitted.mpr ⟨hx,hy,sum,by simpa,by simpa,h⟩
    rw [omitted_tail_empty (dyadic_stop q L hl)] at e
    exact notMem_empty _ e
  have ex : ∃ k, ¬ P k := ⟨_,endp⟩
  have stop := Nat.find_spec ex
  have le := Nat.find_min' ex endp
  cases eq : Nat.find ex with
  | zero => rw [eq] at stop; exact False.elim (stop trivial)
  | succ k =>
    rw [eq] at stop le
    exact ⟨k,by omega,(part_iff _ _ _ _).mpr ⟨not_not.mp (Nat.find_min ex (by omega : k < Nat.find ex)),stop⟩⟩

/-- Row zero is the cube, row one is the uncompressed zeroth band. Only column
zero is occupied in these rows. Positive bands have the full portion sequence. -/
abbrev Index (q : ℕ) := Fin (Nat.sqrt q + 2) × Fin (2 * Nat.sqrt q + 2)

def arm (C q r k x y z : ℕ) : Prop :=
  let n := r-1
  base q n < z ∧ z ≤ base q n + q ∧ x+y ≤ side C q n ∧
    (if r = 1 then k = 0 else site (side C q n) k x y)

def holds (C q r k x y z : ℕ) : Prop :=
  if r = 0 then k = 0 ∧ x ≤ 2*q ∧ y ≤ 2*q ∧ z ≤ 2*q else
  arm C q r k x y z ∨ arm C q r k x z y ∨ arm C q r k y z x

variable {m p d : ℕ}

def cells (C q m p d : ℕ) (a : Index q) : Finset (Grid m p d) := univ.filter fun t =>
  holds C q a.1 a.2 (t.1.val+1) (t.2.1.val+1) (t.2.2.val+1)

theorem mem_cells {a : Index q} {t : Grid m p d} : t ∈ cells C q m p d a ↔
    holds C q a.1 a.2 (t.1.val+1) (t.2.1.val+1) (t.2.2.val+1) := by simp [cells]

private theorem locate (hq : 0 < q) (hz : 2*q < z) : ∃ n, base q n < z ∧ z ≤ base q n + q := by
  let n := (z-2*q-1)/q
  have a : n*q ≤ z-2*q-1 := Nat.div_mul_le_self _ _
  have b : z-2*q-1 < (n+1)*q := Nat.lt_mul_div_succ _ hq |>.trans_eq (Nat.mul_comm _ _)
  rw [Nat.succ_mul n q] at b
  exact ⟨n,by unfold base; omega,by unfold base; omega⟩

private theorem locate_le {u : ℕ} (left : base q i < u) (right : u ≤ base q j + q) : i ≤ j := by
  by_contra! h
  have le := Nat.mul_le_mul_right q (show j+1 ≤ i from h)
  rw [Nat.succ_mul] at le
  unfold base at *
  omega

private theorem choose_col (n : ℕ) (hl : L ≤ q+1) (hx : 0 < x) (hy : 0 < y) (sum : x+y ≤ L) :
    ∃ k < 2 * Nat.sqrt q + 2, if n+1 = 1 then k = 0 else site L k x y := by
  by_cases h : n+1 = 1
  · exact ⟨0,by omega,by simp [h]⟩
  simpa only [ite_eq_right h] using site_exists hl hx hy sum

private theorem arm_prev {a : Index q} {u v w : ℕ} (hq : 0 < q) (ha : a.1.val ≠ 0)
    (h : arm C q a.1 a.2 x y z) (hu : 0 < u) (hv : 0 < v) (hx : u ≤ x) (hy : v ≤ y) (hz : w ≤ z) :
    (u ≤ 2*q ∧ v ≤ 2*q ∧ w ≤ 2*q) ∨
      ∃ b ≤ a, b.1.val ≠ 0 ∧ arm C q b.1 b.2 u v w := by
  obtain ⟨_,right,sum,whereAt⟩ := h
  by_cases low : w ≤ 2*q
  · have := side_le (C := C) (q := q) (n := a.1.val-1)
    exact Or.inl ⟨by omega,by omega,low⟩
  obtain ⟨n,l,r⟩ := locate hq (lt_of_not_ge low)
  have le := locate_le l (hz.trans right)
  have sl := side_anti (C := C) (q := q) le
  have sm : u+v ≤ side C q n := (Nat.add_le_add hx hy).trans (sum.trans sl)
  obtain ⟨k,hk,s⟩ := choose_col n side_le hu hv sm
  have kl : k ≤ a.2.val := by
    split at s
    · omega
    rw [ite_eq_right (by omega)] at whereAt
    exact site_before sl hx hy whereAt s
  exact Or.inr ⟨(⟨n+1,by omega⟩,⟨k,hk⟩),⟨show n+1 ≤ a.1.val by omega,kl⟩,Nat.succ_ne_zero _,l,r,sm,s⟩

theorem predecessors (hq : 0 < q) (a : Index q) (t : Grid m p d) (ht : t ∈ cells C q m p d a)
    (u : Grid m p d) (le : u ≤ t) (out : u ∉ cells C q m p d a) :
    ∃ b < a, u ∈ cells C q m p d b := by
  have hx := Nat.succ_le_succ (show u.1.val ≤ t.1.val from le.1)
  have hy := Nat.succ_le_succ (show u.2.1.val ≤ t.2.1.val from le.2.1)
  have hz := Nat.succ_le_succ (show u.2.2.val ≤ t.2.2.val from le.2.2)
  suffices ∃ b ≤ a, u ∈ cells C q m p d b by
    obtain ⟨b,hb,h⟩ := this
    exact ⟨b,lt_of_le_of_ne hb (by rintro rfl; contradiction),h⟩
  have cube (x : u.1.val+1 ≤ 2*q) (y : u.2.1.val+1 ≤ 2*q) (z : u.2.2.val+1 ≤ 2*q) :
      ∃ b ≤ a, u ∈ cells C q m p d b :=
    ⟨(0,0),⟨Fin.zero_le _,Fin.zero_le _⟩,mem_cells.mpr (by simp [holds,x,y,z])⟩
  rw [mem_cells,holds] at ht
  split at ht
  · exact cube (hx.trans ht.2.1) (hy.trans ht.2.2.1) (hz.trans ht.2.2.2)
  rename_i ha
  rcases ht with h|h|h
  · rcases arm_prev hq ha h (by omega) (by omega) hx hy hz with ⟨x,y,z⟩|⟨b,hb,r,e⟩
    · exact cube x y z
    exact ⟨b,hb,mem_cells.mpr (by rw [holds,ite_eq_right r]; exact Or.inl e)⟩
  · rcases arm_prev hq ha h (by omega) (by omega) hx hz hy with ⟨x,z,y⟩|⟨b,hb,r,e⟩
    · exact cube x y z
    exact ⟨b,hb,mem_cells.mpr (by rw [holds,ite_eq_right r]; exact Or.inr (Or.inl e))⟩
  · rcases arm_prev hq ha h (by omega) (by omega) hy hz hx with ⟨y,z,x⟩|⟨b,hb,r,e⟩
    · exact cube x y z
    exact ⟨b,hb,mem_cells.mpr (by rw [holds,ite_eq_right r]; exact Or.inr (Or.inr e))⟩

/-- `s` is the sum of all pivot counts, `b` the sum of the two smallest. -/
def need (C q s b : ℕ) : Set (Index q) := {a | a.1.val ≤ 1 ∨
  (s ≤ side C q (a.1.val-1) ∧ (b : ℝ) ≤ width a.2 * side C q (a.1.val-1))}

theorem need_lower (C q s b : ℕ) : IsLowerSet (need C q s b) := by
  intro i j h hi
  have le : j.1.val ≤ i.1.val := h.1
  rcases hi with r|⟨u,v⟩
  · exact Or.inl (le.trans r)
  have e := side_anti (C := C) (q := q) (Nat.sub_le_sub_right le 1)
  exact Or.inr ⟨u.trans e,v.trans (mul_le_mul (width_anti h.2)
    (by exact_mod_cast e) (Nat.cast_nonneg _) (width_nonneg _))⟩

/-- The one-based envelope, before rounding heights and separating bands. -/
def high (C q s b x y z : ℕ) : Prop :=
  2*q < z ∧ ∃ L ≤ q+1, x+y ≤ L ∧ s ≤ L ∧ max x y + b ≤ L ∧
    27 * (z-2*q)^2 ≤ C * (q+1-L)^3

def required (C q s b x y z : ℕ) : Prop :=
  (x ≤ 2*q ∧ y ≤ 2*q ∧ z ≤ 2*q) ∨ high C q s b x y z ∨
    high C q s b x z y ∨ high C q s b y z x

private theorem site_width {b : ℕ} (e : max x y + b ≤ L) (h : site L i x y) :
    (b : ℝ) ≤ width i * L := by
  have a : max (x : ℝ) y + b ≤ L := by exact_mod_cast e
  have r := (part_iff _ _ _ _).mp h |>.1
  match i with
  | 0 => rw [width,one_mul]; exact_mod_cast (show b ≤ L by omega)
  | 1 => exact (le_sub_iff_add_le.mpr ((add_comm _ _).le.trans a)).trans (le_of_lt r.1)
  | k+2 => exact (le_sub_iff_add_le.mpr ((add_comm _ _).le.trans a)).trans (le_of_lt r)

private theorem cover_high {s b : ℕ} (hc : C ≤ 27) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) (h : high C q s b x y z) :
    ∃ a ∈ need C q s b, a.1.val ≠ 0 ∧ arm C q a.1 a.2 x y z := by
  obtain ⟨hz,L,hl,sum,tot,small,cost⟩ := h
  obtain ⟨n,l,r⟩ := locate hq hz
  have e : edge C q n L := (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left
    (show n*q ≤ z-2*q by unfold base at l; omega) 2)).trans cost
  have le := side_max hl e
  have hn := last_band hc hq (show 2 ≤ L by omega) e
  obtain ⟨k,hk,h⟩ := choose_col n side_le hx hy (sum.trans le)
  refine ⟨(⟨n+1,by omega⟩,⟨k,hk⟩),?_,Nat.succ_ne_zero _,l,r,sum.trans le,h⟩
  split at h
  · exact Or.inl (show n+1 ≤ 1 by omega)
  exact Or.inr ⟨tot.trans le,site_width (small.trans le) h⟩

theorem cover {s b : ℕ} (hc : C ≤ 27) (hq : 0 < q) (u : Grid m p d)
    (h : required C q s b (u.1.val+1) (u.2.1.val+1) (u.2.2.val+1)) :
    ∃ a ∈ need C q s b, u ∈ cells C q m p d a := by
  rcases h with ⟨x,y,z⟩|h|h|h
  · exact ⟨(0,0),Or.inl (Nat.zero_le _),mem_cells.mpr (by simp [holds,x,y,z])⟩
  · obtain ⟨a,ha,ne,e⟩ := cover_high hc hq (by omega) (by omega) h
    exact ⟨a,ha,mem_cells.mpr (by rw [holds,ite_eq_right ne]; exact Or.inl e)⟩
  · obtain ⟨a,ha,ne,e⟩ := cover_high hc hq (by omega) (by omega) h
    exact ⟨a,ha,mem_cells.mpr (by rw [holds,ite_eq_right ne]; exact Or.inr (Or.inl e))⟩
  · obtain ⟨a,ha,ne,e⟩ := cover_high hc hq (by omega) (by omega) h
    exact ⟨a,ha,mem_cells.mpr (by rw [holds,ite_eq_right ne]; exact Or.inr (Or.inr e))⟩

#check cover
#print axioms cover
#check need_lower
#print axioms need_lower
#check predecessors
#print axioms predecessors
end SliceCore.Block.Band.Geometry
