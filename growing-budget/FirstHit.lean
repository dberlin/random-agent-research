module

public import Extraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

/-- One term per marked point in each list. A term is specified by its
positions and the values at its indexing point. -/
structure Lists (m r w : ℕ) where
  domain : Finset (Input m)
  support : Input m → Fin r → Finset (Fin m)
  width : ∀ y ∈ domain, ∀ i, (support y i).card ≤ w

namespace Lists
variable {m r w : ℕ} (L : Lists m r w)

def agrees (x y : Input m) (i : Fin r) := ∀ j ∈ L.support y i, x j = y j

def candidates (x : Input m) (i : Fin r) : Finset (Input m) := by
  classical
  exact L.domain.filter fun y => L.agrees x y i

/-- Select the first matching term, ordered by the integer represented.
Outside the marked domain, a failure of the entire list returns the input. -/
def first (x : Input m) (i : Fin r) : Input m := by
  classical
  exact if h : (L.candidates x i).Nonempty then
    (exists_min_image _ value h).choose else x

theorem first_spec {x : Input m} (hx : x ∈ L.domain) (i : Fin r) :
    L.first x i ∈ L.domain ∧ L.agrees x (L.first x i) i ∧
    ∀ y ∈ L.domain, L.agrees x y i → value (L.first x i) ≤ value y := by
  classical
  have ne : (L.candidates x i).Nonempty :=
    ⟨x, mem_filter.mpr ⟨hx, fun _ _ => rfl⟩⟩
  unfold first
  rw [dite_eq_left ne]
  obtain ⟨hmin,hord⟩ := (exists_min_image (L.candidates x i) value ne).choose_spec
  refine ⟨(mem_filter.mp hmin).1,(mem_filter.mp hmin).2,?_⟩
  exact fun y hy he => hord y (mem_filter.mpr ⟨hy,he⟩)

def touched (x : Input m) (i : Fin r) := L.support (L.first x i) i

def SameWhite (R : Finset (Fin r)) (x y : Input m) := ∀ i ∉ R, L.first x i = L.first y i

theorem white_avoids {R : Finset (Fin r)} {x y : Input m}
    (hx : x ∈ L.domain) (hy : y ∈ L.domain) (same : L.SameWhite R x y)
    {j : Fin m} (diff : x j ≠ y j) {i : Fin r} (hi : i ∉ R) : j ∉ L.touched x i := by
  intro hit
  apply diff
  have h := (L.first_spec hx i).2.1 j hit
  rw [same i hi] at h
  unfold touched at hit
  rw [same i hi] at hit
  exact h.trans ((L.first_spec hy i).2.1 j hit).symm

end Lists

namespace Program
variable {m N r w t : ℕ} {P : Program m N} {v : Fin (r+1) → Fin N}

/-- A common-cut fiber is a marked subset of an intersection of `r`
width-`w` decision lists, even if each input has many witnessing paths. -/
theorem decision_lists (H : Finset (Input m)) (fit : ∀ x ∈ H, P.Fits w t v x) :
    ∃ L : Lists m r w, L.domain = H ∧ ∀ x ∈ L.domain, ∀ i : Fin r,
      ∀ A : Finset (Fin m), Disjoint (L.touched x i) A →
        P.Avoids (v i.castSucc) (v i.succ) (quota w t i) A x := by
  classical
  have ex : ∀ x : Input m, ∀ i : Fin r, ∃ l, x ∈ H → P.Path (v i.castSucc) (v i.succ) l ∧
      Hits x l ∧ l.length = quota w t i := by
    intro x i
    by_cases h : x ∈ H
    · obtain ⟨l,hl⟩ := fit x h i
      exact ⟨l,fun _ => hl⟩
    · exact ⟨[],fun he => (h he).elim⟩
  choose path hpath using ex
  let bits := fun x i => ((path x i).map Prod.fst).toFinset
  have width (x) (hx : x ∈ H) (i) : (bits x i).card ≤ w := by
    unfold bits
    apply le_trans (List.toFinset_card_le _)
    rw [List.length_map, (hpath x i hx).2.2]
    exact min_le_left _ _
  let L : Lists m r w := ⟨H,bits,width⟩
  refine ⟨L,rfl,?_⟩
  intro x hx i A hA
  obtain ⟨hy,eq,_⟩ := L.first_spec hx i
  obtain ⟨hp,hh,hl⟩ := hpath (L.first x i) i hy
  have mem (j) (hj : j ∈ path (L.first x i) i) : j.1 ∈ L.touched x i :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩)
  exact ⟨_,hp,fun j hj => (eq j.1 (mem j hj)).trans (hh j hj),hl,
    fun j hj => disjoint_left.mp hA (mem j hj)⟩
end Program

/-- The two numerical margins used by the asymmetric counting argument.
`M` counts live bits, `d` the number of completions and `z` the number of
successful anchors outside the exception. -/
structure Margins (M a b c d z : ℕ) : Prop where
  pos : 0 < z * d * (M-c).choose b
  red : 3 * (M.choose b:ℝ) * side a ≤ d * ((M-c).choose b:ℝ)
  white : 3 * (M.choose b:ℝ) * ((M.choose a:ℝ)*2^(M-b)) * side b ≤ z * ((M-c).choose b:ℝ)

/-- The one-sided output required of the entropy argument. These are
statements about finite lists alone, with no graph or number theory. -/
structure Cells {m r w : ℕ} (L : Lists m r w) (s : Scale) (E : Finset (Input m)) where
  live : Finset (Fin m)
  Z : Finset (Input m)
  marked : Z ⊆ L.domain
  outside : Disjoint Z E
  fixed : ∀ x ∈ Z, ∀ y ∈ Z, ∀ i ∉ live, x i = y i
  R : Finset (Fin r)
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  A : Input m → Finset (Fin m)
  U : ∀ z, Finset (Bits (A z))
  positions : ∀ z ∈ Z, A z ⊆ live ∧ (A z).card = a
  count : ∀ z ∈ Z, (U z).card = d
  varying : ∀ z ∈ Z, ∀ j ∈ A z, ∃ y ∈ L.domain, L.SameWhite R z y ∧ z j ≠ y j
  completions : ∀ z ∈ Z, ∀ u ∈ U z,
    let y := fun j => if h : j ∈ A z then u ⟨j,h⟩ else z j
    y ∈ L.domain ∧ L.SameWhite R z y ∧
      ((A z) ∪ (live ∩ R.biUnion (L.touched y))).card ≤ c
  margins : Margins live.card a b c d Z.card
  lower : exp (-(3 * (s.H:ℝ) * log 2)) * s.p * m ≤ a
  order : a ≤ b
  upper : (b:ℝ) ≤ 2 * s.p * m
  ratio : b ≤ 2^17 * s.H * a

namespace Cells
variable {m N r w t T : ℕ} {P : Program m N} {v : Fin (r+1) → Fin N}
    {L : Lists m r w} {s : Scale} {E : Finset (Input m)} (C : Cells L s E)

/-- The cell conditions imply the precise red/white program hypotheses. -/
def seeds (paths : ∀ x ∈ L.domain, ∀ i : Fin r, ∀ A : Finset (Fin m), Disjoint (L.touched x i) A →
    P.Avoids (v i.castSucc) (v i.succ) (Program.quota w t i) A x) : Seeds P r w t v where
  live := C.live
  Z := C.Z
  fixed := C.fixed
  R := C.R
  a := C.a
  b := C.b
  c := C.c
  d := C.d
  A := C.A
  U := C.U
  queries := fun z u => (C.A z) ∪ (C.live ∩ C.R.biUnion
    (L.touched (fun j => if h : j ∈ C.A z then u ⟨j,h⟩ else z j)))
  positions := C.positions
  count := C.count
  footprint := by
    intro z hz u hu
    exact ⟨subset_union_left,union_subset (C.positions z hz).1 inter_subset_left,
      (C.completions z hz u hu).2.2⟩
  red := by
    intro z hz u hu i hi
    apply paths _ (C.completions z hz u hu).1
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨hl,hn⟩ := mem_sdiff.mp h
    exact hn (mem_union_right _ (mem_inter.mpr ⟨hl,mem_biUnion.mpr ⟨i,hi,hj⟩⟩))
  white := by
    intro z hz i hi
    apply paths z (C.marked hz)
    apply disjoint_left.mpr
    intro j hj hA
    obtain ⟨y,hy,same,diff⟩ := C.varying z hz j hA
    exact L.white_avoids (C.marked hz) hy same diff hi hj

include C in
theorem rectangle (paths : ∀ x ∈ L.domain, ∀ i : Fin r, ∀ A : Finset (Fin m), Disjoint (L.touched x i) A →
    P.Avoids (v i.castSucc) (v i.succ) (Program.quota w t i) A x)
    (hs : v 0 = P.source) (he : v (Fin.last r) = P.sink) (ht : t ≤ T) :
    ∃ (z : Input m) (A B : Finset (Fin m)), z ∉ E ∧ s.Admissible A B ∧ ProductAt P T A B z := by
  let S := C.seeds paths
  have enough : S.Enough := by
    have h : Margins S.live.card S.a S.b S.c S.d S.Z.card := C.margins
    have hp : 0 < (S.Z.card:ℝ) * S.d * ((S.live.card-S.c).choose S.b:ℝ) := by exact_mod_cast h.pos
    unfold Seeds.Enough
    nlinarith only [hp, mul_le_mul_of_nonneg_left h.red (Nat.cast_nonneg (α := ℝ) S.Z.card),
      mul_le_mul_of_nonneg_left h.white (Nat.cast_nonneg (α := ℝ) S.d)]
  obtain ⟨z,hz,B,hb,disj,prod⟩ := S.extract enough hs he ht
  refine ⟨z,S.A z,B,disjoint_left.mp C.outside hz,?_,prod⟩
  refine ⟨disj,?_,?_,?_,?_⟩
  · rw [(S.positions z hz).2]; exact C.lower
  · rw [(S.positions z hz).2,hb]; exact C.order
  · rw [hb]; exact C.upper
  · rw [(S.positions z hz).2,hb]; exact C.ratio
end Cells

#print axioms Program.decision_lists
#print axioms Cells.rectangle
end GrowingBudget
