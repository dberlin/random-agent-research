module

public import Windows

@[expose] public section
namespace MonoidRestrictions.Physical
open Components Separators
noncomputable section

variable {I M : Type} [Monoid M] {R : ℕ} {hit : I → ℕ → Prop}
  {l : List (Window I)} (w : Finset I → ℕ → M)

private theorem split (B : Finset I) {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    piece w B a c = piece w B a b * piece w B b c := by
  have eq : List.range' a (b-a) ++ List.range' b (c-b) = List.range' a (c-a) := by
    simpa only [Nat.add_sub_of_le ab, show b-a+(c-b) = c-a by omega] using
      List.range'_append_1 (s := a) (m := b-a) (n := c-b)
  unfold piece
  rw [← eq, List.map_append, List.prod_append]

theorem cut (B : Finset I) {a b c : ℕ} (ab : a ≤ b) (bc : b < c) :
    piece w B a c = piece w B a b * w B b * piece w B (b+1) c := by
  rw [split w B (ab.trans (Nat.le_succ _)) bc, split w B ab (Nat.le_succ b)]
  simp [piece]

def cross (z : Window I) : Step I M where
  owner := some z.site
  gap := fun b => piece w (if b then {z.site} else ∅) (z.lo+1) z.hi
  next := w ∅ z.hi

def connect (z y : Window I) : Step I M where
  owner := none
  gap := fun _ => piece w ∅ (z.hi+1) y.lo
  next := w ∅ y.lo

/-- Each occupied span contributes one transition, regardless of its number
of physical reads. Fixed stretches are transitions in their own right. -/
def chain (z : Window I) : List (Window I) → List (Step I M)
  | [] => [cross w z]
  | y :: ys => cross w z :: connect w z y :: chain y ys

theorem chain_owners (z : Window I) (zs : List (Window I)) :
    owners (chain w z zs) = (z :: zs).map Window.site := by
  induction zs generalizing z with
  | nil => rfl
  | cons y ys ih =>
    change z.site :: owners (chain w y ys) = z.site :: (y :: ys).map Window.site
    rw [ih]

variable [Fintype M] [DecidableEq M]

private theorem passes {p q : ℕ} (pq : p < q) (qr : q < R) (B : Finset I)
    (a c : M) (left : w B p = a) (right : w B q = c)
    (ha : rank (w B p) = rank (piece w B 0 R))
    (hc : rank (w B q) = rank (piece w B 0 R)) :
    ∃ u v : M, rank a ≤ rank (u*a*piece w B (p+1) q*c*v) ∧
      rank c ≤ rank (u*a*piece w B (p+1) q*c*v) := by
  subst a c
  refine ⟨piece w B 0 p, piece w B (q+1) R, ?_⟩
  have eq : piece w B 0 R = piece w B 0 p * w B p * piece w B (p+1) q * w B q *
      piece w B (q+1) R := by
    rw [cut w B (Nat.zero_le p) (pq.trans qr), cut w B pq qr]
    simp only [mul_assoc]
  rw [← eq]
  exact ⟨ha.le,hc.le⟩

/-- A bridge never relies on the rank of an untested simultaneous change. -/
theorem chain_tested (h : Layout R hit l) (tests : Tests R hit w)
    (fixed : ∀ z ∈ l, ∀ B, w B z.lo = w ∅ z.lo ∧ w B z.hi = w ∅ z.hi)
    (z : Window I) (zs : List (Window I)) (sub : (z :: zs).Sublist l) :
    Tested (w ∅ z.lo) (chain w z zs) := by
  have lo (y) (hy : y ∈ l) := tests y.site (y.lo+1) (h.ends y hy).1 y.lo (Or.inl rfl)
  have hi (y) (hy : y ∈ l) := tests y.site (y.hi-1) (h.ends y hy).2 y.hi
    (Or.inr (by have := (h.bounds y hy).1; omega))
  have move (x) (hx : x ∈ l) (b : Bool) :=
    let B : Finset I := if b then {x.site} else ∅
    have hb : B = ∅ ∨ B = {x.site} := by unfold B; split <;> simp
    passes w (Nat.lt_of_succ_lt (h.bounds x hx).1) (h.bounds x hx).2 B _ _
      (fixed x hx B).1 (fixed x hx B).2 (lo x hx B hb) (hi x hx B hb)
  induction zs generalizing z with
  | nil =>
    rw [chain]
    exact ⟨move z (sub.subset List.mem_cons_self), trivial⟩
  | cons y ys ih =>
    have hz := sub.subset List.mem_cons_self
    have hy := sub.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have zy : z.hi < y.lo := (List.pairwise_cons.mp (h.sorted.sublist sub)).1 y List.mem_cons_self
    rw [chain]
    refine ⟨move z hz,fun _ => ?_,ih y (List.Sublist.trans (List.sublist_cons_self ..) sub)⟩
    have yr : y.lo < R := by have := h.bounds y hy; omega
    exact passes w zy yr ∅ _ _ rfl rfl (hi z hz ∅ (.inl rfl)) (lo y hy ∅ (.inl rfl))

#print axioms chain_tested
end
end MonoidRestrictions.Physical
