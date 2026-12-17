import SquareGeometry

/-!
Putting the finite search together without an oracle contract as an input.
The input obligations are instead local arithmetic descriptions of narrow
windows and wide tiles, their sizes/precision, and a global score certificate.
-/
namespace SquareSearch
open Moment DP

private theorem product_coprime {p : Nat} {ps : List Item}
    (h : ∀ t ∈ ps, p.Coprime t.1) (z : Item) (hz : z ∈ products ps) : p.Coprime z.1 := by
  induction ps generalizing z with
  | nil => simp [products] at hz; subst z; exact Nat.coprime_one_right _
  | cons t ps ih =>
    have ht := h t (by simp)
    have hi := ih (fun u hu => h u (by simp [hu]))
    rw [products] at hz
    rcases List.mem_append.mp hz with hm | hm
    · exact hi _ hm
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact (hi u hu).mul_right ht

def Independent (ps : List Item) :=
  (∀ t ∈ ps, 1 < t.1) ∧ ps.Pairwise fun p q => p.1.Coprime q.1

/-- Pairwise coprimality, not primality or any log accuracy, suffices for
distinct unrounded subset products. -/
theorem products_unique {ps : List Item} (h : Independent ps) :
    (products ps).Pairwise (fun x y => x.1 ≠ y.1) := by
  induction ps with
  | nil => simp [products]
  | cons p ps ih =>
    obtain ⟨large, cop⟩ := h
    obtain ⟨hc, ht⟩ := List.pairwise_cons.mp cop
    have hp := large p (by simp)
    have hi := ih ⟨fun q hq => large q (by simp [hq]), ht⟩
    rw [products, List.pairwise_append, List.pairwise_map]
    refine ⟨hi, hi.imp (fun he hmul => he (Nat.mul_right_cancel (by omega : 0 < p.1) hmul)), ?_⟩
    intro x hx y hy he
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    have hg := (product_coprime hc x hx).gcd_eq_one
    have hd : p.1 ∣ x.1 := by rw [he]; exact Nat.dvd_mul_left _ _
    rw [Nat.gcd_eq_left_iff_dvd.mpr hd] at hg
    omega

namespace Tiles

def labels (z : Source) := (z.1.1, z.2.1)

private theorem labels_unique {w : Plan} (hl : Independent w.left.items)
    (hr : Independent w.right.items) : w.pairs.Pairwise fun a b => labels a ≠ labels b := by
  have h := products_unique hl
  have g := products_unique hr
  unfold Plan.pairs
  generalize products w.left.items = xs at h ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    rw [List.flatMap_cons, List.pairwise_append, List.pairwise_map]
    refine ⟨g.imp (fun h he => h (congrArg Prod.snd he)), ih hxs, ?_⟩
    intro a ha b hb he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    have he' := congrArg Prod.fst he
    exact hx y hy he'

/-- Recover the two product labels from any eligible coefficient pair, e.g.
by evaluating the two absolute polynomial values at the selected slopes. -/
theorem site_unique {w : Plan} {eligible : Source → Bool} {site : Source → Point}
    (hl : Independent w.left.items) (hr : Independent w.right.items)
    (recover : Point → Nat × Nat)
    (h : ∀ z ∈ w.pairs, eligible z = true → recover (site z) = labels z) :
    ((w.pairs.filter eligible).map site).Nodup := by
  apply List.pairwise_map.mpr
  apply ((labels_unique hl hr).sublist List.filter_sublist).imp_of_mem
  intro a b ha hb hne he
  obtain ⟨ha, h₁⟩ := List.mem_filter.mp ha
  obtain ⟨hb, h₂⟩ := List.mem_filter.mp hb
  apply hne
  rw [← h a ha h₁, ← h b hb h₂, show site a = site b from he]

end Tiles

structure Projected (F : Field) (X K : Nat) (e : Rat) : Prop where
  positive : 0 < F.A
  tolerance : 0 ≤ e
  rows : ∀ r ∈ F.rows, ∃ p : Projection, r = p.row F.A ∧ ∀ k < F.d, ∀ x, F.Valid k x →
    (2^k ≤ X / 2^k →
      let w := p.small k x
      w.Valid ∧ Nonempty (Window.Geometry w F.A k x p.value) ∧
      ∃ P D, w.masks.length ≤ P ∧ w.ys.length ≤ D * 2^k ∧ w.queries.length ≤ D * 2^k ∧
        P*(D+1) + D ≤ K) ∧
    (X / 2^k < 2^k →
      let w := p.large k x
      w.left.Valid ∧ w.right.Valid ∧
      (∃ g : Tiles.Geometry w F.A k x p.value, density F.A k * (fringe F.A k g.r g.s : Rat) ≤ e) ∧
      ∃ H, (w.left.cap + 1) * w.left.M ≤ H * (1 + X / 2^k) ∧
        (w.right.cap + 1) * w.right.M ≤ H * (1 + X / 2^k) ∧
        w.left.rate w.blocks.length H + w.right.rate w.blocks.length H ≤ K)

variable {F G : Field} {X K : Nat} {e f : Rat}

theorem Projected.certified (h : Projected F X K e) : Certified F X K e := by
  apply certify h.positive h.tolerance
  intro r hr
  obtain ⟨p, he, hp⟩ := h.rows r hr
  refine ⟨p, he, fun k hk x hx => ⟨fun hn => ?_, fun hw => ?_⟩⟩
  · obtain ⟨valid, ⟨geom⟩, lengths⟩ := (hp k hk x hx).1 hn
    exact ⟨valid, Window.narrow_geometry geom, lengths⟩
  · obtain ⟨hl, hr, ⟨geom, ht⟩, mesh⟩ := (hp k hk x hx).2 hw
    obtain ⟨truth, edge, bound, eq⟩ := Tiles.wide_geometry geom
    exact ⟨hl, hr, ⟨truth, edge, _, bound, eq, ht⟩, mesh⟩

/-- Conditional, finite, end-to-end proper-divisor theorem. `total` charges
projection table visits, compression passes, leaf visits, and a user-specified
charge C per candidate. No bound on the cost of building the plans, rational
arithmetic, or the arithmetic extraction algorithm follows from this theorem. -/
theorem factor_from_projections (h : Projected F X K e) (g : Projected G X K f)
    {p : Score} {a : Rat} (hp : Expansion F G p a)
    (margin : a * (drift F.d e + drift G.d f) < joint F.law G.law p)
    (C N : Nat) (hn : 1 < N) (extract : Pair → Int × Int)
    (witness : ∀ x ∈ support F.law, ∀ y ∈ support G.law, 0 < p x y → Squares N (extract (x,y))) :
    (factor F G X C N extract).2 ≤ total F G X K C + C ∧
      ∃ d, (factor F G X C N extract).1 = some d ∧ 1 < d ∧ d < N ∧ d ∣ N :=
  search_factor h.certified g.certified hp margin C N hn extract witness

-- Small executable integration case. Both thresholds are crossed (W = 2, 1).
-- A singleton event uses the empty subset on each projection. This tests
-- retention, not a construction of arithmetic certificates for general N.
private def singleton (o target : Point) : Field :=
  let p : Projection := {
    value := fun x => if x = target then 1 else 0
    small := fun k x => ⟨[target.2], [fun _ => decide (InBox 1 k x target)], [⟨0,0,1⟩]⟩
    large := fun k x =>
      let axis : Tiles.Axis := ⟨1, 1, 1, []⟩
      ⟨axis, axis, [(fun _ => decide (InBox 1 k x target), fun _ => true)]⟩ }
  ⟨1, 2, o, [p.row 1]⟩

#guard (factor (singleton (1,0) (4,1)) (singleton (0,0) (1,2)) 1 1 15
  (fun z => if z == ((4,1),(1,2)) then (z.1.1, z.2.1) else (0,0))).1 == some 3

#print axioms products_unique
#print axioms Tiles.site_unique
#print axioms Projected.certified
#print axioms factor_from_projections
end SquareSearch
