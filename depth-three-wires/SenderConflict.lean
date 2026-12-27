import SenderAvoid
import SenderFunding

/-! The height-four outer cut. Count pairs of raw sites backwards from a
continuing gate, and avoid them before installing the script. The cut used
for this count must be the very same cut used to pay for the transcript. -/
namespace DepthThree.Sender.Conflict
open Finset Placement Hierarchy Chronology.Funding
noncomputable section

variable {n W c s M z ℓ : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
  (G₀ : Wiring V W) (site : Fin n ↪ V) (S : Finset V) (v : ℕ)

/-- For counting only, also stop at gates of indegree greater than `v`.
The last gate must continue, unlike a contact charged to the transcript. -/
def blocked := S ∪ univ.filter fun x => v < pins G₀.dst x

def cone (p : ℕ × V) : Finset (Fin n) :=
  let T := blocked G₀ S v
  univ.filter fun a => p.2 ∈ G₀.hit {site a} T p.1 \ T

lemma cone_bound (j : ℕ) (x : V) : (cone G₀ site S v (j,x)).card ≤ v^(j+1) := by
  induction j generalizing x with
  | _ =>
    by_cases stop : x ∈ blocked G₀ S v
    · simp [cone,stop]
    have small : (G₀.prevSet {x}).card ≤ v := by
      have bound : pins G₀.dst x ≤ v := le_of_not_gt fun lt =>
        stop (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt⟩))
      exact card_image_le.trans (by simpa only [pins,mem_singleton] using bound)
    first
    | rw [pow_one]
      refine (card_le_card_of_injOn site ?_ site.injective.injOn).trans small
      intro a ha
      obtain ⟨y,hy,prev⟩ := G₀.cross (X := {site a}) (mem_sdiff.mp (mem_filter.mp ha).2).1
        (mem_singleton_self x)
      rwa [mem_singleton.mp hy] at prev
    | rename_i j ih
      rw [pow_succ' v (j+1)]
      refine (card_le_card ?_).trans ((card_biUnion_le_card_mul (G₀.prevSet {x})
        (fun y => cone G₀ site S v (j,y)) _ (fun y _ => ih y)).trans (Nat.mul_le_mul_right _ small))
      intro a ha
      have hit := (mem_sdiff.mp (mem_filter.mp ha).2).1
      change x ∈ G₀.hit {site a} (blocked G₀ S v) (j+1) at hit
      rw [Wiring.hit] at hit
      obtain ⟨y,hy,prev⟩ := G₀.cross hit (mem_singleton_self x)
      exact mem_biUnion.mpr ⟨y,prev,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

omit [Fintype V] in
private def gates := range 2 ×ˢ univ.image G₀.dst

/-- The union of cliques on the cones, with loops deleted. A gate appearing
at both depths is indexed twice, so the two paths must have equal length. -/
def bad (a : Fin n) : Finset (Fin n) :=
  (((gates G₀).filter fun p => a ∈ cone G₀ site S v p).biUnion (cone G₀ site S v)).erase a

theorem mem_bad {a b : Fin n} : b ∈ bad G₀ site S v a ↔ b ≠ a ∧
    ∃ j < 2, ∃ x, a ∈ cone G₀ site S v (j,x) ∧ b ∈ cone G₀ site S v (j,x) := by
  rw [bad,mem_erase,mem_biUnion]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨⟨j,x⟩,hp,hb⟩
    obtain ⟨hg,ha⟩ := mem_filter.mp hp
    exact ⟨j,mem_range.mp (mem_product.mp hg).1,x,ha,hb⟩
  · rintro ⟨j,hj,x,ha,hb⟩
    have used : x ∈ univ.image G₀.dst := by
      have hit : x ∈ G₀.hit {site a} (blocked G₀ S v) j := (mem_sdiff.mp (mem_filter.mp ha).2).1
      cases j <;> rw [Wiring.hit] at hit <;> exact Finset.image_mono G₀.dst (filter_subset _ _) hit
    exact ⟨(j,x),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj,used⟩,ha⟩,hb⟩

theorem symmetric {a b : Fin n} (adj : b ∈ bad G₀ site S v a) : a ∈ bad G₀ site S v b := by
  obtain ⟨ne,j,hj,x,ha,hb⟩ := (mem_bad ..).mp adj
  exact (mem_bad ..).mpr ⟨ne.symm,j,hj,x,hb,ha⟩

/-- Ordered degree sum, even before the initial purge. Parallel pins and
shared ancestors only overcount. No bound on fanout is needed. -/
theorem degree_sum (U : Finset (Fin n)) :
    ∑ a ∈ U, (bad G₀ site S v a).card ≤ 2*W*v^4 := by
  let A := cone G₀ site S v
  have limit (p : ℕ × V) (hp : p ∈ gates G₀) : (A p).card ≤ v^2 := by
    have h : p.1 < 2 := mem_range.mp (mem_product.mp hp).1
    refine (cone_bound G₀ site S v p.1 p.2).trans ?_
    by_cases hv : v = 0
    · simp [hv]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ ∑ a ∈ U, ∑ p ∈ gates G₀, if a ∈ A p then (A p).card else 0 := by
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter]
      exact (card_le_card (erase_subset ..)).trans card_biUnion_le
    _ = ∑ p ∈ gates G₀, (U ∩ A p).card * (A p).card := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_ite_mem, sum_const, smul_eq_mul]
    _ ≤ ∑ _p ∈ gates G₀, v^4 := by
      refine sum_le_sum fun p hp => ?_
      rw [show v^4 = v^2 * v^2 by ring]
      exact Nat.mul_le_mul ((card_le_card inter_subset_right).trans (limit p hp)) (limit p hp)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, gates, card_product, card_range]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_image_le.trans (by simp)))

variable {G₀ site} {U : Finset (Fin n)} {w : ℕ → ℕ} {L : List Slot}
  {q : Packed U (fun a => pins G₀.src (site a)) w L}

/-- No two distinct outer sites have a common continuing gate in layers one
or two. The statement uses ordinary hits, with no auxiliary indegree cutoff. -/
def Separate (G₀ : Wiring V W) (site : Fin n ↪ V) (S : Finset V)
    (q : Packed U (fun a => pins G₀.src (site a)) w L) : Prop :=
  ∀ j < 2, ∀ x, ∀ a ∈ q.roots 0, ∀ b ∈ q.roots 0,
    x ∈ G₀.hit {site a} S j \ S → x ∈ G₀.hit {site b} S j \ S → a = b

variable (B : G₀.Bands c s 1 M 1)

private lemma retained {a : Fin n} (safe : site a ∉ B.purge) (j : ℕ) (hj : j < 2)
    (x : V) (hx : x ∈ G₀.hit {site a} B.stops j \ B.stops) :
    a ∈ cone G₀ site B.stops (B.f 1) (j,x) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change x ∈ G₀.hit {site a} (blocked G₀ B.stops (B.f 1)) j \ blocked G₀ B.stops (B.f 1)
  induction j generalizing x with
  | _ =>
    have sm := B.left_small le_rfl (disjoint_singleton_left.mpr safe) _ hj x hx
    have lim := sm.trans_le (B.mono (show _ ≤ 1 by omega))
    refine mem_sdiff.mpr ⟨?_,fun h => ?_⟩
    · first
      | exact (mem_sdiff.mp hx).1
      | rename_i j ih
        rw [Wiring.hit]
        have hit := (mem_sdiff.mp hx).1
        rw [Wiring.hit] at hit
        obtain ⟨e,he,rfl⟩ := mem_image.mp hit
        exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,ih (by omega) _
          (mem_filter.mp he).2⟩,rfl⟩
    · rcases mem_union.mp h with stop|large
      · exact (mem_sdiff.mp hx).2 stop
      · exact (mem_filter.mp large).2.not_ge ((Nat.le_add_left _ _).trans lim.le)

theorem separate (safe : ∀ a ∈ U, site a ∉ B.purge)
    (avoid : q.Avoids (bad G₀ site B.stops (B.f 1))) : Separate G₀ site B.stops q := by
  intro j hj x a ha b hb ax bx
  have left := retained B (safe a (q.kept (mem_filter.mp ha).1)) j hj x ax
  have right := retained B (safe b (q.kept (mem_filter.mp hb).1)) j hj x bx
  by_contra ne
  have adj := (mem_bad G₀ site B.stops (B.f 1)).mpr ⟨Ne.symm ne,j,hj,x,left,right⟩
  exact (lt_or_gt_of_ne ne).elim (fun lt => avoid a ha b hb lt adj)
    (fun gt => avoid b hb a ha gt (symmetric _ _ _ _ adj))

omit [Fintype V] in
private lemma source {X : Finset (Fin n)} {S : Finset V} {j : ℕ} {x : V}
    (hx : x ∈ G₀.hit (X.map site) S j \ S) :
    ∃ a ∈ X, x ∈ G₀.hit {site a} S j \ S := by
  induction j generalizing x with
  | _ =>
    obtain ⟨hit,cont⟩ := mem_sdiff.mp hx
    rw [Wiring.hit] at hit
    obtain ⟨e,he,rfl⟩ := mem_image.mp hit
    have h := (mem_filter.mp he).2
    first
    | obtain ⟨a,ha,eq⟩ := mem_map.mp h
      exact ⟨a,ha,mem_sdiff.mpr ⟨mem_image.mpr ⟨e,mem_filter.mpr
        ⟨mem_univ _,mem_singleton.mpr eq.symm⟩,rfl⟩,cont⟩⟩
    | rename_i j ih
      obtain ⟨a,ha,src⟩ := ih h
      exact ⟨a,ha,mem_sdiff.mpr ⟨mem_image.mpr ⟨e,mem_filter.mpr
        ⟨mem_univ _,src⟩,rfl⟩,cont⟩⟩

omit [Fintype V] in
/-- In particular take `R` to be row reads and `P` to be control reads.
A meeting at a stop is allowed: it is the inputs to that gate that split. -/
theorem Separate.disjoint {S : Finset V} (sep : Separate G₀ site S q)
    {R P : Finset (Fin n)} (hr : R ⊆ q.roots 0) (hp : P ⊆ q.roots 0)
    (dis : Disjoint R P) (j : ℕ) (hj : j < 2) :
    Disjoint (G₀.hit (R.map site) S j \ S) (G₀.hit (P.map site) S j \ S) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,ha,ax⟩ := source hx
  obtain ⟨b,hb,bx⟩ := source hy
  have eq := sep j hj x a (hr ha) b (hp hb) ax bx
  exact disjoint_left.mp dis ha (eq.symm ▸ hb)

private lemma budget (cp : 6 ≤ c) (large : 1280 ≤ z) (base : z ≤ s) (wire : W ≤ z*n) :
    8 * (2*W*(B.f 1)^4) ≤ n * (B.width / 80 + 1) := by
  have vz := base.trans (B.base 1)
  have absorb : 1280*z*(B.f 1)^4 ≤ B.width := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (large.trans vz) vz)).trans ?_
    rw [← sq,← pow_add]
    exact Nat.pow_le_pow_right (by omega) cp
  have bound : 16*z*(B.f 1)^4 ≤ B.width / 80 + 1 := by
    apply Nat.le_succ_of_le
    rw [Nat.le_div_iff_mul_le (by decide)]
    exact le_trans (le_of_eq (by ring)) absorb
  exact (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 wire))).trans
    (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left n bound))

/-- Keep the chosen outer band visible: a `Wiring.Spec` alone only gives
some stops and does not assert smallness for their continuing paths. -/
theorem install {r : ℕ → ℕ} {D : Finset V} (site : Fin n ↪ V)
    (scale : Scale n W 4 c z ℓ r) (cp : 6 ≤ c)
    (outer : G₀.Bands c (r 3) 1 (4000*z) 1) (eq : r 4 = outer.width)
    (sub : outer.purge ⊆ D) (stock : 249*n ≤ 250*(univ.map site \ D).card)
    (spec : ∀ t, 2 ≤ t → t ≤ 4 → G₀.Spec c (4000*z) 2 t (r (t-1)) (r t) D)
    (g : G) :
    ∃ (U : Finset (Fin n)) (q : Packed U (fun a => pins G₀.src (site a))
      (width 4 r) (script g (n/r 4) 4 (width 4 r))) (stops : ℕ → Finset V),
      Cuts q 4 c stops ∧ stops 3 = ∅ ∧ stops 0 = outer.stops ∧ Separate G₀ site (stops 0) q := by
  let w := width 4 r
  have wide : 40 ≤ w 0 := le_trans (by decide) scale.huge.2
  have fits : w 0 ≤ n := (Nat.le_self_pow (by decide : 100 ≠ 0) (r 4)).trans scale.room.le
  have large : 1280 ≤ z := le_trans (by decide) scale.huge.1
  have base := (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans
    (scale.widths.lower (by omega) 3 (by decide) (by decide))
  let A := univ.filter fun a => site a ∉ D
  have count : 249*n ≤ 250*A.card := by
    rw [← card_map (s := A) site]
    refine stock.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp mem
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,out⟩,rfl⟩
  have pay := (Nat.mul_le_mul_left 8 (degree_sum G₀ site outer.stops (outer.f 1) A)).trans
    (budget outer cp large base scale.wire)
  rw [← eq] at pay
  obtain ⟨U,keep,q,avoid⟩ := physical_avoiding g (fun a => pins G₀.src (site a)) _
    (by decide : 2 ≤ 4) scale.shape wide fits count pay
  have safe (a) (ha : a ∈ U) : site a ∉ D := (mem_filter.mp (keep ha)).2
  have clean (a) (ha : a ∈ U) : site a ∉ outer.purge := fun e => safe a ha (sub e)
  obtain ⟨stops,cut,last⟩ := choose_cuts q wide safe spec
  let T := Function.update stops 0 outer.stops
  have root : T 0 = outer.stops := Function.update_self ..
  refine ⟨U,q,T,⟨?_,?_⟩,(Function.update_of_ne (by decide : 3 ≠ 0) ..).trans last,root,
    root.symm ▸ separate outer clean avoid⟩
  · intro i hi
    by_cases zero : i = 0
    · subst i
      rw [root,show width 4 r 0 = outer.width from eq]
      exact outer.stop_bill
    rw [show T i = stops i from Function.update_of_ne zero ..]
    exact cut.stop i hi
  · intro i hi
    by_cases zero : i = 0
    · subst i
      rw [root]
      have free : Disjoint ((q.roots 0).map site) outer.purge := by
        refine disjoint_left.mpr fun x hx => ?_
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
        exact clean _ (q.kept (mem_filter.mp ha).1)
      have cost := pins_le G₀.src (U.map site)
      rw [sum_map] at cost
      have bill := (Nat.mul_le_mul_left _ eq.ge).trans (q.roots_bill 0 cost wide)
      refine (outer.contact_bill (by omega) le_rfl (h := 4) (d := 2) cp le_rfl free).trans ?_
      rw [sum_map]
      exact Nat.mul_le_mul_left 4 (Nat.add_le_add_right bill _)
    rw [show T i = stops i from Function.update_of_ne zero ..]
    exact cut.hits i hi

/-- Construct all four scales at the existing inverse-hierarchy threshold.
Only the first three widths are taken from `sender_budget`, so the last
band witness is available for both the graph and the actual cuts. -/
theorem place_four (G₀ : Wiring V W) (site : Fin n ↪ V) (cp : 6 ≤ c)
    (size : ceilingAt 4 (divisor c 4 * (minimum 4 ℓ + cutoff c + 1000*4*4 + allowance 4)) < n)
    (wire : W ≤ rate 4 n / divisor c 4 * n) (g : G) :
    ∃ r, Scale n W 4 c (rate 4 n / divisor c 4) ℓ r ∧
      ∃ (U : Finset (Fin n)) (q : Packed U (fun a => pins G₀.src (site a))
        (width 4 r) (script g (n/r 4) 4 (width 4 r))) (stops : ℕ → Finset V),
        Cuts q 4 c stops ∧ stops 3 = ∅ ∧ Separate G₀ site (stops 0) q := by
  let z := rate 4 n / divisor c 4
  have large : minimum 4 ℓ + cutoff c + 1000*4*4 + allowance 4 ≤ z :=
    eventual_scale _ _ _ _ size
  have zp : 0 < z := by omega
  have mp : 0 < 4000*z := by omega
  obtain ⟨r₀,D,init,bill,inner⟩ := G₀.sender_budget (by positivity : 0 < z^2) mp
    (by decide : 0 < 3) (by omega : 3+2 ≤ c)
  have grow (t) (lo : 2 ≤ t) (hi : t ≤ 3) : r₀ (t-1) ≤ r₀ t :=
    (Nat.le_self_pow (by omega : c ≠ 0) _).trans (inner t lo hi).1
  have base : z^2 ≤ r₀ 3 := init.ge.trans ((grow 2 le_rfl (by decide)).trans
    (grow 3 (by decide) le_rfl))
  have sp := (Nat.pow_pos zp).trans_le base
  obtain ⟨outer⟩ := G₀.choose_bands (by omega : 0 < c) sp mp 1 1
  let r := Function.update r₀ 4 outer.width
  have prev (i) (hi : i < 4) : r i = r₀ i := Function.update_of_ne hi.ne ..
  have eq : r 4 = outer.width := Function.update_self ..
  have all (t) (lo : 2 ≤ t) (hi : t ≤ 4) :
      G₀.Spec c (4000*z) 2 t (r (t-1)) (r t) (D ∪ outer.purge) := by
    rw [prev _ (by omega)]
    by_cases top : t = 4
    · subst t
      rw [eq]
      exact ⟨Nat.pow_le_pow_left (outer.base 1) c,outer.bound,outer.stops,outer.stop_bill,
        fun _ safe => outer.contact_bill sp le_rfl (h := 4) (d := 2) cp le_rfl
          (Disjoint.mono_right subset_union_right safe)⟩
    rw [prev t (by omega)]
    exact Wiring.Spec.enlarge G₀ (inner t lo (by omega)) subset_union_left
  have wr : Widths c 4 z r := ⟨(prev 1 (by decide)).trans init,
    fun t lo hi => ⟨(all t lo hi).1,(all t lo hi).2.1⟩⟩
  have shape := fit_widths (by decide : 2 ≤ 4) (by omega : 2 ≤ c)
    (show allowance 4 ≤ r 1 by
      rw [wr.init]
      exact (by omega : allowance 4 ≤ z).trans (Nat.le_self_pow (by decide) z)) all
  have scale : Scale n W 4 c z ℓ r := ⟨le_rfl,by omega,wr,shape,
    wr.inverse_width (by omega) (by omega) le_rfl (Nat.mul_div_le ..),by omega,wire⟩
  have stock : 249*n ≤ 250*(univ.map site \ (D ∪ outer.purge)).card := by
    have pin : 2*W ≤ n*(2*z) := (Nat.mul_le_mul_left 2 wire).trans_eq (by unfold z; ring)
    have single : 2000*(2*W/(4000*z)) ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*z)
      exact le_trans (le_of_eq (by ring)) ((Nat.div_mul_le_self _ (4000*z)).trans pin)
    have pair : 8000*(2*W/(z^2)^2) ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*z)
      calc
        _ = (2*W/(z^2)^2) * (16000*z) := by ring
        _ ≤ (2*W/(z^2)^2) * (z^2)^2 := Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_right z (by omega : 16000 ≤ z)).trans
            (by rw [← sq]; exact Nat.le_self_pow (by decide) _))
        _ ≤ _ := (Nat.div_mul_le_self ..).trans pin
    have extra := outer.purge_bill sp mp (h := 4) (d := 2) cp le_rfl
    have fewer : 2*W/(r₀ 3)^2 ≤ 2*W/(z^2)^2 :=
      Nat.div_le_div_left (Nat.pow_le_pow_left base _) (by positivity)
    have lost := card_union_le D outer.purge
    have left := le_card_sdiff (D ∪ outer.purge) (univ.map site)
    rw [card_map,card_univ,Fintype.card_fin] at left
    omega
  have last : r 3 = r₀ 3 := prev 3 (by decide)
  have finish (out : G₀.Bands c (r 3) 1 (4000*z) 1) (width_eq : r 4 = out.width)
      (sub : out.purge ⊆ D ∪ outer.purge) := install site scale cp out width_eq sub stock all g
  have result := by
    rw [last] at finish
    exact finish outer eq subset_union_right
  obtain ⟨U,q,stops,cut,zero,_,sep⟩ := result
  exact ⟨r,scale,U,q,stops,cut,zero,sep⟩

#check mem_bad
#print axioms mem_bad
#check symmetric
#print axioms symmetric
#check degree_sum
#print axioms degree_sum
#check Separate.disjoint
#print axioms Separate.disjoint
#check install
#print axioms install
#check place_four
#print axioms place_four

end
end DepthThree.Sender.Conflict
