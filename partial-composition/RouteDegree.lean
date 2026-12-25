module
public import RouteCover
public import RouteInterpolate
public import ParityStage

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open Finset
open scoped Classical
noncomputable section
variable {N d : ℕ} {P : Printed N}

theorem product_floor (large : 16 ≤ depth N) :
    (4 * groups N / 11 + 1) ^ (plan N).length ≤ cost (valid large) 0 (plan N) := by
  have aux (l : List ℕ) (fit : Fits N l) (chain : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) :
      ParityPrice.dist N ^ l.length ≤ cost (valid large) 0 l := by
    induction l with
    | nil => simp [cost]
    | cons t l ih =>
      rw [List.length_cons, pow_succ, cost, Nat.add_zero]
      exact Nat.mul_le_mul (ih fit.tail.1 chain.tail)
        (ParityPrice.local_distance large (valid large) (label_room large fit.tail.1 chain.tail))
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  exact aux (plan N) total.le chain

/-- At each position the possible addresses are disjoint from those at
    every other position. Their input bits therefore form a one-hot vector. -/
theorem read_position (a : Access N (plan N) P) (large : 16 ≤ depth N)
    (p : Place N (plan N)) :
    ∃ f : Cube (Fin N) → ℝ, Deg (ordinary _).coord 1 f ∧
      ∀ c : Routed N, f (assignment large c) = sgn (bit (valid large) (plan N) c.val p) := by
  let index (c : Routed N) := P.family.key (a.unrank c.val).val (a.place p)
  let S := univ.filter fun i : Fin N => ∃ c : Routed N, index c = i
  let term (i : Fin N) (x : Cube (Fin N)) :=
    sgn (i.val.testBit (RecoveryBound.target (plan N))) * ((1 + (ordinary _).coord i x) / 2)
  refine ⟨fun x => ∑ i ∈ S, term i x, Deg.sum S term (fun i _ =>
    (((Deg.constant 1).add (Deg.var i)).div 2).smul _), fun c => ?_⟩
  have idx (r : Routed N) : (index r).val = keyAt (valid large) (plan N) r.val p :=
    a.key (valid large) r.val p
  have on : assignment large c (index c) = true :=
    (supportInput_true ..).mpr ⟨p,(idx c).symm⟩
  have mem : index c ∈ S := mem_filter.mpr ⟨mem_univ _,c,rfl⟩
  change (∑ i ∈ S, term i (assignment large c)) = _
  rw [sum_eq_single_of_mem (index c) mem]
  · change sgn _ * ((1 + sgn (assignment large c (index c))) / 2) = _
    rw [on,idx c]; unfold bit; norm_num [sgn]
  · intro i hi ne
    have off : assignment large c i = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨q,hq⟩ := (supportInput_true ..).mp hit
      obtain ⟨r,hr⟩ := (mem_filter.mp hi).2
      have eq := fixed_place_eq (valid large) c.property r.property
        (hq.trans ((congrArg Fin.val hr.symm).trans (idx r)))
      subst q
      exact ne (Fin.ext (hq.symm.trans (idx c).symm))
    change sgn _ * ((1 + sgn (assignment large c i)) / 2) = 0
    rw [off]; norm_num [sgn]

/-- On the routed supports, strict sign and exact interpolation have
    the same degree. The upper polynomial need not work on other legal inputs. -/
theorem routed_degree (a : Access N (plan N) P) (large : 16 ≤ depth N) (d : ℕ) :
    let A := cost (valid large) 0 (plan N)
    ((∃ f : Cube (Fin N) → ℝ, Deg (ordinary _).coord d f ∧
      ∀ c : Routed N, f (assignment large c) = sgn (output c)) ↔ A ≤ d) ∧
    ((∃ f : Cube (Fin N) → ℝ, Deg (ordinary _).coord d f ∧
      ∀ c : Routed N, 0 < sgn (output c) * f (assignment large c)) ↔ A ≤ d) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  obtain ⟨S,size,det⟩ := routed_reads large (plan N) total.le chain
  obtain ⟨f,deg,ok⟩ := interpolate (assignment large) output S
    (fun c => bit (valid large) (plan N) c.val) (fun p _ => read_position a large p)
    (fun x y => det x.val y.val x.property y.property)
  rw [size] at deg
  have pos (b : Bool) : 0 < sgn b * sgn b := by rw [← sq,sgn_sq]; norm_num
  constructor
  · constructor
    · rintro ⟨g,h,exact_on⟩
      by_contra! small
      obtain ⟨c,bad⟩ := support_failure large h small
      rw [exact_on c] at bad
      exact bad.not_gt (pos _)
    · exact fun le => ⟨f,deg.mono le,ok⟩
  · constructor
    · rintro ⟨g,h,sign⟩
      by_contra! small
      obtain ⟨c,bad⟩ := support_failure large h small
      exact bad.not_gt (sign c)
    · exact fun le => ⟨f,deg.mono le,fun c => by rw [ok c]; exact pos _⟩

#check product_floor
#print axioms product_floor
#check read_position
#print axioms read_position
#check routed_degree
#print axioms routed_degree
end
end PartialComposition.Secret.Linear.Signal
