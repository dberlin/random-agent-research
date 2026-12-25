module
public import FixedUnique
public import AddressDegree
public import ExactComposition
public import RouteShift

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset Unbounded
open scoped Classical
noncomputable section

variable {N d : ℕ} {P : Printed N}

/-- Extra ones are harmless provided every matching term still uses
    only the planted support. Competing terms need not respect the routing. -/
theorem Access.planted_legal (a : Access N (plan N) P) (large : 16 ≤ depth N)
    {c : Choices N (plan N)} (hc : Fixed N (plan N) c) {x : Cube (Fin N)}
    (plant : ∀ i, supportInput (valid large) c i = true → x i = true)
    (guarded : ∀ b : Choices N (plan N),
      (∀ p, ∃ i : Fin N, keyAt (valid large) (plan N) b p = i.val ∧ x i = true) →
      ∀ p, ∃ q, keyAt (valid large) (plan N) b p = keyAt (valid large) (plan N) c q) :
    P.family.promise x = some (colorAt N (plan N) c) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  rw [P.family.legal]
  refine ⟨(a.unrank c).val, ⟨(a.unrank c).property, ?_⟩, a.color c, ?_⟩
  · intro j
    obtain ⟨p,rfl⟩ := a.place.surjective j
    exact plant _ ((supportInput_true ..).mpr ⟨p,(a.key (valid large) c p).symm⟩)
  · intro w hw
    obtain ⟨b,hb⟩ := a.unrank.surjective ⟨w,hw.1⟩
    have val : (a.unrank b).val = w := congrArg Subtype.val hb
    have eq : b = c := by
      apply fixed_unique large (valid large) total.le chain hc
      apply guarded
      intro p
      refine ⟨P.family.key w (a.place p),?_,hw.2 _⟩
      rw [← a.key (valid large) b p, val]
    exact val.symm.trans (congrArg (fun z => (a.unrank z).val) eq)

theorem Access.support_legal (a : Access N (plan N) P) (large : 16 ≤ depth N)
    {c : Choices N (plan N)} (hc : Fixed N (plan N) c) :
    P.family.promise (supportInput (valid large) c) = some (colorAt N (plan N) c) := by
  refine a.planted_legal large hc (fun _ h => h) ?_
  intro b hits p
  obtain ⟨i,eq,h⟩ := hits p
  obtain ⟨q,hq⟩ := (supportInput_true ..).mp h
  exact ⟨q,eq.trans hq.symm⟩

abbrev Routed (N : ℕ) := {c : Choices N (plan N) // Fixed N (plan N) c}

def assignment (large : 16 ≤ depth N) (c : Routed N) := supportInput (valid large) c.val

def output (c : Routed N) := colorAt N (plan N) c.val

/-- Simultaneous color reversal on a set of actual Boolean input bits. -/
theorem support_swap (large : 16 ≤ depth N) (S : Finset (Fin N))
    (small : S.card < Signal.cost (valid large) 0 (plan N)) :
    ∃ e : Equiv.Perm (Routed N), ∀ c, output (e c) = Bool.not (output c) ∧
      ∀ i ∈ S, assignment large (e c) i = assignment large c i := by
  choose loc read using fixed_read (valid large) (plan N)
  obtain ⟨e,he⟩ := Signal.routed_swap large (S.image loc) (card_image_le.trans_lt small)
  let f : Equiv.Perm (Routed N) := Equiv.subtypeEquiv e (fun c => (he c).2.2.symm)
  refine ⟨f,fun c => ⟨(he c.val).1,fun i hi => ?_⟩⟩
  exact read i (f c).val c.val (f c).property c.property
    ((he c.val).2.1 _ (mem_image_of_mem loc hi))

theorem support_orthogonal [Fintype (Routed N)] (large : 16 ≤ depth N)
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p) (small : d < Signal.cost (valid large) 0 (plan N)) :
    ∑ c : Routed N, sgn (output c) * p (assignment large c) = 0 := by
  let x := fun i c => (ordinary (Fin N)).coord i (assignment large c)
  have pull := deg.subst (assignment large) (y:=x) (fun i => Deg.var i)
  rw [mul_one] at pull
  refine local_orthogonal output x ?_ pull small
  intro S size
  obtain ⟨e,he⟩ := support_swap large S size
  exact ⟨e,fun c => ⟨(he c).1,fun i hi => congrArg sgn ((he c).2 i hi)⟩⟩

theorem support_failure (large : 16 ≤ depth N) {p : Cube (Fin N) → ℝ}
    (deg : Deg (ordinary _).coord d p) (small : d < Signal.cost (valid large) 0 (plan N)) :
    ∃ r : Routed N, sgn (output r) * p (assignment large r) ≤ 0 := by
  by_contra! positive
  let _ : Fintype (Choices N (plan N)) := Fintype.ofEquiv _ (unpack N (plan N))
  obtain ⟨c,hc⟩ := fixed_nonempty N (plan N)
  let _ : Nonempty (Routed N) := ⟨⟨c,hc⟩⟩
  exact (sum_pos (fun r _ => positive r) univ_nonempty).ne' (support_orthogonal large deg small)

/-- No off-promise bound, and no uniform positive margin, is required. -/
theorem Access.promise_sign (a : Access N (plan N) P) (large : 16 ≤ depth N)
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p)
    (sign : ∀ x b, P.family.promise x = some b → 0 < sgn b * p x) : Signal.cost (valid large) 0 (plan N) ≤ d := by
  by_contra! small
  obtain ⟨r,bad⟩ := support_failure large deg small
  exact bad.not_gt (sign _ _ (a.support_legal large r.property))

theorem Access.promise_degrees (a : Access N (plan N) P) (large : 16 ≤ depth N)
    {ε : ℝ} (lo : 0 ≤ ε) (hi : ε < 1) :
    Signal.cost (valid large) 0 (plan N) ≤ udeg (ordinary _) P.family.promise ε ∧
    udeg (ordinary _) P.family.promise ε ≤ P.width := by
  obtain ⟨p,deg,err⟩ := udeg_spec (ordinary _) P.family.promise lo
  refine ⟨a.promise_sign large deg ?_, udeg_le ⟨P.family.exact_degree.1,?_⟩⟩
  · intro x b legal
    have error := abs_le.mp (err x b legal)
    cases b <;> norm_num [sgn] at error ⊢ <;> linarith
  · intro x b legal
    simpa only [P.family.exact_degree.2 x b legal, sub_self, abs_zero] using lo

/-- Simultaneous separation on the indexed list of Theorem 2''. -/
theorem linear_promise_degrees (large : 16 ≤ depth N) :
    ∃ P : Printed N, Nonempty (Access N (plan N) P) ∧ P.width = groups N ^ (plan N).length ∧
      N < 2^68 * bdeg P.family.promise ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → Signal.cost (valid large) 0 (plan N) ≤ udeg (ordinary _) P.family.promise ε ∧
        udeg (ordinary _) P.family.promise ε ≤ P.width := by
  obtain ⟨P,_,_,hard,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  refine ⟨P,⟨a⟩,?_,hard,fun _ lo hi => a.promise_degrees large lo hi⟩
  exact (Fintype.card_congr ((position N (plan N)).trans a.place)).symm.trans (Fintype.card_fin _)

#check Access.planted_legal
#print axioms Access.planted_legal
#check support_failure
#print axioms support_failure
#check Access.support_legal
#print axioms Access.support_legal
#check support_swap
#print axioms support_swap
#check support_orthogonal
#print axioms support_orthogonal
#check Access.promise_sign
#print axioms Access.promise_sign
#check Access.promise_degrees
#print axioms Access.promise_degrees
#check linear_promise_degrees
#print axioms linear_promise_degrees
end
end PartialComposition.Secret.Linear
