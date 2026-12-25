module
public import ExactRails

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset Unbounded
open scoped Classical
noncomputable section

variable {N t : ℕ}

private abbrev SeedIndex (N : ℕ) := Bool × Fin (2^(groups N - labels N))

private def seedPattern (v : Valid N) (r : SeedIndex N) : Group N → Bool :=
  let s := Fin.ofNat (2^labels N) (r.1.toNat + 1)
  (selectPattern (reader N) s (v.count s) v.le r.2).val

private def halfStart (t : ℕ) : Fin (Fintype.card (Letter t) / 2) :=
  ⟨0, by
    rw [Fintype.card_fin]
    exact Nat.div_pos (Nat.le_self_pow (by omega : 2 * (t + 12) ≠ 0) 2) (by decide)⟩

private def seedWire (N t : ℕ) (i : Group N × Bool) : ℕ :=
  (flatten N t 1 ((0,()),i.1,(halves t).symm (i.2,halfStart t))).val

private theorem seedWire_injective (N t : ℕ) : Function.Injective (seedWire N t) := by
  intro i j h
  have eq : (((0 : Fin 1),()),i.1,(halves t).symm (i.2,halfStart t)) =
      (((0 : Fin 1),()),j.1,(halves t).symm (j.2,halfStart t)) :=
    (flatten N t 1).injective (Fin.ext h)
  exact Prod.ext (congrArg (fun a => a.2.1) eq)
    (congrArg Prod.fst ((halves t).symm.injective (congrArg (fun a => a.2.2) eq)))

private def seedTerm (t : ℕ) (r : SeedIndex N) : Choices N [t] :=
  (r.1, fun _ => ((0 : Fin 1),r.2,fun _ => halfStart t))

private theorem seed_hit (v : Valid N) (t : ℕ) (r : SeedIndex N) :
    railHit v [t] (seedWire N t) (single (seedPattern v r)) (seedTerm t r) := by
  rintro ⟨⟨⟩,j⟩
  exact ⟨(j,seedPattern v r j),rfl,by simp [single]⟩

/-- Even an unrestricted matching term has to hit the unique selected
    symbol of each group. Only the two seed labels need room. -/
private theorem seed_unique (large : 16 ≤ depth N) (v : Valid N) (r : SeedIndex N)
    (d : Choices N [t]) (hit : railHit v [t] (seedWire N t) (single (seedPattern v r)) d) :
    d = seedTerm t r := by
  let c := seedTerm t r
  have same (j : Group N) :
      symbol v t (keyAt v [] d.1 ()) (d.2 ()).2 j =
      symbol v t (keyAt v [] c.1 ()) (c.2 ()).2 j := by
    obtain ⟨⟨k,b⟩,eq,on⟩ := hit ((),j)
    have parts : (((d.2 ()).1,()),j,symbol v t (keyAt v [] d.1 ()) (d.2 ()).2 j) =
        (((0 : Fin 1),()),k,(halves t).symm (b,halfStart t)) :=
      (flatten N t 1).injective (Fin.ext eq)
    have jk : j = k := congrArg (fun a => a.2.1) parts
    subst k
    have hb : b = seedPattern v r j := by simpa only [single, decide_eq_true_eq] using on
    subst b
    exact congrArg (fun a => a.2.2) parts
  have room := label_room (l:=[]) large (by simp [Fits]) (by simp)
  obtain ⟨old,digit⟩ := recover_digit v
    (lt_of_le_of_lt (key_lt v [] d.1 ()) room) (lt_of_le_of_lt (key_lt v [] c.1 ()) room)
    (d := (d.2 ()).2) (d' := (c.2 ()).2) same
  refine Prod.ext (recover_choices large v (l:=[]) (by simp [Fits]) (by simp)
    (funext fun ⟨⟩ => old)) ?_
  funext ⟨⟩
  exact Prod.ext (Subsingleton.elim (α := Fin 1) _ _) digit

private theorem seed_degree (large : 16 ≤ depth N) (v : Valid N) (t : ℕ)
    (f : Promise (Cube (Group N × Bool)))
    (legal : ∀ r : SeedIndex N, f (single (seedPattern v r)) = some r.1) :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 → groups N / 4 ≤ udeg (ordinary _) f ε := by
  intro ε hε lt
  by_contra! small
  obtain ⟨p,deg,err⟩ := udeg_spec (ordinary _) f hε
  -- Ignore the within-half indices: the full digit permutation then
  -- witnesses indistinguishability of the projected binary patterns.
  let sample (s : Bool × Digit N t) := single (seedPattern v (s.1,s.2.1))
  let x := fun i s => (ordinary (Group N × Bool)).coord i (sample s)
  have pull := deg.subst sample (y:=x) (fun i => Deg.var i)
  rw [mul_one] at pull
  have swap (S : Finset (Group N × Bool)) (size : S.card < groups N / 4) :
      ∃ e : Equiv.Perm (Bool × Digit N t), ∀ s,
        (e s).1 = Bool.not s.1 ∧ ∀ i ∈ S, x i (e s) = x i s := by
    choose g hg using fun b : Bool => digit_swap (t:=t) large v b.toNat (!b).toNat
      (S.image Prod.fst) (card_image_le.trans_lt size)
    let flip : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
    refine ⟨Equiv.prodShear flip g, ?_⟩
    rintro ⟨b,d⟩
    refine ⟨rfl,fun i hi => ?_⟩
    have same : seedPattern v (!b,(g b d).1) i.1 = seedPattern v (b,d.1) i.1 :=
      congrArg Prod.fst ((halves t).symm.injective (hg b d i.1 (mem_image_of_mem Prod.fst hi)))
    exact congrArg (fun a => sgn (single (fun _ : Group N => a) i)) same
  have zero := local_orthogonal Prod.fst x swap pull small
  have pos (s : Bool × Digit N t) : 0 < sgn s.1 * p (sample s) := by
    have close : |p (sample s) - sgn s.1| < 1 :=
      (err _ _ (legal (s.1,s.2.1))).trans_lt lt
    obtain ⟨lo,hi⟩ := abs_lt.mp close
    cases h : s.1 <;> simp [h, sgn] at lo hi ⊢ <;> linarith
  let _ : Nonempty (Bool × Digit N t) := ⟨(false,0,fun _ => halfStart t)⟩
  exact (sum_pos (fun s _ => pos s) univ_nonempty).ne' zero

/-- Two physical wires per group suffice for a nonconstant seed promise
    of approximate degree at least one quarter of the number of groups
    at every nonnegative error below one. -/
theorem rail_seed (large : 16 ≤ depth N) (v : Valid N) (t : ℕ) :
    ∃ f : Promise (Cube (Group N × Bool)), Nonempty (Rails v [t] f) ∧
      Nonconstant f ∧ ∀ ε : ℝ, 0 ≤ ε → ε < 1 → groups N / 4 ≤ udeg (ordinary _) f ε := by
  let input (r : SeedIndex N) := single (seedPattern v r)
  let f : Promise (Cube (Group N × Bool)) := fun x =>
    if h : ∃ r, input r = x then some h.choose.1 else none
  have legal (r : SeedIndex N) : f (input r) = some r.1 := by
    have h : ∃ s, input s = input r := ⟨r,rfl⟩
    rw [show f (input r) = some h.choose.1 from dite_eq_left h]
    have hit : railHit v [t] (seedWire N t) (input r) (seedTerm t h.choose) :=
      (congrArg (fun x => railHit v [t] (seedWire N t) x (seedTerm t h.choose))
        h.choose_spec).mp (seed_hit v t h.choose)
    exact congrArg (fun c => some (colorAt N [t] c)) (seed_unique large v r _ hit)
  refine ⟨f, ⟨⟨seedWire N t,seedWire_injective N t,?_,?_⟩⟩,
    fun b => ⟨input (b,0),legal (b,0)⟩, seed_degree large v t f legal⟩
  · intro i
    exact (flatten N t 1 ((0,()),i.1,(halves t).symm (i.2,halfStart t))).isLt
  · intro x b hx
    unfold f at hx
    split at hx
    · next h =>
        have hb := Option.some.inj hx
        rw [← h.choose_spec]
        exact ⟨seedTerm t h.choose, seed_hit v t _, hb, seed_unique large v h.choose⟩
    · contradiction

#check rail_seed
#print axioms rail_seed
end
end PartialComposition.Secret.Linear
