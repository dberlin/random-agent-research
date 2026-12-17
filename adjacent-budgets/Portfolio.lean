module
public import Runtime

@[expose] public section
namespace Adjacent.Portfolio
open Finset Filter Layout Protocol Product Adjacent.Uniform Hash
open scoped Classical
noncomputable section
variable {s b N : ℕ} {X Ω : Type} [Fintype X] [Fintype Ω]

theorem count_cover (P Q R : X → Prop) (h : ∀ x, P x → Q x ∨ R x) :
    count P ≤ count Q + count R := by
  unfold count
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x hx
  rcases h x (mem_filter.mp hx).2 with e|e
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)

abbrev Draws (s : ℕ) (Ω : Type) := Fin (s*4) → Ω

theorem repeat_error [Nonempty Ω] (ok : Ω → Prop) (F : Draws s Ω → Prop)
    (enough : Fintype.card Ω ≤ 4 * count ok) (fail : ∀ z, F z → ∀ j, ¬ok (z j)) :
    s * count F ≤ Fintype.card (Draws s Ω) := by
  let S := univ.filter ok
  let B := univ.filter F
  let send : ↥B → Fin (s*4) → ↥(Sᶜ : Finset Ω) := fun z i =>
    ⟨z.val i,mem_compl.mpr (fun h => fail _ (mem_filter.mp z.property).2 i (mem_filter.mp h).2)⟩
  have inj : Function.Injective send := fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  have bound := Fintype.card_le_of_injective send inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,card_compl,Fintype.card_fin] at bound
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul Nat.lt_two_pow_self.le bound).trans
    (amplify (card_le_univ S) enough Fintype.card_pos)

/-- A poor conditional probability can be charged entirely to the joint error.
Otherwise independent verified repetitions suffice; no YES-label oracle. -/
theorem joint_amplify [Nonempty Ω] (F : X × Draws s Ω → Prop) (B : X × Ω → Prop)
    (ok : X → Ω → Prop) (L : ℕ)
    (avg : s * count B ≤ L * Fintype.card (X × Ω))
    (per : ∀ x, Fintype.card Ω ≤ 8 * count (fun u => B (x,u)) ∨
      (Fintype.card Ω ≤ 4 * count (ok x)) ∨ ∀ z, ¬F (x,z))
    (fail : ∀ x z, F (x,z) → ∀ j, ¬ok x (z j)) :
    s * count F ≤ (1+8*L) * Fintype.card (X × Draws s Ω) := by
  let M := Fintype.card Ω
  let T := Fintype.card (Draws s Ω)
  let e := fun x => count fun u => B (x,u)
  let a := fun x => count fun u => F (x,u)
  have point (x : X) : s*a x*M ≤ T*M + (s*e x)*(8*T) := by
    rcases per x with large|enough|never
    · have le : a x ≤ T := card_le_univ _
      have h : M ≤ 8*e x := large
      apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left s le) h)
      apply le_trans _ (Nat.le_add_left _ _); exact le_of_eq (by ring)
    · have good : s*a x ≤ T := repeat_error (ok x) (fun z => F (x,z)) enough (fail x)
      exact (Nat.mul_le_mul_right M good).trans (Nat.le_add_right ..)
    have zero : a x = 0 := by simp [a,count,never]
    simp [zero]
  have total := sum_le_sum (s := univ) fun x _ => point x
  rw [← sum_mul,← mul_sum,sum_add_distrib,sum_const_nat (m := T*M) (fun _ _ => rfl),
    card_univ,← sum_mul,← mul_sum] at total
  rw [count_pair,Fintype.card_prod] at avg ⊢
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M from Fintype.card_pos)
  apply total.trans
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ avg) _)
  change Fintype.card X*(T*M) + L*(Fintype.card X*M)*(8*T) ≤ (1+8*L)*(Fintype.card X*T)*M
  exact le_of_eq (by ring)

variable (sim : Simulator) (sat : Accept) (p : Code s) (d : Fin 2)
  (A : Query s → Ω → Witness s)

abbrev Random (s : ℕ) (Ω : Type) := Draws s (Raw s × Ω)

def questionError (z : Query s × Ω) :=
  (∃ w, Hash.questions sim sat s d z.1 w) ∧ ¬Hash.questions sim sat s d z.1 (A z.1 z.2)

def tryLevel (y : Word s) (r : Raw s × Ω) (i : Fin (height s + 1)) :=
  let h := Nat.le_of_lt_succ i.isLt
  A (plant p h y ((trim h) r.1).1) r.2

def success (y : Word s) (r : Raw s × Ω) :=
  ∃ i, validExternal sat (command sim p) d y (tryLevel p A y r i)

/-- All attempts and all hash levels. Rank is used in the proof only. -/
def solve (y : Word s) (t : Random s Ω) : Witness s :=
  let trials := univ.filter fun j => success sim sat p d A y (t j)
  if h : trials.Nonempty then
    let r := t (trials.min' h)
    tryLevel p A y r (scan (fun i => validExternal sat (command sim p) d y (tryLevel p A y r i)))
  else fun _ => false

omit [Fintype Ω] in
theorem solve_hit (y : Word s) (t : Random s Ω) (j : Fin (s*4))
    (hit : success sim sat p d A y (t j)) : validExternal sat (command sim p) d y (solve sim sat p d A y t) := by
  let trials := univ.filter fun j => success sim sat p d A y (t j)
  have h : trials.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  unfold solve
  dsimp only
  rw [dite_eq_left h]
  exact scan_spec (mem_filter.mp (min'_mem trials h)).2

def externalError (z : Word s × Random s Ω) :=
  let y := command sim p z.1
  (∃ w, validExternal sat (command sim p) d y w) ∧
    ¬validExternal sat (command sim p) d y (solve sim sat p d A y z.2)

def lost (u : Word s × Raw s × Ω) :=
  retained (command sim p) u.1 u.2.1 ∧ questionError sim sat d A (posePair sim p u)

theorem loss_arithmetic {a b c M T : ℕ} (hs : 2 ≤ s)
    (h : s^5 * b ≤ 2*M) (le : a ≤ b*c) (scale : c*M ≤ 600000*s^4*T) :
    s*a ≤ 1200000*T := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < s^4)
  calc
    _ = s^5*a := by ring
    _ ≤ s^5*(b*c) := Nat.mul_le_mul_left _ le
    _ = s^5*b*c := by ring
    _ ≤ 2*M*c := Nat.mul_le_mul_right _ h
    _ = 2*(c*M) := by ring
    _ ≤ 2*(600000*s^4*T) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring

theorem joint_lost (hs : 2 ≤ s) (h : s^5 * count (questionError sim sat d A) ≤
    2*Fintype.card (Query s × Ω)) :
    s * count (lost sim sat p d A) ≤ 1200000 * Fintype.card (Word s × Raw s × Ω) := by
  have le : count (lost sim sat p d A) ≤ count (questionError sim sat d A) * 2^(height s+1) :=
    planted_density sim p _
  exact loss_arithmetic hs h le (density_scale (Ω := Ω) hs)

theorem external_search [Nonempty Ω] (hs : 2 ≤ s)
    (h : s^5 * count (questionError sim sat d A) ≤ 2*Fintype.card (Query s × Ω)) :
    s * count (externalError sim sat p d A) ≤ 9600001 * Fintype.card (Word s × Random s Ω) := by
  let f := command sim p
  apply joint_amplify _ (lost sim sat p d A) (fun x => success sim sat p d A (f x))
    1200000 (joint_lost sim sat p d A hs h)
  · intro x
    by_cases yes : ∃ w, validExternal sat f d (f x) w
    swap
    · exact Or.inr (Or.inr (fun _ hz => yes hz.1))
    have cover : count (fun z : Raw s × Ω => retained f x z.1) ≤
        count (fun z => lost sim sat p d A (x,z)) + count (success sim sat p d A (f x)) := by
      apply count_cover
      intro z hz
      let k := rank_le f x
      let r := (trim k z.1).1
      let q := plant p k (f x) r
      have iso := isolated_answers sim sat p k d (f x) r hz
      by_cases good : Hash.questions sim sat s d q (A q z.2)
      · exact Or.inr ⟨⟨rank f x,Nat.lt_succ_of_le k⟩,iso.2 _ good⟩
      exact Or.inl ⟨hz,iso.1 yes,good⟩
    rw [on_first] at cover
    have lo := Nat.mul_le_mul_right (Fintype.card Ω) (planted_probability f x)
    rw [Nat.mul_assoc,Nat.mul_assoc 8] at lo
    have bound := lo.trans (Nat.mul_le_mul_left 8 cover)
    rw [Fintype.card_prod]
    omega
  exact fun x z hz j hj => hz.2 (solve_hit sim sat p d A (f x) z j hj)

#print axioms joint_lost
#print axioms external_search
end
end Adjacent.Portfolio
