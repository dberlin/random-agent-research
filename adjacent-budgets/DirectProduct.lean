module
public import Asymptotic
public import Batching

@[expose] public section
namespace Adjacent.Product
open Finset Filter
open scoped Classical
noncomputable section
theorem half {X d r : ℕ} (hd : d ≤ X) (hr : X ≤ r*d) (hX : 0 < X) :
    2*(X-d)^r ≤ X^r := by
  let a := X-d
  have e : X = a+d := (Nat.sub_add_cancel hd).symm
  have bern : ∀ k, a^(k+1) + k*d*a^k ≤ X^k*a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ (a^(k+1)+k*d*a^k)*X := by
          rw [e]
          exact le_trans (Nat.le_add_right _ (k*d^2*a^k)) (le_of_eq (by ring))
        _ ≤ X^k*a*X := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  by_cases ha : a = 0
  · have hn : r ≠ 0 := by rintro rfl; simp at hr; omega
    change 2*a^r ≤ _
    simp [ha,zero_pow hn]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero ha)
  calc
    _ = a^(r+1)+a*a^r := by change 2*a^r*a = _; ring
    _ ≤ a^(r+1)+r*d*a^r :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : a ≤ r*d)) _
    _ ≤ _ := bern r

theorem amplify {X d r s : ℕ} (hd : d ≤ X) (hr : X ≤ r*d) (hX : 0 < X) :
    2^s*(X-d)^(s*r) ≤ X^(s*r) := by
  rw [Nat.mul_comm s r,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (half hd hr hX) _

variable {X Y W Ω : Type} {q T : ℕ}

abbrev Tape (X Ω : Type) (q : ℕ) := (Fin q → X) × Ω
abbrev Algorithm (Y W Ω : Type) (q : ℕ) := (Fin q → Y) → Ω → Fin q → W

variable (sample : X → Y) (verify : Y → W → Prop) (A : Algorithm Y W Ω q)

def solved (u : Tape X Ω q) (j : Fin q) :=
  verify (sample (u.1 j)) (A (sample ∘ u.1) u.2 j)

def allYes (u : Tape X Ω q) := ∀ j, (∃ w, verify (sample (u.1 j)) w) → solved sample verify A u j

/-- An embedded question requires no access to a preimage of the external
sample. Try every position with the same background batch. -/
def proposed (y : Y) (u : Tape X Ω q) (j : Fin q) :=
  A (Function.update (sample ∘ u.1) j y) u.2 j

def hit (y : Y) (u : Tape X Ω q) :=
  ∃ j, verify y (proposed sample A y u j)

def search [Inhabited W] (y : Y) (u : Fin T → Tape X Ω q) : W :=
  if h : (univ.filter fun i => hit sample verify A y (u i)).Nonempty then
    let i := (univ.filter fun i => hit sample verify A y (u i)).min' h
    let tr := proposed sample A y (u i)
    if h' : (univ.filter fun j => verify y (tr j)).Nonempty then
      tr ((univ.filter fun j => verify y (tr j)).min' h')
    else default
  else default

theorem search_hit [Inhabited W] (y : Y) (u : Fin T → Tape X Ω q)
    (h : ∃ i, hit sample verify A y (u i)) : verify y (search sample verify A y u) := by
  let s := univ.filter fun i => hit sample verify A y (u i)
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using h
  have ht := (mem_filter.mp (min'_mem s hs)).2
  let t := univ.filter fun j => verify y (proposed sample A y (u (s.min' hs)) j)
  have h' : t.Nonempty := by simpa [t,Finset.Nonempty,hit] using ht
  rw [search,dite_eq_left hs]
  dsimp only
  rw [dite_eq_left h']
  exact (mem_filter.mp (min'_mem t h')).2

variable [Fintype X] [Fintype Ω]

theorem occurrences (x : X) (j : Fin q) :
    (univ.filter fun u : Tape X Ω q => u.1 j = x ∧ solved sample verify A u j).card *
      Fintype.card X ≤ count (hit sample verify A (sample x)) := by
  let G := univ.filter fun u : Tape X Ω q => u.1 j = x ∧ solved sample verify A u j
  let H := univ.filter (hit sample verify A (sample x))
  let f : ↥G × X → Tape X Ω q := fun w =>
    (Function.update w.1.val.1 j w.2,w.1.val.2)
  have maps : ∀ w, f w ∈ H := by
    rintro ⟨⟨⟨u,c⟩,hu⟩,a⟩
    obtain ⟨hx,hj⟩ := (mem_filter.mp hu).2
    change u j = x at hx
    refine mem_filter.mpr ⟨mem_univ _,j,?_⟩
    have eq : Function.update (sample ∘ Function.update u j a) j (sample x) = sample ∘ u := by
      funext i
      by_cases he : i = j
      · simp [he,hx]
      simp [Function.update_of_ne he]
    change verify (sample x) (A (Function.update (sample ∘ Function.update u j a) j (sample x)) c j)
    rw [eq,← hx]; exact hj
  let f' : ↥G × X → ↥H := fun w => ⟨f w,maps w⟩
  have inj : Function.Injective f' := by
    rintro ⟨⟨⟨u,c⟩,hu⟩,a⟩ ⟨⟨⟨v,d⟩,hv⟩,b⟩ eq
    have e : (Function.update u j a,c) = (Function.update v j b,d) := congrArg Subtype.val eq
    have ec : c = d := congrArg Prod.snd e
    have eu : Function.update u j a = Function.update v j b := congrArg Prod.fst e
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ec)) ?_
    · change u = v
      funext i
      by_cases he : i = j
      · subst i; exact (mem_filter.mp hu).2.1.trans (mem_filter.mp hv).2.1.symm
      simpa [Function.update_of_ne he] using congrFun eu i
    · simpa using congrFun eu j
  have card := Fintype.card_le_of_injective f' inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at card
  exact card

def bad (L : ℕ) := univ.filter fun x : X =>
  (∃ w, verify (sample x) w) ∧
    (2*L*q)*count (hit sample verify A (sample x)) < Fintype.card (Tape X Ω q)

theorem bad_small [Nonempty X] [Nonempty Ω] {L s r : ℕ} (hq : q = s*r)
    (hL : 0 < L) (hpow : 2*L < 2^s)
    (win : Fintype.card (Tape X Ω q) ≤ L*count (allYes sample verify A)) :
    r*(bad sample verify A L).card < Fintype.card X := by
  let B := bad sample verify A L
  let G := univ.filter (allYes sample verify A)
  let M := Fintype.card (Tape X Ω q)
  let D := 2*L*Fintype.card X
  have pos : 0 < M := Fintype.card_pos
  have dpos : 0 < D := by unfold D; positivity
  have hc : B.card ≤ Fintype.card X := card_le_univ _
  have h := batching B G (solved sample verify A) (M/D)
    (fun u hu j hj => (mem_filter.mp hu).2 j (mem_filter.mp hj).2.1) (by
      intro x hx
      apply (Nat.le_div_iff_mul_le dpos).mpr
      unfold D
      rw [Nat.mul_left_comm _ (2*L) (Fintype.card X),sum_mul]
      apply le_trans _ (mem_filter.mp hx).2.2.le
      rw [Nat.mul_assoc (2*L)]
      apply Nat.mul_le_mul_left
      apply le_trans _ (le_of_eq
        (show (∑ _ : Fin q, count (hit sample verify A (sample x))) =
            q * count (hit sample verify A (sample x)) by simp))
      apply sum_le_sum
      intro j _
      apply le_trans _ (occurrences sample verify A x j)
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩)
  rw [Fintype.card_fin] at h
  have small : 2*L*(B.card*(M/D)) ≤ M := by
    calc
      _ ≤ 2*L*(Fintype.card X*(M/D)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
      _ = (M/D)*D := by unfold D; ring
      _ ≤ M := Nat.div_mul_le_self ..
  let Z := (Fintype.card X-B.card)^q*Fintype.card Ω
  have large : M ≤ 2*L*Z := by
    change G.card ≤ Z + _ at h
    change M ≤ L*G.card at win
    have u := win.trans (Nat.mul_le_mul_left L h)
    rw [Nat.mul_add] at u
    rw [Nat.mul_assoc 2] at small
    rw [Nat.mul_assoc 2]
    omega
  by_contra! high
  have hh : 2^s*Z ≤ M := by
    unfold M Z Tape
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← Nat.mul_assoc,hq]
    exact Nat.mul_le_mul_right _ (amplify hc high Fintype.card_pos)
  have hz : 0 < Z := Nat.pos_of_mul_pos_left (pos.trans_le large)
  exact (not_lt_of_ge (hh.trans large)) (Nat.mul_lt_mul_of_pos_right hpow hz)

def fails [Inhabited W] (u : X × (Fin T → Tape X Ω q)) :=
  (∃ w, verify (sample u.1) w) ∧ ¬verify (sample u.1) (search sample verify A (sample u.1) u.2)

theorem missed [Inhabited W] [Nonempty X] [Nonempty Ω] {L r : ℕ} {x : X}
    (hx : x ∉ bad sample verify A L) :
    r * count (fun u : Fin (r*(2*L*q)) → Tape X Ω q => fails sample verify A (x,u)) ≤
      Fintype.card (Fin (r*(2*L*q)) → Tape X Ω q) := by
  by_cases yes : ∃ w, verify (sample x) w
  swap
  · simp [count,fails,yes]
  let H := univ.filter (hit sample verify A (sample x))
  let M := Fintype.card (Tape X Ω q)
  let R := Fin (r*(2*L*q))
  have enough : M ≤ 2*L*q*H.card :=
    le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,yes,h⟩)
  let F := univ.filter fun u : R → Tape X Ω q => fails sample verify A (x,u)
  have miss : ∀ u ∈ F, ∀ i, u i ∉ H := by
    intro u hu i hi
    exact (mem_filter.mp hu).2.2 (search_hit sample verify A _ u ⟨i,(mem_filter.mp hi).2⟩)
  let f : ↥F → R → ↥(Hᶜ : Finset (Tape X Ω q)) := fun u i =>
    ⟨u.val i,mem_compl.mpr (miss u.val u.property i)⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,card_compl,Fintype.card_fin] at bound
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul Nat.lt_two_pow_self.le bound).trans
    (amplify (card_le_univ H) enough Fintype.card_pos)

/-- Uniform tapes for the product solver are independent of the embedded
input. The solver sees generated questions, never the embedded seed. -/
theorem direct_product [Inhabited W] [Nonempty X] [Nonempty Ω] {L s r : ℕ} (hq : q = s*r)
    (hL : 0 < L) (hpow : 2*L < 2^s)
    (win : Fintype.card (Tape X Ω q) ≤ L*count (allYes sample verify A)) :
    r * count (fails (T := r*(2*L*q)) sample verify A) ≤
      2*Fintype.card (X × (Fin (r*(2*L*q)) → Tape X Ω q)) := by
  let B := bad sample verify A L
  let R := Fin (r*(2*L*q)) → Tape X Ω q
  let fiber := fun x => univ.filter (fun u : R => fails sample verify A (x,u))
  have small : r*B.card < Fintype.card X := bad_small sample verify A hq hL hpow win
  have eq : count (fails (T := r*(2*L*q)) sample verify A) = ∑ x, (fiber x).card := by
    unfold count fiber
    rw [← Nat.cast_id (univ.filter _).card,← sum_boole,Fintype.sum_prod_type]
    simp only [sum_boole,Nat.cast_id]
    apply sum_congr rfl
    intro x _
    congr 1
  rw [eq,mul_sum,Fintype.card_prod]
  have point : ∀ x, r*(fiber x).card ≤ Fintype.card R + (if x ∈ B then r*Fintype.card R else 0) := by
    intro x
    split
    · exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans (Nat.le_add_left ..)
    · rename_i hx
      rw [Nat.add_zero]
      exact missed sample verify A hx
  have h := sum_le_sum (s := univ) fun x _ => point x
  rw [sum_add_distrib,sum_const_nat (m := Fintype.card R) (fun _ _ => rfl),
    card_univ,← sum_filter,sum_const_nat (m := r*Fintype.card R) (fun _ _ => rfl)] at h
  have h' : univ.filter (fun x => x ∈ B) = B := by ext; simp
  rw [h',← Nat.mul_assoc B.card r,Nat.mul_comm B.card] at h
  exact h.trans (by
    rw [two_mul (Fintype.card X * Fintype.card R)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ small.le) _)

#print axioms direct_product
end
end Adjacent.Product
