module
public import Physical
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace Adjacent
open Finset Filter Layout
open scoped Classical
noncomputable section
variable {N m n p a g : ℕ} {Ω : Type} [Fintype Ω]

def count {X : Type} [Fintype X] (P : X → Prop) : ℕ := (univ.filter P).card

/-- Free the pinned zeros, leaving the independent auxiliary tape untouched. -/
theorem subcube (f : Fin m → Fin N) (hf : Function.Injective f)
    (P : Word N × Ω → Prop) (h : ∀ u, P u → ∀ i, u.1 (f i) ≠ true) :
    count P * 2^m ≤ Fintype.card (Word N × Ω) := by
  let A := univ.filter P
  let put : ↥A × Word m → Word N × Ω := fun u =>
    (Function.extend f u.2 u.1.val.1,u.1.val.2)
  have inj : Function.Injective put := by
    rintro ⟨⟨⟨x,c⟩,hx⟩,u⟩ ⟨⟨⟨y,d⟩,hy⟩,v⟩ eq
    have bits : Function.extend f u x = Function.extend f v y := congrArg Prod.fst eq
    have coins : c = d := congrArg Prod.snd eq
    refine Prod.ext (Subtype.ext (Prod.ext ?_ coins)) ?_
    · change x = y
      funext i
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := hi
        exact (Bool.eq_false_iff.mpr (h (x,c) (mem_filter.mp hx).2 j)).trans
          (Bool.eq_false_iff.mpr (h (y,d) (mem_filter.mp hy).2 j)).symm
      have t := congrFun bits i
      rwa [Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi] at t
    · change u = v
      funext i
      have t := congrFun bits (f i)
      rwa [hf.extend_apply,hf.extend_apply] at t
  have H := Fintype.card_le_of_injective put inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at H
  exact H

theorem cover_count {J X : Type} [Fintype J] [Fintype X] (P : X → Prop)
    (Q : J → X → Prop) (h : ∀ x, P x → ∃ j, Q j x) (k : ℕ)
    (bounds : ∀ j, count (Q j)*k ≤ Fintype.card X) :
    count P * k ≤ Fintype.card J * Fintype.card X := by
  have sub : univ.filter P ⊆ univ.biUnion (fun j => univ.filter (Q j)) := by
    intro x hx
    obtain ⟨j,hj⟩ := h _ (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  apply (Nat.mul_le_mul_right k ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  exact (sum_le_sum (s := univ) (fun j _ => bounds j)).trans (by simp)

variable (e : Coord p g a m n m ≃ Fin N)

def irregular (u : Word N × Ω) := ¬Regular (splitBits e u.1)

theorem rare_irregular (hg : m ≤ g) :
    count (irregular (Ω := Ω) e) * 2^m ≤ (1 + a + 2*((m+1)*n))*Fintype.card (Word N × Ω) := by
  let J := Unit ⊕ Fin a ⊕ Fin (m+1) × Fin n × Bool
  let addr : J → Fin m → Fin N
    | .inl _, i => e (.inr (.inl (Fin.castLE hg i)))
    | .inr (.inl j), i => e (.inr (.inr (.inl (j,i))))
    | .inr (.inr (j,k,b)), i => e (.inr (.inr (.inr (j,lit k b i))))
  have hinj : ∀ j, Function.Injective (addr j) := by
    rintro (_|j|⟨j,k,b⟩) i l h <;> simpa [addr,lit,Fin.ext_iff] using h
  have cover : ∀ u : Word N × Ω, irregular e u → ∃ j, ∀ i, u.1 (addr j i) ≠ true := by
    intro u h
    by_contra! bad
    apply h
    constructor
    · obtain ⟨i,hi⟩ := bad (.inl ())
      exact ⟨Fin.castLE hg i,hi⟩
    · exact ⟨fun j => bad (.inr (.inl j)),fun j k b => bad (.inr (.inr (j,k,b)))⟩
  have hc : Fintype.card J = 1+a+2*((m+1)*n) := by
    simp [J,Fintype.card_sum,Fintype.card_prod]; ring
  rw [← hc]
  exact cover_count _ (fun j u => ∀ i, u.1 (addr j i) ≠ true) cover _
    (fun j => subcube (addr j) (hinj j) _ (fun _ h => h))

theorem beats_power (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2*(m+1)^k ≤ 2^m := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)))
  refine eventually_atTop.mpr ⟨a,fun m hm => ?_⟩
  have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^(m+1))).mp (ha (m+1) (by omega))
  rw [pow_succ] at h
  have h' : (2 : ℝ) * ((m+1 : ℕ) : ℝ)^k ≤ 2^m := by linarith
  exact_mod_cast h'

theorem exceptional_loss {b : ℕ} (hb : 0 < b) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let s := index b N
      let m := groups s N
      (2*N^c)*(1+bank s m+2*((m+1)*width s)) ≤ 2^m := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (beats_power ((2*b+10)*(c+1)))
  refine eventually_atTop.mpr ⟨base b (a+2000),fun N hn => ?_⟩
  let s := index b N
  let m := groups s N
  have hs : a+2000 ≤ s := le_index hb hn
  obtain ⟨hm,hp,_⟩ := groups_spec (show base b s ≤ N from index_fits hb)
  have sm : s ≤ m := (Nat.le_self_pow hb.ne' _).trans hm
  have hi := ((index_interval hb).mp (show index b N = s from rfl)).2
  have hn' : N ≤ (m+1)^(2*b+10) :=
    (hi.le.trans (base_bound (by omega) b)).trans (Nat.pow_le_pow_left (by omega) _)
  have hh : 1+bank s m+2*((m+1)*width s) ≤ N := by
    have h₁ := Nat.le_mul_of_pos_left (literals s m) (by omega : 0 < 2*m+1)
    change payload s + body s m ≤ N at hp
    unfold body gate bank at hp
    change 1 + 4*literals s m + 2*literals s m ≤ N
    omega
  calc
    _ ≤ (2*N^c)*N := Nat.mul_le_mul_left _ hh
    _ = 2*N^(c+1) := by ring
    _ ≤ 2*((m+1)^(2*b+10))^(c+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _)
    _ ≤ 2^m := by rw [← pow_mul]; exact ha m (by omega)

def NotSmall {X : Type} [Fintype X] (N c : ℕ) (P : X → Prop) :=
  Fintype.card X ≤ N^c * count P

theorem subtract_bad {X : Type} [Fintype X] {c k t : ℕ} {P Q B : X → Prop}
    (hN : 2 ≤ N) (growth : (2*N^c)*k ≤ 2^t)
    (rare : count B * 2^t ≤ k * Fintype.card X)
    (correct : ∀ x, P x → ¬B x → Q x) (win : NotSmall N c P) : NotSmall N (c+1) Q := by
  have z : 2*N^c * count B ≤ Fintype.card X := by
    by_cases hk : k = 0
    · rw [hk,zero_mul] at rare
      have : count B = 0 := by
        by_contra hn
        exact (not_lt_of_ge rare) (by positivity)
      simp [this]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
    calc
      k * (2*N^c*count B) = count B * (2*N^c*k) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ growth).trans rare
  have sub : univ.filter P ⊆ univ.filter Q ∪ univ.filter B := by
    intro x hx
    by_cases b : B x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,b⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,correct x (mem_filter.mp hx).2 b⟩)
  have tot : count P ≤ count Q + count B := (card_le_card sub).trans (card_union_le ..)
  have h := win.trans (Nat.mul_le_mul_left _ tot)
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc] at z
  unfold NotSmall
  rw [pow_succ]
  exact le_trans (show Fintype.card X ≤ 2*(N^c*count Q) by omega)
    (by rw [← Nat.mul_assoc,Nat.mul_comm 2]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN))

abbrev StageCoord (s m p : ℕ) := Coord p (gate s m) (bank s m) m (width s) m

/-- The bound is uniform over all selector coin spaces, placements, and
correlations of the event with non-payload bits. -/
theorem regular_transfer {b : ℕ} (hb : 0 < b) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let s := index b N
      let m := groups s N
      ∀ (p : ℕ) (e : StageCoord s m p ≃ Fin N) (Ω : Type) [Fintype Ω]
        (P Q : Word N × Ω → Prop),
        (∀ u, P u → Regular (splitBits e u.1) → Q u) → NotSmall N c P → NotSmall N (c+1) Q := by
  filter_upwards [exceptional_loss hb c,eventually_ge_atTop 2] with N growth hN
  intro s m p e Ω _ P Q h win
  have hg : m ≤ gate s m := Nat.le_add_left ..
  apply subtract_bad hN growth (rare_irregular (Ω := Ω) e hg) _ win
  exact fun u hu good => h u hu (not_not.mp good)

#print axioms regular_transfer
#print axioms rare_irregular
end
end Adjacent
