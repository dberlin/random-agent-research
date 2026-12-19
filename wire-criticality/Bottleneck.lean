module

public import Expansion
public import Resolution
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
open Neighbors Finset Classical
namespace Wire.Hard
variable {n : ℕ}

abbrev Bit := ZMod 2
abbrev Pair := Bool × Bool
abbrev Mask (n : ℕ) := Fin n → Pair

def bit (t : Bool) : Bit := if t then 1 else 0
def parity (u : Fin 6 → Bool) : Bit := ∑ k, bit (u k)
def output (f : Map6 n) (x : Fin n → Bool) (i : Row n) := parity fun k => x (f (i,k))

theorem missing (f : Map6 n) (hn : 0 < n) : ∃ y, ∀ x, output f x ≠ y := by
  by_contra! h
  have e := Fintype.card_le_of_surjective (output f) h
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Row,Bit,ZMod.card] at e
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n < 2*n)).not_ge e

/-- Each logical variable is the exclusive or of two data bits. -/
def address (p : Fin n × Bool) : ℕ := (Fintype.equivFin (Fin n × Bool) p).val
def loc (p : Fin n × Bool) : Var := .raw (address p)

theorem loc_inj : Function.Injective (loc (n := n)) := by
  intro p q he
  exact (Fintype.equivFin _).injective (Fin.ext (Var.raw.inj he))

def mix (x : Bool) (z : Pair) (side : Bool) : Bool := if z.1 = side then z.2 else xor z.2 x

def embed (ρ : Mask n) (x : Fin n → Bool) : State :=
  Function.extend loc (fun p => mix (x p.1) (ρ p.1) p.2) (fun _ => false)

@[simp] theorem embed_at (ρ : Mask n) (x : Fin n → Bool) (j : Fin n) (d : Bool) :
    embed ρ x (loc (j,d)) = mix (x j) (ρ j) d := loc_inj.extend_apply _ _ _

def touched (n : ℕ) (C : Clause) : Finset (Fin n) :=
  univ.filter fun j => ∃ d e : Bool, (loc (j,d),e) ∈ C

def allowed (C : Clause) (j : Fin n) : Finset Pair := univ.filter fun z => (loc (j,z.1),z.2) ∉ C

def escape (n r : ℕ) (C : Clause) : Finset (Mask n) :=
  if 2*r < (touched n C).card then Fintype.piFinset (allowed C) else ∅

theorem escape_bound (r : ℕ) (C : Clause) : 2^(r/2) * (escape n r C).card ≤ 4^n := by
  by_cases h : 2*r < (touched n C).card
  · rw [escape,ite_eq_left h]
    have g (j) (hj : j ∈ touched n C) : (allowed C j).card ≤ 3 := by
      obtain ⟨d,e,he⟩ := (mem_filter.mp hj).2
      have hs : allowed C j ⊂ univ := filter_ssubset.mpr ⟨(d,e),mem_univ _,by simpa using he⟩
      have ht := card_lt_card hs
      simp [Pair] at ht
      omega
    have p := box_bound (touched n C) (allowed C) 3 g
    simp only [Pair,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,show 2*2=4 by rfl] at p
    let k := (touched n C).card
    have le : k ≤ n := by simpa using card_le_univ (touched n C)
    have key : 2^(r/2) * 3^k ≤ 4^k := by
      have hm : 4*(r/2) ≤ k := by unfold k; omega
      calc
        _ = (2*3^4)^(r/2) * 3^(k-4*(r/2)) := by
          rw [mul_pow,← pow_mul,mul_assoc,← pow_add,Nat.add_sub_of_le hm]
        _ ≤ (4^4)^(r/2) * 4^(k-4*(r/2)) := by
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
        _ = _ := by rw [← pow_mul,← pow_add,Nat.add_sub_of_le hm]
    apply (Nat.mul_le_mul_left _ p).trans
    change 2^(r/2) * (3^k * 4^(n-k)) ≤ _
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ key).trans (by rw [← pow_add,Nat.add_sub_of_le le])
  · simp [escape,h]

theorem avoiding (U : Pool) {r : ℕ} (h : U.card < 2^(r/2)) :
    ∃ ρ : Mask n, ∀ C ∈ U, ρ ∉ escape n r C := by
  let B := U.biUnion (escape n r)
  have hB : 2^(r/2) * B.card ≤ U.card * 4^n := by
    apply (Nat.mul_le_mul_left _ (card_biUnion_le (s := U) (t := escape n r))).trans
    rw [mul_sum]
    simpa using sum_le_sum (s := U) (g := fun _ => 4^n) (fun c _ => escape_bound (n := n) r c)
  have lt : B.card < 4^n := by
    apply Nat.lt_of_mul_lt_mul_left
    exact hB.trans_lt (Nat.mul_lt_mul_of_pos_right h (by positivity))
  by_contra! he
  have e : B = univ := eq_univ_of_forall fun ρ => mem_biUnion.mpr (he ρ)
  rw [e] at lt
  simp [Mask,Pair] at lt

def Covers (f : Map6 n) (y : Row n → Bit) (ρ : Mask n) (S : Finset (Row n)) (C : Clause) :=
  ∀ x, (∀ i ∈ S, output f x i = y i) → Holds (embed ρ x) C

def Small (f : Map6 n) (y : Row n → Bit) (ρ : Mask n) (r : ℕ) (C : Clause) :=
  ∃ S, S.card ≤ r ∧ Covers f y ρ S C

variable {f : Map6 n} {y : Row n → Bit} {ρ : Mask n} {r : ℕ}

theorem invisible {C : Clause} {j : Fin n} (hj : j ∉ touched n C)
    (x : Fin n → Bool) (u : Bool) (h : Holds (embed ρ (Function.update x j u)) C) :
    Holds (embed ρ x) C := by
  obtain ⟨l,hl,e⟩ := h
  refine ⟨l,hl,?_⟩
  by_cases he : ∃ p : Fin n × Bool, loc p = l.1
  · obtain ⟨⟨i,d⟩,h1⟩ := he
    have ne : i ≠ j := by
      intro eq; subst i
      exact hj (mem_filter.mpr ⟨mem_univ _, d,l.2,by rw [h1]; exact hl⟩)
    simpa only [← h1,embed_at,Function.update_of_ne ne] using e
  · unfold embed at e ⊢
    rw [Function.extend_apply' _ _ _ he] at e ⊢
    exact e

theorem set_one (c target : Bit) : ∃ t, bit t + c = target := by
  have h : ∀ a b : ZMod 2, ∃ t, bit t + a = b := by decide
  exact h c target

/-- Repair a single equation using a variable occurring in just one slot of S. -/
theorem repair {S : Finset (Row n)} {j : Fin n} (hj : j ∈ privateVars f S) :
    ∃ i ∈ S, ∀ x, (∀ k ∈ S.erase i, output f x k = y k) →
      ∃ u, ∀ k ∈ S, output f (Function.update x j u) k = y k := by
  obtain ⟨_,hj⟩ := mem_filter.mp hj
  obtain ⟨⟨i,p⟩,he⟩ := card_eq_one.mp hj
  have h : (i,p) ∈ (slots S).filter (fun q => f q = j) := by rw [he]; simp
  obtain ⟨hs,hf⟩ := mem_filter.mp h
  have hi : i ∈ S := (mem_product.mp hs).1
  have only (k) (hk : k ∈ S) (q : Fin 6) (eq : f (k,q) = j) : (k,q) = (i,p) := by
    apply mem_singleton.mp
    rw [← he]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hk,mem_univ _⟩,eq⟩
  refine ⟨i,hi,?_⟩
  intro x hx
  obtain ⟨u,hu⟩ := set_one (∑ q ∈ univ.erase p, bit (x (f (i,q)))) (y i)
  refine ⟨u,?_⟩
  intro k hk
  by_cases e : k = i
  · subst k
    simp only [output,parity]
    rw [← add_sum_erase _ _ (mem_univ p),hf,Function.update_self,← hu]
    congr 1
    apply sum_congr rfl
    intro q hq
    have ne : f (i,q) ≠ j := fun H => (mem_erase.mp hq).1 (congrArg Prod.snd (only i hi q H))
    rw [Function.update_of_ne ne]
  · rw [← hx k (mem_erase.mpr ⟨e,hk⟩)]
    simp only [output,parity]
    apply sum_congr rfl
    intro q _
    have ne : f (k,q) ≠ j := fun H => e (congrArg Prod.fst (only k hk q H))
    rw [Function.update_of_ne ne]

theorem shrink (hf : Expands f r) {S : Finset (Row n)} {C : Clause} {k : ℕ}
    (hs : S.card ≤ 2*r) (hc : (touched n C).card ≤ 2*k) (h : Covers f y ρ S C) :
    Small f y ρ k C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.card ≤ k
    · exact ⟨S,he,h⟩
    have g := many_private hf S (by omega) hs
    have hn : ¬ privateVars f S ⊆ touched n C := fun hsub => by
      have := card_le_card hsub; omega
    obtain ⟨j,hj,hn⟩ := not_subset.mp hn
    obtain ⟨i,hi,step⟩ := repair (y := y) hj
    refine ih (S.erase i) (erase_ssubset hi) ((card_le_card (erase_subset _ _)).trans hs) ?_
    intro x hx
    obtain ⟨u,hu⟩ := step x hx
    exact invisible hn x u (h _ hu)

theorem compress (hf : Expands f r) {S : Finset (Row n)} {C : Clause}
    (hs : S.card ≤ 2*r) (h : Covers f y ρ S C) (good : ρ ∉ escape n r C) : Small f y ρ r C := by
  by_cases hc : (touched n C).card ≤ 2*r
  · exact shrink hf hs hc h
  refine ⟨∅,by simp,?_⟩
  intro x _
  by_contra hn
  apply good
  rw [escape,ite_eq_left (not_le.mp hc)]
  apply Fintype.mem_piFinset.mpr
  intro j
  refine mem_filter.mpr ⟨mem_univ _,fun hl => hn ⟨_,hl,?_⟩⟩
  simp [mix]

theorem covers_sub {S : Finset (Row n)} {C D : Clause} (hc : Covers f y ρ S C)
    (hd : C ⊆ D) : Covers f y ρ S D := by
  intro x hx
  obtain ⟨l,hl,e⟩ := hc x hx
  exact ⟨l,hd hl,e⟩

theorem inherit_small {P : Pool} {C : Clause} (h : ∀ D ∈ P, Small f y ρ r D)
    (hc : Has P C) : Small f y ρ r C := by
  obtain ⟨D,hd,he⟩ := hc
  obtain ⟨S,hs,hh⟩ := h D hd
  exact ⟨S,hs,covers_sub hh he⟩

/-- Pay only for cuts, not for arbitrarily many weakened copies. -/
theorem bottlenecks {P Q : Pool} {m : ℕ} (d : Der P Q m) (hf : Expands f r) (y : Row n → Bit) :
    ∃ U : Pool, U.card ≤ m ∧ ∀ ρ : Mask n, (∀ C ∈ U, ρ ∉ escape n r C) →
      (∀ C ∈ P, Small f y ρ r C) → ∀ C ∈ Q, Small f y ρ r C := by
  induction d with
  | copy h => exact ⟨∅,by simp,fun _ _ hP C hc => inherit_small hP (h C hc)⟩
  | @cut P C l a b =>
    refine ⟨{C},by simp,?_⟩
    intro ρ g hP K hK
    rcases mem_insert.mp hK with rfl|hh
    · obtain ⟨S,hs,ha⟩ := inherit_small hP a
      obtain ⟨T,ht,hb⟩ := inherit_small hP b
      refine compress hf (S := S ∪ T) ((card_union_le _ _).trans (by omega)) ?_ (g _ (mem_singleton_self _))
      intro x hx
      obtain ⟨u,hu,eu⟩ := ha x (fun i hi => hx i (mem_union_left _ hi))
      obtain ⟨v,hv,ev⟩ := hb x (fun i hi => hx i (mem_union_right _ hi))
      rcases mem_insert.mp hu with rfl|hu
      · rcases mem_insert.mp hv with rfl|hv
        · simp [Neighbors.flip,eu] at ev
        · exact ⟨_,hv,ev⟩
      · exact ⟨_,hu,eu⟩
    · exact hP K hh
  | seq _ _ le ih ig =>
    obtain ⟨U,hu,hu'⟩ := ih
    obtain ⟨V,hv,hv'⟩ := ig
    exact ⟨U ∪ V,(card_union_le _ _).trans (by omega),fun ρ g hP =>
      hv' ρ (fun _ hc => g _ (mem_union_right _ hc)) (hu' ρ (fun _ hc => g _ (mem_union_left _ hc)) hP)⟩

theorem exponential {P : Pool} (hf : Expands f r) (y : Row n → Bit)
    (init : ∀ ρ : Mask n, ∀ C ∈ P, Small f y ρ r C) (m : ℕ) (h : Refutes P m) : 2^(r/2) ≤ m := by
  by_contra! lt
  obtain ⟨U,hu,g⟩ := bottlenecks h hf y
  obtain ⟨ρ,hρ⟩ := avoiding (n := n) U (hu.trans_lt lt)
  obtain ⟨S,hs,hc⟩ := g ρ hρ (init ρ) ∅ (mem_singleton_self _)
  have hw : (touched n ∅).card ≤ 2*0 := by simp [touched]
  obtain ⟨T,ht,hT⟩ := shrink hf (by omega : S.card ≤ 2*r) hw hc
  have e : T = ∅ := card_eq_zero.mp (by omega)
  subst T
  have bad := hT (fun _ => false) (by simp)
  simp [Holds] at bad
end Wire.Hard
