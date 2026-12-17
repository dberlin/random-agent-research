module
public import DivisorProfiles
public import ProfileSieve
public import ProfileModels
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles
noncomputable section
open GrowingBudget GrowingBudget.FreqModel Finset
open scoped Classical

/-- A usable finite form of the exponent calculation. `2^b` is the
inverse density cutoff, `2^e` the allowed number of base residues. -/
theorem multiplicity {A C P : Finset ℕ} {j n d w b e t : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p ∧ 2^(d-w) ≤ p ∧ p ≤ 2^d)
    (many : 2^d * 16 * 2^b + t * 2^e ≤ P.card * 2^e)
    (he : e ≤ d-w) (ht : d*t ≤ n)
    (hA : A ⊆ range (2^(2*d))) (dense : 2^(2*d) ≤ A.card * 2^b)
    (hC : ∀ c ∈ C, c < 2^n)
    (avoid : ∀ p ∈ P, ∀ c ∈ C, ∀ a ∈ A, ¬p ∣ c + 2^j*a) :
    C.card ≤ 2^(n - (d-w-e)*t) := by
  let bad := P.filter fun p => 2^e < (residues C p).card
  have cost : bad.card * 2^e ≤ 2^d * 16 * 2^b := by
    have hx := profile_sieve (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.2⟩) hA avoid
    have hle : bad.card * 2^e ≤ ∑ p ∈ P, (residues C p).card := by
      rw [← Nat.nsmul_eq_mul,← sum_const]
      exact (sum_le_sum fun _ h => (mem_filter.mp h).2.le).trans
        (sum_le_sum_of_subset (filter_subset _ _))
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(2*d))
    calc
      _ ≤ (∑ p ∈ P, (residues C p).card) * (A.card * 2^b) := Nat.mul_le_mul hle dense
      _ ≤ _ := by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ hx).trans (by ring_nf; exact le_rfl)
  have good : t ≤ (P \ bad).card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]
    have h : bad.card + t ≤ P.card := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^e)
      rw [add_mul]; omega
    exact Nat.le_sub_of_add_le (by rw [add_comm]; exact h)
  obtain ⟨Q,hq,hcard⟩ := exists_subset_card_eq good
  have mem (p) (hp : p ∈ Q) := mem_sdiff.mp (hq hp)
  have prod : 2^((d-w)*t) ≤ ∏ p ∈ Q, p := by
    rw [pow_mul,← hcard,← prod_const]
    exact prod_le_prod fun p hp => (hP p (mem p hp).1).2.2.1
  have upper : (∏ p ∈ Q, (residues C p).card) ≤ 2^(e*t) := by
    rw [pow_mul,← hcard,← prod_const]
    exact prod_le_prod fun p hp => le_of_not_gt fun h => (mem p hp).2
      (mem_filter.mpr ⟨(mem p hp).1,h⟩)
  have hn : (d-w)*t ≤ n := (Nat.mul_le_mul_right t (Nat.sub_le d w)).trans ht
  have lim (c) (hc : c ∈ C) : c < 2^(n-(d-w)*t) * ∏ p ∈ Q, p := by
    refine (hC c hc).trans_le (le_trans ?_ (Nat.mul_le_mul_left _ prod))
    rw [← pow_add,Nat.sub_add_cancel hn]
  refine (crt_count Q C (residues C) _ (fun p hp => (hP p (mem p hp).1).1) lim
    (fun c hc _ _ => mem_image_of_mem _ hc)).trans ((Nat.mul_le_mul_left _ upper).trans ?_)
  have := Nat.mul_le_mul_right t he
  rw [← pow_add,Nat.sub_mul (d-w) e,show n-(d-w)*t+e*t = n-((d-w)*t-e*t) by omega]

variable {m : ℕ}

def block (m j k : ℕ) := univ.filter fun i : Fin m => j ≤ i.val ∧ i.val < j+k

theorem block_card {j k : ℕ} (h : j+k ≤ m) : (block m j k).card = k := by
  have e : (block m j k).image Fin.val = Ico j (j+k) := by
    ext i
    constructor
    · intro hi; obtain ⟨v,hv,rfl⟩ := mem_image.mp hi; exact mem_Ico.mpr (mem_filter.mp hv).2
    · intro hi
      exact mem_image.mpr ⟨⟨i,(mem_Ico.mp hi).2.trans_le h⟩,
        mem_filter.mpr ⟨mem_univ _,mem_Ico.mp hi⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,Nat.card_Ico]; omega

def merge (S : Finset (Fin m)) (u : Bits Sᶜ) (v : Bits S) : Input m :=
  box Sᶜ S (fun _ => false) u v

theorem merge_rows (S : Finset (Fin m)) : Rows S (merge S) := by
  constructor
  · intro i hi a b x; simp [merge,box,hi]
  · intro i hi a x y; simp [merge,box,hi]

def base {S : Finset (Fin m)} (u : Bits Sᶜ) := 2^m + bitSum Sᶜ u

theorem merge_value {S : Finset (Fin m)} (u : Bits Sᶜ) (v : Bits S) :
    value (merge S u v) = base (S := S) u + bitSum S v := by
  rw [merge,value_box disjoint_compl_left]
  simp [base,outside]

theorem offsets {j k : ℕ} : ∃ f : Bits (block m j k) → ℕ, Function.Injective f ∧
    (∀ v, f v < 2^k) ∧ ∀ v, bitSum (block m j k) v = 2^j * f v := by
  let S := block m j k
  let f := fun v : Bits S => ∑ i : ↥S, if v i then 2^(i.val.val-j) else 0
  have h (i : ↥S) : j ≤ i.val.val ∧ i.val.val < j+k := (mem_filter.mp i.property).2
  have ev (v : Bits S) : bitSum S v = 2^j * f v := by
    unfold bitSum f
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_ite,← pow_add,Nat.add_sub_of_le (h i).1,mul_zero]
  refine ⟨f,fun x y e => bitSum_inj S (by rw [ev,ev,e]),?_,ev⟩
  intro v
  let g := fun i : ↥S => i.val.val-j
  have inj : Function.Injective g := by
    intro i l eq
    have := h i; have := h l
    exact Subtype.ext (Fin.ext (by unfold g at eq; omega))
  unfold f
  rw [← sum_filter,← sum_image (f := fun i => 2^i) inj.injOn]
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro i hi
  obtain ⟨l,_,rfl⟩ := mem_image.mp hi
  have := h l; unfold g; omega

def accepted (f : Input m → Bool) := univ.filter fun x => f x = true

theorem count_accept (f : Input m → Bool) (S : Finset (Fin m)) :
    (accepted f).card ≤ ∑ a : Bits Sᶜ, (univ.filter fun x : Bits S => f (merge S a x) = true).card := by
  let row := fun a : Bits Sᶜ => univ.filter fun x : Bits S => f (merge S a x) = true
  have sub : accepted f ⊆ univ.biUnion (fun a => (row a).image (merge S a)) := by
    intro x hx
    let a := fun i : ↥Sᶜ => x i.val
    let v := fun i : ↥S => x i.val
    have he : merge S a v = x := by
      funext i; by_cases hi : i ∈ S <;> simp [merge,a,v,box,hi]
    refine mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩⟩
    rw [he]; exact (mem_filter.mp hx).2
  exact ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)

private theorem dense_count {I X : Type} [Fintype I] [Fintype X]
    (row : I → X → Bool) (b K M cap : ℕ)
    (vc : Fintype.card X = K) (ac : Fintype.card I * K = M)
    (mass : M*2 ≤ (∑ a, (univ.filter (fun v => row a v = true)).card) * 2^b)
    (cost : ∀ r ∈ univ.image row, K ≤ (univ.filter (fun v => r v = true)).card * 2^b →
      (univ.filter fun a => row a = r).card ≤ cap) :
    M ≤ cap * (univ.image row).card * K * 2^b := by
  let size (r : X → Bool) := (univ.filter fun v => r v = true).card
  let D := univ.filter fun a => K ≤ size (row a) * 2^b
  have high : ∑ a ∈ D, size (row a) * 2^b ≤ D.card * K * 2^b := by
    rw [mul_assoc,← Nat.nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun _ _ => Nat.mul_le_mul_right _ ?_
    rw [← vc]; exact card_le_univ _
  have low : ∑ a ∈ univ \ D, size (row a) * 2^b ≤ M := by
    rw [← ac,← card_univ,← Nat.nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (sdiff_subset (t := D)))
    apply sum_le_sum; intro i hi
    exact le_of_not_ge fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  change M*2 ≤ (∑ a, size (row a)) * 2^b at mass
  rw [sum_mul,← sum_sdiff (subset_univ D)] at mass
  have lower : M ≤ D.card * K * 2^b := by omega
  have upper : D.card ≤ cap * (univ.image row).card := by
    apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card (image_mono row (subset_univ D))))
    apply card_le_mul_card_image
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    exact (card_le_card (filter_subset_filter _ (subset_univ D))).trans
      (cost _ (mem_image_of_mem _ (mem_univ _)) (mem_filter.mp ha).2)
  exact lower.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ upper))
theorem block_profiles {f : Input m → Bool} {P : Finset ℕ} {j d w b e t : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p ∧ 2^(d-w) ≤ p ∧ p ≤ 2^d)
    (many : 2^d * 16 * 2^b + t * 2^e ≤ P.card * 2^e)
    (he : e ≤ d-w) (ht : d*t ≤ m+1) (hj : j+2*d ≤ m)
    (mass : 2^m * 2 ≤ (accepted f).card * 2^b)
    (reject : ∀ x, f x = true → ∀ p ∈ P, ¬ p ∣ value x) :
    2^m ≤ 2^(m+1-(d-w-e)*t) * (restrictions univ (merge (block m j (2*d))) f).card *
      2^(2*d) * 2^b := by
  let S := block m j (2*d)
  let row (a : Bits Sᶜ) (v : Bits S) := f (merge S a v)
  have sc : S.card = 2*d := block_card hj
  have vc : Fintype.card (Bits S) = 2^(2*d) := by simp [Bits,sc]
  have ac : Fintype.card (Bits Sᶜ) * 2^(2*d) = 2^m := by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,← pow_add]
    rw [← sc,card_compl_add_card,Fintype.card_fin]
  refine dense_count row b (2^(2*d)) (2^m) (2^(m+1-(d-w-e)*t)) vc ac
    (mass.trans (Nat.mul_le_mul_right _ (count_accept f S))) ?_
  intro r _ dense
  obtain ⟨off,inj,lim,rep⟩ := offsets (m := m) (j := j) (k := 2*d)
  let A := (univ.filter fun v => r v = true).image off
  have upper : (univ.filter fun a => row a = r).card ≤ 2^(m+1-(d-w-e)*t) := by
    have ic : Function.Injective (base (S := S)) := fun _ _ h => bitSum_inj Sᶜ (Nat.add_left_cancel h)
    rw [← card_image_of_injective _ ic]
    apply multiplicity (A := A) (j := j) (n := m+1) (b := b) (e := e) (t := t) hP many he ht
    · intro x hx; obtain ⟨v,_,rfl⟩ := mem_image.mp hx; exact mem_range.mpr (lim v)
    · unfold A; rw [card_image_of_injective _ inj]; exact dense
    · intro c hc; obtain ⟨u,_,rfl⟩ := mem_image.mp hc
      rw [base,pow_succ]; have := bitSum_lt u; omega
    · intro p hp c hc x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      have eq : f (merge S u v) = true := (congrFun (mem_filter.mp hu).2 v).trans (mem_filter.mp hv).2
      have h := reject _ eq p hp
      rw [merge_value,rep] at h; exact h
  exact upper

#print axioms block_profiles
end
end DivisorProfiles
