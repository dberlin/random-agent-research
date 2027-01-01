module

public import PromiseSuffixScale

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical

def dyad (j : ℕ) := (2:ℝ)^j

def liftK (k : ℕ → ℕ) (u : ℝ) := k (Function.invFun dyad u)

lemma lift_dyad (k : ℕ → ℕ) (i : ℕ) : liftK k (dyad i) = k i := by
  have inj : Function.Injective dyad := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective
  exact congrArg k (Function.leftInverse_invFun inj i)

lemma dyad_pos (j : ℕ) : 0 < dyad j := by unfold dyad; positivity

lemma dyad_le {i j : ℕ} : dyad i ≤ dyad j ↔ i ≤ j :=
  (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le

lemma one_class (k : ℕ → ℕ) (s : Finset ℕ) {r : ℕ} (same : ∀ i ∈ s, i%3 = r)
    {U : ℝ} (upper : ∀ i ∈ s, dyad i ≤ U) :
    ∃ L, Ladder U L ∧ L.length = s.card ∧ (∀ x ∈ L, ∃ i ∈ s, x = dyad i) ∧
      load (liftK k) L = ∑ i ∈ s, dyad i * k i := by
  induction s using Finset.induction_on_max generalizing U with
  | empty => exact ⟨[],.endAt _,by simp,by simp,by simp [load]⟩
  | insert j s ord ih =>
    have sub := subset_insert j s
    have hit := mem_insert_self j s
    have ne : j ∉ s := fun h => lt_irrefl _ (ord _ h)
    have small (i : ℕ) (hi : i ∈ s) : dyad i ≤ dyad j/8 := by
      have a := ord i hi
      have b := same j hit
      have c := same _ (sub hi)
      have gap : i+3 ≤ j := by omega
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),show dyad i*8 = dyad (i+3) by
        unfold dyad; rw [pow_add]; norm_num]
      exact dyad_le.mpr gap
    obtain ⟨L,h,card,mem,eq⟩ := ih (fun i hi => same i (sub hi)) small
    refine ⟨dyad j::L,.step (dyad_pos j) (upper j hit) h,by rw [List.length_cons,card,card_insert_of_notMem ne],?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e|e
      · exact ⟨j,hit,e⟩
      obtain ⟨i,hi,e⟩ := mem x e
      exact ⟨i,sub hi,e⟩
    rw [load,lift_dyad,eq,sum_insert ne,mul_comm]

variable {ι : Type} [Fintype ι] {rule : Finset ι → ℕ → Prop} {p : (ι → ℝ) → ℝ} {F : (ι → ℂ) → ℂ}
    {B : ℝ} {v : ι → ℝ} {k : ℕ → ℕ}

lemma residue_budget (cert : AnalyticTest rule p B F) (unit : ∀ x, |p x| ≤ 1) (bp : 0 ≤ B)
    (high : 3/8 ≤ p (fun i => (v i)⁻¹)) (vp : ∀ i, 0 < v i)
    (s : Finset ℕ) {r : ℕ} (same : ∀ i ∈ s, i%3 = r) (active : ∀ i ∈ s, 0 < k i)
    (req : ∀ j ∈ s, rule (univ.filter fun i => dyad j ≤ v i) (k j)) :
    ∑ i ∈ s, dyad i * k i ≤ 40000 * B * Real.sqrt s.card := by
  rcases s.eq_empty_or_nonempty with e|hn
  · simp [e]
  let m := s.max' hn
  let V := dyad m
  have hm : m ∈ s := max'_mem _ _
  have top : V < 16*B := price_cap cert unit high (req m hm) (active m hm) (dyad_pos m)
    (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨L,ladder,len,mem,identity⟩ := one_class k s same (U:=V)
    (fun i hi => dyad_le.mpr (le_max' _ _ hi))
  let H := Real.sqrt s.card
  have one : 1 ≤ H := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ s.card by
      exact_mod_cast card_pos.mpr hn)
  have hp : 0 < H := by linarith
  let ε := 1/(8*H)
  have ep : 0 < ε := by unfold ε; positivity
  have small : ε < 1/2 := by unfold ε; rw [div_lt_iff₀ (by positivity)]; linarith
  have sq : H^2 = s.card := Real.sq_sqrt (Nat.cast_nonneg _)
  have size : (L.length:ℝ)*ε^2 ≤ 1/4 := by
    rw [len,← sq]
    unfold ε
    field_simp
    nlinarith
  have all := ladder_budget cert unit bp high vp ladder (dyad_pos m) ep small size (k:=liftK k)
    (fun u hu => by obtain ⟨j,hj,rfl⟩ := mem _ hu; rw [lift_dyad]; exact req j hj)
  rw [identity] at all
  have log : Real.log (8/3) ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8/3)]
  have bound : ε * (∑ i ∈ s, dyad i * k i) ≤ 5000 * B := by
    change _ ≤ 2*(64*V*Real.log (8/3)+24*B) at all
    linarith only [all,top,bp,mul_le_mul_of_nonneg_left log (dyad_pos m).le]
  rw [show ε = 1/(8*H) from rfl,one_div,inv_mul_le_iff₀ (by positivity)] at bound
  exact bound.trans_eq (by change 8*H*(5000*B) = 40000*B*H; ring)

/-- Empty and inactive groups contribute zero. V is the largest *active*
price in each residue class separately. -/
theorem dyadic_budget (cert : AnalyticTest rule p B F) (unit : ∀ x, |p x| ≤ 1) (bp : 0 ≤ B)
    (high : 3/8 ≤ p (fun i => (v i)⁻¹)) (vp : ∀ i, 0 < v i)
    (G : Finset ℕ) (req : ∀ j ∈ G, rule (univ.filter fun i => dyad j ≤ v i) (k j)) :
    ∑ j ∈ G, dyad j * k j ≤ 120000 * B * Real.sqrt G.card := by
  let A := G.filter (fun j => 0 < k j)
  have eq : ∑ j ∈ G, dyad j * k j = ∑ j ∈ A, dyad j * k j := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj miss
    have zero : k j = 0 := Nat.eq_zero_of_not_pos (fun h => miss (mem_filter.mpr ⟨hj,h⟩))
    rw [zero,Nat.cast_zero,mul_zero]
  rw [eq,← sum_fiberwise_of_maps_to (s:=A) (t:=range 3) (g:=fun j => j%3)
    (fun j _ => mem_range.mpr (Nat.mod_lt j (by decide)))]
  calc
    _ ≤ ∑ _r ∈ range 3, 40000 * B * Real.sqrt G.card := by
      apply sum_le_sum
      intro r _
      let S := A.filter (fun j => j%3 = r)
      have sub : S ⊆ G := (filter_subset _ A).trans (filter_subset _ G)
      apply (residue_budget cert unit bp high vp S (r:=r) (k:=k)
        (fun _ hj => (mem_filter.mp hj).2)
        (fun _ hj => (mem_filter.mp (mem_filter.mp hj).1).2)
        (fun j hj => req j (sub hj))).trans
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card sub))) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

end PartialComposition.Suffix
