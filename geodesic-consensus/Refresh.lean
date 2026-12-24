module

public import Return

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]

/-- Movable signs and the common-box alignment test. The mask is chosen
before the input; a failed test never conditions the proposal law. -/
structure Refresh (L : Set (Word I)) (D : Word I → Finset I) (A : ℝ) where
  move : Finset I → Word I → Finset I
  good : Finset I → Word I → Prop
  subset : ∀ R x, move R x ⊆ R
  closed : ∀ R x y, SameOff (move R x) y x → move R y = move R x ∧ (y ∈ L ↔ x ∈ L)
  aligned : ∀ R x, good R x → move R x = R \ D x
  common : ∀ R x y, good R x → good R y → SameOff R y x → SameOff (move R x) y x
  price : ∀ p ∈ Set.Ioc (0:ℝ) 1, toss univ p (fun R =>
    fair fun x => bit (x ∈ L ∧ ¬good R x)) ≤ A*p*density L

lemma fair_count (L : Finset (Word I)) (P : Word I → Prop) :
    fair (fun x => bit (x ∈ L ∧ P x)) = (1/2:ℝ)^(Fintype.card I) * ∑ x ∈ L, bit (P x) := by
  unfold fair
  congr 1
  have eq : L = univ.filter (fun x => x ∈ L) := by ext; simp
  conv_rhs => rw [eq]
  rw [sum_filter]
  apply sum_congr rfl
  intro x _; by_cases h : x ∈ L <;> simp [h,bit]

lemma density_count (L : Finset (Word I)) :
    density (L : Set (Word I)) = (1/2:ℝ)^(Fintype.card I) * L.card := by
  simpa [density] using fair_count L (fun _ => True)

variable {J : Type} [DecidableEq J] [Fintype J] {owner : J → Option I} {orig current : Word I → Word J}
  {f : Word J → Bool} {d : Bool}

/-- Inactive signs have no physical owners. This lets every slice use the
same ambient fair law, including signs already ignored by the chart. -/
theorem Chart.refresh (h : Chart owner univ current)
    (keep : ∀ a b i, i ∈ (univ : Finset I) → a i = b i → ∀ j, owner j = some i → orig a j = current b j)
    {L : Finset (Word I)} (live : ∀ x, x ∈ L ↔ f (current x) = d)
    {C : Set (Word I)} {K : ℕ} (low : ∀ z ∈ C, W f (orig z) ≤ K)
    {c : ℝ} (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C) :
    ∃ plan : Refresh (L : Set (Word I)) (fun x => (Free f d owner current x)ᶜ)
      (256*((K/2:ℕ)+1:ℝ)*price c), ∀ R x, plan.good R x → CanFill f d owner current x (plan.move R x) := by
  obtain ⟨B,V,boxes,avg⟩ := h.alignment keep live low hc hC
  let m := fun R x => if x ∈ B R (GeodesicConsensus.exterior R x) then V R (GeodesicConsensus.exterior R x) else ∅
  let g := fun R x => x ∈ B R (GeodesicConsensus.exterior R x) ∧ V R (GeodesicConsensus.exterior R x) = R ∩ Free f d owner current x
  have sub (R x) : m R x ⊆ R := by
    unfold m; split
    · exact (boxes R (subset_univ _) _).sites
    · exact empty_subset _
  refine ⟨⟨m,g,sub,?_,?_,?_,?_⟩,?_⟩
  · intro R x y e
    have same := exterior_eq.mpr (show SameOff R y x from fun i hi => e i (fun b => hi (sub R x b)))
    by_cases hx : x ∈ B R (GeodesicConsensus.exterior R x)
    · have box := boxes R (subset_univ _) (GeodesicConsensus.exterior R x)
      have hy := (box.inside _ hx y).mpr (by simpa [m,hx] using e)
      exact ⟨by simp [m,same,hy,hx],iff_of_true (mem_filter.mp (box.live hy)).1 (mem_filter.mp (box.live hx)).1⟩
    · have eq : y = x := funext fun i => e i (by simp [m,hx])
      simp [eq]
  · intro R x hx
    simp only [m,ite_eq_left hx.1,hx.2,sdiff_eq_inter_compl,compl_compl]
  · intro R x y hx hy eq
    have byx := hy.1
    rw [exterior_eq.mpr eq] at byx
    unfold m; rw [ite_eq_left hx.1]
    exact ((boxes R (subset_univ _) _).inside x hx.1 y).mp byx
  · intro p hp
    have bound := mul_le_mul_of_nonneg_left (avg p hp)
      (by positivity : 0 ≤ (1/2:ℝ)^(Fintype.card I))
    rw [density_count]
    refine le_trans (le_of_eq ?_) (bound.trans_eq (by ring))
    rw [← toss_mul]
    apply toss_congr
    intro R _
    exact fair_count L (fun x => ¬g R x)
  · intro R x hx
    change CanFill f d owner current x (m R x)
    unfold m; rw [ite_eq_left hx.1]
    exact (boxes R (subset_univ _) _).safe _ hx.1

variable {L : Set (Word I)} {D : Word I → Finset I} {A : ℝ}

def Refresh.apply (h : Refresh L D A) (R : Finset I) (x z : Word I) := pin (h.move R x) z x

lemma Refresh.inside (h : Refresh L D A) (R : Finset I) (x z : Word I) :
    SameOff (h.move R x) (h.apply R x z) x := fun i hi => by simp [apply,pin,hi]

lemma Refresh.outside (h : Refresh L D A) (R : Finset I) (x z : Word I) :
    SameOff R (h.apply R x z) x := fun i hi => h.inside R x z i fun g => hi (h.subset R x g)

/-- Swap the movable bits with a fresh fair word. The same set of sites is
movable on return, so this preserves the live marginal for each fixed mask. -/
theorem Refresh.stationary (h : Refresh L D A) (R : Finset I) (g : Word I → ℝ) :
    fair (fun x => fair fun z => bit (x ∈ L)*g (h.apply R x z)) = fair (fun x => bit (x ∈ L)*g x) := by
  let T := fun p : Word I × Word I => (h.apply R p.1 p.2,pin (h.move R p.1) p.1 p.2)
  have inv : Function.Involutive T := by
    rintro ⟨x,z⟩
    have eq := (h.closed R _ _ (h.inside R x z)).1
    change (pin (h.move R (h.apply R x z)) (pin (h.move R x) x z) (h.apply R x z),
      pin (h.move R (h.apply R x z)) (h.apply R x z) (pin (h.move R x) x z)) = (x,z)
    rw [eq]
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ h.move R x <;> simp [apply,pin,hi]
  have eq := Equiv.sum_comp inv.toPerm (fun p => bit (p.1 ∈ L)*g p.1)
  change ∑ p : Word I × Word I, bit (h.apply R p.1 p.2 ∈ L)*g (h.apply R p.1 p.2) = _ at eq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  have same (x z) : bit (x ∈ L)*g (h.apply R x z) = bit (h.apply R x z ∈ L)*g (h.apply R x z) := by
    rw [(h.closed R _ _ (h.inside R x z)).2]
  calc
    _ = fair (fun x => fair fun _ : Word I => bit (x ∈ L)*g x) := by
      simp_rw [same]
      unfold fair
      rw [← mul_sum,eq,mul_sum]
    _ = _ := by simp

end
end GeodesicConsensus
