module

public import PromisePopulationLayer

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset Module PriceDensity Spectral BinExtraction
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {r n m h i t : ℕ} (c : I → Fin h)

lemma telescope (u : Cube I → ℝ) (le : i ≤ m) :
    (∑ a ∈ Ico i m, step c a u) = (projection (panel c m)).op u - (projection (panel c i)).op u := by
  induction m,le using Nat.le_induction with
  | base => simp
  | succ m le ih =>
    rw [sum_Ico_succ_top le,ih,step,LinearMap.sub_apply]
    abel

lemma tail (P : System g r) (hn : 0 < n) (sz : (m+1)^h ≤ 2^t) (fit : 16384*(4*(2*4))*n ≤ r) :
    ∃ K : Kernel J,
      (∀ p, (∀ x, |p x| ≤ 2) → ∀ z, |rotate c (slice P m p) z - act K p z| ≤ toll t) ∧
      ∀ d p, Deg (blocks J).coord d p → Deg bit (min m (max t (d/n))) (act K p) := by
  have ex (a : ℕ) : ∃ K : Kernel J, a ∈ Ico t m →
      (∀ p, act K p ∈ panel c (a+1)) ∧
      (∀ p, (∀ x, |p x| ≤ 2) → ∀ z, |act K p z| ≤ 2*(1/64:ℝ)^(a+1)) ∧
      ∀ p, Deg (blocks J).coord (n*(a+1)-1) p → act K p = step c a (rotate c (slice P m p)) := by
    by_cases ha : a ∈ Ico t m
    · obtain ⟨ta,am⟩ := mem_Ico.mp ha
      obtain ⟨K,hK⟩ := correction c P hn (Nat.succ_le_of_lt am)
        (sz.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le ta))) fit
      exact ⟨K,fun _ => hK⟩
    exact ⟨fun _ _ => 0,fun e => (ha e).elim⟩
  choose L law using ex
  let raw : Kernel J := fun z x => column P m x z
  have initial (p : Blocks J → ℝ) : act raw p = slice P m p :=
    funext fun z => (slice_expand P m p z).symm
  let K : Kernel J := fun z x => after (rotate c) raw z x - ∑ a ∈ Ico t m, L a z x
  have point (p : Blocks J → ℝ) (z : Cube I) :
      (∑ a ∈ Ico t m, act (L a) p) z = ∑ a ∈ Ico t m, act (L a) p z :=
    map_sum (LinearMap.proj z : (Cube I → ℝ) →ₗ[ℝ] ℝ) (fun a => act (L a) p) (Ico t m)
  have eval (p : Blocks J → ℝ) : act K p = rotate c (slice P m p) - ∑ a ∈ Ico t m, act (L a) p := by
    rw [← initial,← act_after]
    funext z
    rw [Pi.sub_apply,point]
    simp only [act,K,sub_mul,sum_sub_distrib,sum_mul]
    rw [sum_comm (s:=univ) (t:=Ico t m)]
  refine ⟨K,?_,?_⟩
  · intro p hp z
    rw [eval,Pi.sub_apply,sub_sub_cancel,point]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun a ha => (law a ha).2.1 p hp z)).trans
    have le := tail_cost ((Ico t m).image (fun a => a+1)) (t:=t) (by
      intro k hk
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
      exact Nat.lt_succ_of_le (mem_Ico.mp ha).1)
    rw [sum_image (by intro a _ b _ e; exact Nat.add_right_cancel e)] at le
    exact le
  intro d p hp
  rw [eval]
  let u := rotate c (slice P m p)
  have top : u ∈ panel c m := ⟨_,slice_degree P m p,rfl⟩
  apply panel_degree c
  by_cases heavy : m ≤ t
  · rw [min_eq_left (heavy.trans (le_max_left ..)),Ico_eq_empty_of_le heavy,sum_empty,sub_zero]
    exact top
  let b := min m (max t (d/n))
  have tb : t ≤ b := le_min (by omega) (le_max_left ..)
  have bm : b ≤ m := min_le_left ..
  have exacts : (∑ a ∈ Ico b m, act (L a) p) = u - (projection (panel c b)).op u := by
    refine Eq.trans ?_ ((telescope c u bm).trans (by rw [(projection (panel c m)).fix u top]))
    apply sum_congr rfl
    intro a ha
    obtain ⟨ba,am⟩ := mem_Ico.mp ha
    have le : d/n ≤ a := by unfold b at ba; omega
    have hd : d < n*(a+1) := by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_of_le le)
    exact (law a (mem_Ico.mpr ⟨tb.trans ba,am⟩)).2.2 p (hp.mono (by omega))
  have lower : (∑ a ∈ Ico t b, act (L a) p) ∈ panel c b := by
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨ta,ab⟩ := mem_Ico.mp ha
    exact panel_mono c (Nat.succ_le_of_lt ab) ((law a (mem_Ico.mpr ⟨ta,ab.trans_le bm⟩)).1 p)
  change u - ∑ a ∈ Ico t m, act (L a) p ∈ panel c b
  rw [← sum_Ico_consecutive _ tb bm,exacts,add_comm,← sub_sub,sub_sub_cancel]
  exact (panel c b).sub_mem ((projection _).output _) lower

end PartialComposition.Population
