import Predictions
open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {n N L : ℕ} {Y : Word n → Prop} {v : Word n → Word N}

def density (Y : Word n → Prop) := av fun x => flag (Y x)

theorem rich_piece {I : Type} [Fintype I] (Y E : Word n → Prop) (Z : I → Word n → Prop)
    (a : ℝ) (h : density E + Fintype.card I * a < density Y)
    (cover : ∀ x, Y x → ¬ E x → ∃ i, Z i x) : ∃ i, a < density (Z i) := by
  by_contra! hn
  have pt (x) : flag (Y x) ≤ flag (E x) + ∑ i, flag (Z i x) := by
    have nn := sum_nonneg (s:=univ) fun i _ => flag_nn (Z i x)
    by_cases hx : Y x
    · by_cases e : E x
      · exact le_add_of_le_of_nonneg (by simp [flag,hx,e]) nn
      obtain ⟨i,hi⟩ := cover x hx e
      apply le_add_of_nonneg_of_le (flag_nn _)
      apply le_trans _ (single_le_sum (f:=fun i => flag (Z i x)) (fun _ _ => flag_nn _) (mem_univ i))
      simp [flag,hx,hi]
    simp only [flag,hx,ite_false]; exact add_nonneg (flag_nn _) nn
  have b := av_mono pt
  rw [av_add,av_sum (f:=fun i x => flag (Z i x))] at b
  have c := sum_le_sum (s:=univ) fun i _ => hn i
  rw [sum_const,card_univ,nsmul_eq_mul] at c
  exact (not_le_of_gt h) (b.trans (add_le_add le_rfl c))

theorem residual_off (a : Form n) (B : Finset (Fin n)) {x y : Word n} (e : Off B x y) :
    residual a B x = residual a B y := by
  have eq (z) : residual a B z = (∑ i ∈ univ \ B, a.w i * SharedSummaries.sign (z i)) - a.θ := by
    rw [residual,lin_cut,lin,← sum_sdiff (subset_univ B)]; ring
  rw [eq,eq]; congr 1
  exact sum_congr rfl fun i hi => by rw [e i (mem_sdiff.mp hi).2]

theorem lin_on (w : Weight n) (x y : Word n) (h : ∀ i, w i ≠ 0 → x i = y i) : lin w x = lin w y := by
  apply sum_congr rfl; intro i _
  by_cases e : w i = 0
  · simp [e]
  rw [h i e]

theorem stage_condition (p : Chart Y v) (A : Layer N) (C : Finset (Fin n)) (hc : C ⊆ p.S)
    (s : Finset (Fin N)) (B : Fin L → Finset (Fin n)) (a : Word n → Fin N → Form n)
    (ha : ∀ x y, Off (C \ p.D x) x y → a x = a y)
    (hz : ∀ x g i, i ∉ p.targets A g ∩ (C \ p.D x) → (a x g).w i = 0)
    (m t z : ℝ) (cost : ℝ)
    (fixed : ∀ x, av (fun u => flag (¬ Safe s (p.targets A) B (a x) m t z u)) ≤ cost) :
    density (fun x => ¬ Safe s (p.targets A) B (a x) m t z x) ≤ cost := by
  let U := fun x => C \ p.D x
  have co : Coherent U := by
    intro x y e; unfold U; rw [p.stable x y (off_mono (sdiff_subset_sdiff hc le_rfl) e)]
  rw [density,average_inside U co]
  apply le_trans _ (av_const (n:=n) cost).le
  apply av_mono; intro x
  apply le_trans _ (fixed x)
  apply le_of_eq; apply av_congr; intro u
  have he := fill_off (U x) x u
  have eq (g) : lin (a x g).w (fill (U x) x u) = lin (a x g).w u := by
    apply lin_on; intro i hi
    have h : i ∈ U x := Classical.byContradiction fun h => hi (hz x g i fun h' => h (mem_inter.mp h').2)
    simp [fill,h]
  have eq' (g j) : lin (cut (a x g).w (B j)) (fill (U x) x u) = lin (cut (a x g).w (B j)) u := by
    apply lin_on; intro i hi
    by_cases h : i ∈ U x
    · simp [fill,h]
    exact False.elim (hi (by simp [cut,hz x g i fun h' => h (mem_inter.mp h').2]))
  simp only [← ha x _ he,Safe,rare,eq,eq']

/-- The static guessed gates are those of very high fan-in. Every other
    gate that needs its neighbors revealed marks them as omissions. -/
theorem reduce_chart (p : Chart Y v) (A : Layer N) (C B : Finset (Fin n)) (hc : C ⊆ p.S) (hb : B ⊆ C)
    (s H : Finset (Fin N)) (cover : ∀ g ∈ A.gates, 2 ≤ (B ∩ p.targets A g).card → g ∈ s ∨ g ∈ H)
    (a : Word n → Fin N → Form n) (ha : ∀ x y, Off (C \ p.D x) x y → a x = a y)
    (hz : ∀ x g i, i ∉ p.targets A g ∩ (C \ p.D x) → (a x g).w i = 0)
    (he : ∀ x, Y x → ∀ g ∈ A.gates, (a x g).eval x = A.run (v x) g)
    (t : ℝ) (Z : Word n → Prop) (hy : ∀ x, Z x → Y x)
    (guess : ∀ x y, Z x → Z y → ∀ g ∈ H, A.run (v x) g = A.run (v y) g)
    (safe : ∀ x, Z x → ∀ g ∈ s, normCost (a x g).w B < 1 → |lin (cut (a x g).w B) x| < t) :
    ∃ q : Chart Z (fun x => A.run (v x)), q.S = B ∧
      q.D = fun x => omissions s (p.targets A) (a x) t (p.D x) B x := by
  let O := fun x => omissions s (p.targets A) (a x) t (p.D x) B x
  let F := p.targets A
  have sub (x) : B \ O x ⊆ C \ p.D x := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hb h1,fun h => h2 (mem_union_left _ (mem_inter.mpr ⟨h1,h⟩))⟩
  have same (x y) (e : Off (B \ O x) x y) : p.D x = p.D y ∧ a x = a y ∧
      ∀ g, unstable t (a x g) B x ↔ unstable t (a y g) B y := by
    have d := off_mono (sub x) e
    refine ⟨p.stable x y (off_mono (sdiff_subset_sdiff hc le_rfl) d),ha x y d,fun g => ?_⟩
    rw [ha x y d]; unfold unstable; rw [residual_off _ _ (off_mono sdiff_subset e)]
  have stable (x y) (e : Off (B \ O x) x y) : O x = O y := by
    obtain ⟨d,h,u⟩ := same x y e
    unfold O omissions
    rw [d]; congr 1; apply biUnion_congr rfl; intro g _; rw [u]
  let src := fun g => if g ∈ A.gates then
    if h : (B ∩ F g).Nonempty then h.choose else p.source g else p.source g
  suffices ∀ x y, Z x → Z y → Off (B \ O x) x y → ∀ g, x (src g) = y (src g) →
      A.run (v x) g = A.run (v y) g from ⟨⟨B,O,src,stable,this⟩,rfl,rfl⟩
  intro x y hx hy' e g eq
  by_cases hg : g ∈ A.gates
  · by_cases hH : g ∈ H
    · exact guess x y hx hy' g hH
    obtain ⟨d,h,u⟩ := same x y e
    rw [← he x (hy x hx) g hg,← he y (hy y hy') g hg]
    have dep (hxy : ∀ i ∈ B ∩ F g, x i = y i) : (a x g).eval x = (a y g).eval y := by
      rw [← h]; unfold Form.eval
      suffices lin (a x g).w x = lin (a x g).w y by rw [this]
      apply lin_on; intro i hi
      by_cases hb' : i ∈ B
      · exact hxy i (mem_inter.mpr ⟨hb',Classical.byContradiction fun hn => hi (hz x g i fun h => hn (mem_inter.mp h).1)⟩)
      exact e i fun h => hb' (mem_sdiff.mp h).1
    by_cases hh : 2 ≤ (B ∩ F g).card
    · have hs := (cover g hg hh).resolve_right hH
      by_cases hu : unstable t (a x g) B x
      · apply dep; intro i hi
        have ho : i ∈ O x := mem_union_right _ (mem_biUnion.mpr ⟨g,hs,by
          rw [ite_eq_left (show 2 ≤ (B ∩ F g).card ∧ unstable t (a x g) B x from ⟨hh,hu⟩)]; exact hi⟩)
        exact e i fun hn => (mem_sdiff.mp hn).2 ho
      have he' : ¬ unstable t (a y g) B y := fun hy => hu ((u g).mpr hy)
      rw [approx_correct t _ _ _ (safe x hx g hs (lt_of_not_ge fun k => hu (.inl k))) hu,
        approx_correct t _ _ _ (safe y hy' g hs (lt_of_not_ge fun k => he' (.inl k))) he',h,
        residual_off _ _ (off_mono sdiff_subset e)]
    apply dep; intro i hi
    have non : (B ∩ F g).Nonempty := ⟨i,hi⟩
    have hi' : i = src g := by
      unfold src; rw [ite_eq_left hg,dite_eq_left non]
      exact card_le_one.mp (show (B ∩ F g).card ≤ 1 by omega) i hi _ non.choose_spec
    rw [hi']; exact eq
  · simp only [Layer.run,ite_eq_right hg]
    apply p.unary x y (hy x hx) (hy y hy') (off_mono ((sub x).trans (sdiff_subset_sdiff hc le_rfl)) e) g
    simpa [src,hg] using eq

#print axioms stage_condition
#print axioms reduce_chart
end AlignedCells
