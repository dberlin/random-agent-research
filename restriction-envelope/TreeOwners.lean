import TreeAverage
import TreeMarginals

noncomputable section
namespace RestrictionEnvelope.Tree
open Finset
open scoped Classical
variable {Ω ι α κ : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {h D R : ℕ} {U p η : ℝ}

private def Hits (P : Finset κ → Prop) (A : Finset (Finset κ)) : ℝ :=
  (A.filter P).card

private lemma charge_bit (T : Levels κ h) (pool : Finset (Finset (Finset κ)))
    (cover : ∀ S : Finset (Finset κ), (T.nodes ∩ S).card ≤ R →
      (T.atDepth (Fin.last h) ∩ S).card ≤ D → ∃ C ∈ pool, Disjoint C S)
    (hu : 1 ≤ U) (hd : 8*U ≤ D*gap) (hr : 8*((h:ℝ)+1)*U ≤ R*gap)
    (P : Finset κ → Prop) :
    8*((h:ℝ)+1)*U ≤ 8*((h:ℝ)+1)*U * (∑ C ∈ pool, if ∀ I ∈ C, ¬ P I then (1:ℝ) else 0) +
      gap * (∑ d, Hits P (T.atDepth d)) + ((h:ℝ)+1)*gap * Hits P (T.atDepth (Fin.last h)) := by
  let S := univ.filter P
  have eq (A : Finset (Finset κ)) : A ∩ S = A.filter P := by ext; simp [S]
  have bound : ((T.nodes ∩ S).card : ℝ) ≤ ∑ d, Hits P (T.atDepth d) := by
    have sub : T.nodes ∩ S ⊆ univ.biUnion (fun d => (T.atDepth d).filter P) := by
      intro I hi
      obtain ⟨hn,hs⟩ := mem_inter.mp hi
      obtain ⟨d,hd',hi⟩ := mem_biUnion.mp hn
      exact mem_biUnion.mpr ⟨d,hd',mem_filter.mpr ⟨hi,(mem_filter.mp hs).2⟩⟩
    unfold Hits
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have hg := gap_pos
  have h0 : 0 < U := zero_lt_one.trans_le hu
  have pos (A : Finset (Finset κ)) : 0 ≤ Hits P A := Nat.cast_nonneg _
  have pos₁ : 0 ≤ 8*((h:ℝ)+1)*U * (∑ C ∈ pool, if ∀ I ∈ C, ¬ P I then (1:ℝ) else 0) := by
    apply mul_nonneg (by positivity); exact sum_nonneg fun _ _ => by split <;> norm_num
  have pos₂ := mul_nonneg hg.le (show 0 ≤ ∑ d, Hits P (T.atDepth d) from sum_nonneg fun _ _ => pos _)
  have pos₃ := mul_nonneg (show 0 ≤ ((h:ℝ)+1)*gap by positivity) (pos (T.atDepth (Fin.last h)))
  by_cases hn : (T.nodes ∩ S).card ≤ R
  · by_cases hl : (T.atDepth (Fin.last h) ∩ S).card ≤ D
    · obtain ⟨C,hc,hdis⟩ := cover S hn hl
      have hc' : ∀ I ∈ C, ¬ P I := fun I hi hp =>
        disjoint_left.mp hdis hi (mem_filter.mpr ⟨mem_univ _,hp⟩)
      have one : (1:ℝ) ≤ ∑ C ∈ pool, if ∀ I ∈ C, ¬ P I then (1:ℝ) else 0 := by
        rw [sum_boole,Nat.one_le_cast]
        exact card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,hc'⟩⟩
      exact (le_mul_of_one_le_right (by positivity) one).trans
        ((le_add_of_nonneg_right pos₂).trans (le_add_of_nonneg_right pos₃))
    · rw [eq] at hl
      have hl' : (D:ℝ) ≤ Hits P (T.atDepth (Fin.last h)) := Nat.cast_le.mpr (le_of_not_ge hl)
      have cost := hd.trans (mul_le_mul_of_nonneg_right hl' hg.le)
      linarith only [pos₁,pos₂,mul_le_mul_of_nonneg_left cost (show 0 ≤ (h:ℝ)+1 by positivity)]
  · have hn' := (show (R:ℝ) ≤ (T.nodes ∩ S).card by exact_mod_cast le_of_not_ge hn).trans bound
    linarith only [pos₁,pos₃,hr,mul_le_mul_of_nonneg_right hn' hg.le]

variable (w : Ω → ℝ) (X : Ω → ι → Bool) (L : κ → Ω → α)

private def mass (F : Finset ι) (A : Finset (Finset κ)) :=
  ∑ I ∈ A, volume w (fun x => F.filter (Own w X (labelTuple L I) F x))

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
private lemma mass_eq (F : Finset ι) (A : Finset (Finset κ)) :
    (∑ x, w x * ∑ i ∈ F, Hits (fun I => Own w X (labelTuple L I) F x i) A) = mass w X L F A := by
  unfold mass volume Hits
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  simp only [natCast_card_filter]
  rw [sum_comm]

private lemma mass_le (T : Levels κ h) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (F : Finset ι) (d : Fin (h+1)) :
    gap * mass w X L F (T.atDepth d) ≤ (Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
      ∑ k, conditionalEntropy w (L k) (frozen X F) := by
  have size : (T.atDepth d).card ≤ Fintype.card κ := by
    calc
      _ = ∑ _I ∈ T.atDepth d, (1 : ℕ) := by simp
      _ ≤ ∑ I ∈ T.atDepth d, (id I).card := sum_le_sum fun I hi => card_pos.mpr (T.filled d I hi)
      _ = ((T.atDepth d).biUnion id).card := (card_biUnion (T.disjoint d)).symm
      _ ≤ _ := card_le_univ _
  have deficit : 0 ≤ (Fintype.card ι : ℝ) - entropy w X := by
    have base := entropy_frozen_le w X hw hs ∅
    rw [show frozen X ∅ = X by funext ω j; simp [frozen]] at base
    exact sub_nonneg.mpr (by simpa using base)
  unfold mass
  rw [mul_sum]
  refine (sum_le_sum fun I _ => owner_volume w X (labelTuple L I) F hw hs).trans ?_
  refine (residualEntropy_level_deficit w X L hw hs F (T.atDepth d) id (T.disjoint d)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) deficit)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => conditionalEntropy_nonneg w (L k) (frozen X F) hw)

private lemma weighted {β : Type} (B : Finset β) (f : β → Ω → ℝ) :
    (∑ x, w x * ∑ b ∈ B, f b x) = ∑ b ∈ B, ∑ x, w x * f b x := by
  simp only [mul_sum]; rw [sum_comm]

private lemma scale_weight (c : ℝ) (f : Ω → ℝ) :
    (∑ x, w x * (c * f x)) = c * ∑ x, w x * f x := by
  rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma charge_set (T : Levels κ h) (pool : Finset (Finset (Finset κ)))
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (cover : ∀ S : Finset (Finset κ), (T.nodes ∩ S).card ≤ R →
      (T.atDepth (Fin.last h) ∩ S).card ≤ D → ∃ C ∈ pool, Disjoint C S)
    (hu : 1 ≤ U) (hd : 8*U ≤ D*gap) (hr : 8*((h:ℝ)+1)*U ≤ R*gap)
    (F : Finset ι) :
    8*U * F.card ≤ 8*U * (∑ C ∈ pool, volume w (allowed w X L C F)) +
      2*((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
        ∑ k, conditionalEntropy w (L k) (frozen X F)) := by
  let H := (h:ℝ)+1
  let cost := (Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
    ∑ k, conditionalEntropy w (L k) (frozen X F)
  let B := fun d x => ∑ i ∈ F, Hits (fun I => Own w X (labelTuple L I) F x i) (T.atDepth d)
  have point (x : Ω) : (F.card:ℝ) * (8*H*U) ≤
      8*H*U * (∑ C ∈ pool, ((allowed w X L C F x).card:ℝ)) +
      gap * (∑ d, B d x) + H*gap * B (Fin.last h) x := by
    have a := sum_le_sum (s := F) fun i _ => charge_bit T pool cover hu hd hr
      (fun I => Own w X (labelTuple L I) F x i)
    simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at a
    rw [sum_comm (s := F) (t := pool), sum_comm (s := F) (t := univ)] at a
    simpa only [B,allowed,H,sum_boole] using a
  have big := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (point x) (hw x)
  rw [← sum_mul,hs,one_mul] at big
  simp only [mul_add,sum_add_distrib] at big
  rw [scale_weight,scale_weight,scale_weight,weighted,weighted] at big
  simp only [B,mass_eq] at big
  have all : gap * (∑ d, mass w X L F (T.atDepth d)) ≤ H * cost := by
    rw [mul_sum]
    have a := sum_le_sum (s := univ) fun d _ => mass_le w X L T hw hs F d
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,H,cost] using a
  have hp : 0 < H := by unfold H; positivity
  have last : gap * mass w X L F (T.atDepth (Fin.last h)) ≤ cost := mass_le w X L T hw hs F _
  apply le_of_mul_le_mul_left _ hp
  change H * _ ≤ H * (_ + 2 * cost)
  unfold volume
  linarith only [big,all,mul_le_mul_of_nonneg_left last hp.le]

/-- A single pruning works for a positive average volume of live bits. -/
theorem owners [Nonempty ι] (T : Levels κ h) (pool : Finset (Finset (Finset κ)))
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (size : pool.card ≤ 2^(2*R+2))
    (cover : ∀ S : Finset (Finset κ), (T.nodes ∩ S).card ≤ R →
      (T.atDepth (Fin.last h) ∩ S).card ≤ D → ∃ C ∈ pool, Disjoint C S)
    (hp : 0 < p) (hp' : p ≤ 1) (hu : 1 ≤ U)
    (budget : ((Fintype.card κ : ℝ) * ((Fintype.card ι : ℝ) - entropy w X) +
      sample p univ.toList (fun F => ∑ k, conditionalEntropy w (L k) (frozen X F))) /
        (p * Fintype.card ι) ≤ U)
    (hd : 8*U ≤ D*gap) (hr : 8*((h:ℝ)+1)*U ≤ R*gap)
    (he : η = ((2:ℝ)^(2*R+4))⁻¹) :
    ∃ C ∈ pool, 2*η*(p*Fintype.card ι) ≤ sample p univ.toList (fun F => volume w (allowed w X L C F)) := by
  have ha := sample_mono hp.le hp' univ.toList (charge_set w X L T pool hw hs cover hu hd hr)
  rw [sample_mul,sample_card,sample_add,sample_mul,sample_sum,sample_mul,sample_add,sample_const] at ha
  have hpι : 0 < p * Fintype.card ι := mul_pos hp (by exact_mod_cast Fintype.card_pos)
  rw [div_le_iff₀ hpι] at budget
  have bound : (pool.card:ℝ) * (2*η) ≤ 1/2 := by
    rw [he,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [show 2*R+4 = 2*R+2+2 by omega,pow_add]
    linarith only [show (pool.card:ℝ) ≤ 2^(2*R+2) by exact_mod_cast size]
  by_contra! hn
  have small := sum_le_sum fun C hc => (hn C hc).le
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at small
  have half := small.trans (mul_le_mul_of_nonneg_right bound hpι.le)
  have up := zero_lt_one.trans_le hu
  linarith only [ha,budget,mul_le_mul_of_nonneg_left half up.le,mul_pos up hpι]

#print axioms owners
end RestrictionEnvelope.Tree
