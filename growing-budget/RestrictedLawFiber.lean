import EntropyData

noncomputable section
namespace GrowingBudget.Restrict
open Finset Real RestrictionEnvelope
open scoped Classical
variable {α β γ : Type} (S : Finset α)

def avg (f : α → ℝ) := (∑ x ∈ S, f x) / S.card

lemma avg_add (f g : α → ℝ) : avg S (fun x => f x + g x) = avg S f + avg S g := by
  simp [avg,sum_add_distrib,add_div]

lemma avg_sub (f g : α → ℝ) : avg S (fun x => f x - g x) = avg S f - avg S g := by
  simp [avg,sum_sub_distrib,sub_div]

lemma avg_mul (a : ℝ) (f : α → ℝ) : avg S (fun x => a * f x) = a * avg S f := by
  simp [avg,← mul_sum,mul_div_assoc]

lemma avg_sum (T : Finset β) (f : α → β → ℝ) :
    avg S (fun x => ∑ i ∈ T, f x i) = ∑ i ∈ T, avg S (fun x => f x i) := by
  unfold avg; rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul]

lemma avg_const (hne : S.Nonempty) (a : ℝ) : avg S (fun _ => a) = a := by
  have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  simp [avg,h]

lemma avg_mono {f g : α → ℝ} (h : ∀ x ∈ S, f x ≤ g x) : avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma exists_avg_lt (hne : S.Nonempty) {f : α → ℝ} {c : ℝ}
    (h : avg S f < c) : ∃ x ∈ S, f x < c := by
  by_contra! hn
  exact h.not_ge ((avg_const S hne c).ge.trans (avg_mono S hn))

def part (Z : α → β) (x : α) := S.filter fun y => Z y = Z x

lemma part_ne (Z : α → β) {x : α} (hx : x ∈ S) : (part S Z x).Nonempty :=
  ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

lemma part_mem (Z : α → β) {x y : α} (hy : y ∈ part S Z x) : y ∈ S ∧ Z y = Z x :=
  mem_filter.mp hy

lemma avg_split (Z : α → β) (f : α → ℝ) :
    avg S (fun x => avg (part S Z x) f) = avg S f := by
  unfold avg
  congr 1
  have hz : ∀ x ∈ S, Z x ∈ S.image Z := fun x hx => mem_image_of_mem Z hx
  rw [← sum_fiberwise_of_maps_to hz, ← sum_fiberwise_of_maps_to hz f]
  apply sum_congr rfl
  intro z hz
  have h : (S.filter fun x => Z x = z).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact part_ne S Z hx
  have hc : ((S.filter fun x => Z x = z).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  refine (sum_congr rfl (g := fun _ => (∑ y ∈ S.filter (fun y => Z y = z), f y) /
    (S.filter fun y => Z y = z).card) ?_).trans ?_
  · intro x hx; simp only [part,(mem_filter.mp hx).2]
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hc]

abbrev uniform (_ : ↥S) : ℝ := (S.card:ℝ)⁻¹

lemma uniform_sum (hne : S.Nonempty) : ∑ x : ↥S, uniform S x = 1 := by
  have h : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  simp [uniform,h]

lemma uniform_avg (f : α → ℝ) :
    ∑ x : ↥S, uniform S x * f x.val = avg S f := by
  unfold uniform avg
  rw [← mul_sum,div_eq_inv_mul]
  congr 1
  exact sum_attach S f

lemma uniform_mass (Z : α → β) (x : α) :
    fibreMass (uniform S) (fun u => Z u.val) (Z x) = ((part S Z x).card:ℝ) / S.card := by
  unfold fibreMass uniform part
  rw [← sum_filter]
  have hc : ((univ : Finset ↥S).filter fun a => Z a.val = Z x).card =
      (S.filter fun y => Z y = Z x).card := by
    apply card_bij (fun a _ => a.val)
    · exact fun a ha => mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y,(mem_filter.mp hy).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩,rfl⟩
  rw [sum_const,hc,nsmul_eq_mul,div_eq_mul_inv]

def cond (B : α → β) (Y : α → γ) := conditionalEntropy (uniform S)
    (fun x => B x.val) (fun x => Y x.val)

lemma cond_formula (B : α → β) (Y : α → γ) : cond S B Y =
    avg S (fun x => (log (part S Y x).card - log (part S (fun u => (Y u,B u)) x).card) / log 2) := by
  unfold cond conditionalEntropy
  let J := fun u => (Y u,B u)
  have eq (x : ↥S) :
      log (fibreMass (uniform S) (fun u => Y u.val) (Y x.val)) -
      log (fibreMass (uniform S) (fun u => (Y u.val,B u.val)) (Y x.val,B x.val)) =
      log (part S Y x.val).card - log (part S J x.val).card := by
    have hs : (S.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨_,x.property⟩).ne'
    rw [uniform_mass S Y,uniform_mass S J,log_div (by
      exact_mod_cast (card_pos.mpr (part_ne S Y x.property)).ne') hs, log_div (by
      exact_mod_cast (card_pos.mpr (part_ne S J x.property)).ne') hs]; ring
  rw [← uniform_avg,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [eq x, mul_assoc,div_eq_mul_inv]

lemma cond_split {δ : Type} (B : α → β) (Y : α → γ) (Z : α → δ) :
    avg S (fun x => cond (part S Z x) B Y) = cond S B (fun x => (Y x,Z x)) := by
  rw [cond_formula S]
  conv_rhs => rw [← avg_split S Z]
  unfold avg
  congr 1
  apply sum_congr rfl
  intro x hx
  dsimp only
  rw [cond_formula]
  unfold avg
  congr 1
  apply sum_congr rfl
  intro y hy
  dsimp only
  have hZ := (mem_filter.mp hy).2
  have e : part (part S Z x) Y y = part S (fun u => (Y u,Z u)) y := by
    ext u; simp [part,hZ,and_assoc,and_comm]
  have j : part (part S Z x) (fun u => (Y u,B u)) y =
      part S (fun u => ((Y u,Z u),B u)) y := by
    ext u; simp [part,hZ,and_assoc,and_comm]
  rw [e,j]

variable {m r w : ℕ}

def outside (F : Finset (Fin m)) (x : Input m) : Input m :=
  fun i => if i ∈ F then false else x i

def restrict (L : Lists m r w) (F : Finset (Fin m)) (x : Input m) : Law L where
  X := part L.domain (outside F) x
  live := F
  marked := fun _ h => (part_mem _ _ h).1
  fixed := by
    intro y hy z hz i hi
    have h := congrFun (((part_mem _ _ hy).2).trans ((part_mem _ _ hz).2).symm) i
    simpa [outside,hi] using h

def code (L : Lists m r w) (I : Finset (Fin r)) (x : Input m) :=
  fun i : Fin r => if i ∈ I then some (L.first x i) else none

lemma tc_split (L : Lists m r w) (F : Finset (Fin m)) (I : Finset (Fin r)) :
    avg L.domain (fun x => (restrict L F x).tc I) =
    liveMarginals (uniform L.domain) (fun x => x.val) (fun x => code L I x.val) F -
      residualEntropy (uniform L.domain) (fun x => x.val) (fun x => code L I x.val) F := by
  change avg L.domain (fun x => (∑ i ∈ F, cond (part L.domain (outside F) x)
    (fun y => y i) (code L I)) - cond (part L.domain (outside F) x) id (code L I)) = _
  rw [avg_sub,avg_sum]
  simp only [cond_split]; rfl

lemma uniform_entropy (hne : S.Nonempty) :
    entropy (uniform S) (fun x => x.val) = log S.card / log 2 := by
  change cond S id (fun _ => ()) = _
  rw [cond_formula]
  conv_rhs => rw [← avg_const S hne (log S.card / log 2)]
  unfold avg; congr 1
  apply sum_congr rfl
  intro x hx
  have e : part S (fun _ => ()) x = S := by ext; simp [part]
  have e' : part S (fun y => ((),id y)) x = {x} := by
    ext y
    by_cases h : y = x <;> simp [part,h,hx]
  dsimp only
  rw [e,e']; simp

def loss {L : Lists m r w} (μ : Law L) :=
  (μ.live.card:ℝ) - entropy μ.prob (fun x => x.val)

lemma loss_avg (L : Lists m r w) (hne : L.domain.Nonempty) (F : Finset (Fin m)) :
    avg L.domain (fun x => loss (restrict L F x)) ≤ log ((2:ℝ)^m / L.domain.card) / log 2 := by
  let P := uniform L.domain
  let X := fun x : ↥L.domain => x.val
  let Z := fun x : ↥L.domain => outside F x.val
  have hp : ∀ x, 0 ≤ P x := fun _ => by unfold P uniform; positivity
  have hs := uniform_sum L.domain hne
  have capZ : entropy P Z ≤ (Fᶜ.card:ℝ) := by
    have h := conditionalEntropy_tuple_le_sum P (fun i x => X x i) (fun _ => ()) hp (Fᶜ)
    have key : entropy P Z = conditionalEntropy P
        (labelTuple (fun i x => X x i) Fᶜ) (fun _ => ()) := by
      apply conditionalEntropy_equiv
      · intro x y
        rw [labelTuple_eq_iff]
        constructor
        · intro he i hi
          simpa [Z,X,outside,mem_compl.mp hi] using congrFun he i
        · intro he
          funext i
          by_cases hi : i ∈ F
          · simp [Z,outside,hi]
          · simpa [X,Z,outside,hi] using he i (mem_compl.mpr hi)
      · intros; rfl
    rw [key]
    refine h.trans ((sum_le_sum (fun i _ => conditionalEntropy_bit_le_one P (fun x => X x i)
      (fun _ => ()) hp hs)).trans ?_)
    simp
  have eq : entropy P X = entropy P Z + conditionalEntropy P X Z := by
    rw [← entropy_chain]
    apply conditionalEntropy_equiv
    · intro x y; simp only [Prod.mk.injEq]
      exact ⟨fun he => ⟨congrArg (outside F) he,he⟩,And.right⟩
    · intros; rfl
  have key : cond L.domain id (fun x => ((), outside F x)) = conditionalEntropy P X Z := by
    apply conditionalEntropy_equiv
    · intros; rfl
    · intros; simp [Z]
  change avg L.domain (fun x => (F.card:ℝ) -
    cond (part L.domain (outside F) x) id (fun _ => ())) ≤ _
  rw [avg_sub,avg_const _ hne,cond_split,key]
  have card : (Fᶜ.card:ℝ) + F.card = m := by
    exact_mod_cast (by simp : Fᶜ.card + F.card = m)
  have h : (L.domain.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  have H : entropy P X = log L.domain.card / log 2 := uniform_entropy _ hne
  rw [log_div (by positivity) h,log_pow,sub_div,mul_div_cancel_right₀ _ (by positivity : log 2 ≠ 0)]
  linarith

lemma key_le {L : Lists m r w} (μ : Law L) (Y : ↥μ.X → β) :
    conditionalEntropy μ.prob (fun x => x.val) Y ≤
      ∑ j ∈ μ.live, conditionalEntropy μ.prob (fun x => x.val j) Y := by
  have eq : conditionalEntropy μ.prob (fun x => x.val) Y =
      conditionalEntropy μ.prob (labelTuple (fun j x => x.val j) μ.live) Y := by
    apply conditionalEntropy_equiv
    · intro x y
      rw [labelTuple_eq_iff]
      constructor
      · exact fun h i _ => congrFun h i
      · intro h; funext i
        by_cases hi : i ∈ μ.live
        · exact h i hi
        · exact μ.fixed _ x.property _ y.property i hi
    · intros; rfl
  rw [eq]
  exact conditionalEntropy_tuple_le_sum _ _ _ (fun x => by unfold Law.prob; positivity) _

lemma tc_nonneg {L : Lists m r w} (μ : Law L) (I : Finset (Fin r)) : 0 ≤ μ.tc I :=
  sub_nonneg.mpr (key_le μ (μ.labels I))

lemma loss_nonneg {L : Lists m r w} (μ : Law L) (hne : μ.X.Nonempty) : 0 ≤ loss μ := by
  apply sub_nonneg.mpr
  apply (key_le μ (fun _ => ())).trans
  have hs := uniform_sum μ.X hne
  apply (sum_le_sum (fun i _ => conditionalEntropy_bit_le_one μ.prob (fun x => x.val i)
    (fun _ => ()) (fun x => by unfold Law.prob; positivity) hs)).trans
  simp

#print axioms loss_avg
#print axioms tc_nonneg
#print axioms tc_split
end GrowingBudget.Restrict
