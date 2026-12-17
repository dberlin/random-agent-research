module
public import FoolProofWalsh

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset
variable {n k l u : ℕ}

def seedsOn (n bits : ℕ) (G : ℕ → Tape) (i : Fin (2^bits)) : Cube n := fun j => G i j

def disc (G : Fin l → Cube n) (f : Fn n) := avg (fun i => f (G i)) - avg f

def Exact (k : ℕ) (G : Fin l → Cube n) := ∀ s : SetN n, s.card ≤ k → ∀ h : Fn n,
  On s h → disc G h = 0

theorem wise_exact {bits : ℕ} {G : ℕ → Tape} (h : Wise n k bits G) :
    Exact k (seedsOn n bits G) := by
  intro s hs f hf
  let g := seedsOn n bits G
  have hx (z : SetN n) : avg (fun i => coeff f z * χ z (g i)) =
      avg (fun x => coeff f z * χ z x) := by
    by_cases hsub : z ⊆ s
    · by_cases he : z = ∅
      · subst z; simp [χ,g]
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
      obtain ⟨π,hπ⟩ := h (s.image Fin.val) (card_image_le.trans hs)
        (by intro q hq; obtain ⟨i,_,rfl⟩ := mem_image.mp hq; exact i.isLt)
        (fun q => decide (q = a.val))
      have neg (i) : χ z (g (π i)) = - χ z (g i) := by
        have hr : χ (z.erase a) (g (π i)) = χ (z.erase a) (g i) := by
          apply chi_on
          intro j hj
          obtain ⟨hne,hj'⟩ := mem_erase.mp hj
          have hh := hπ i j (mem_image.mpr ⟨j,hsub hj',rfl⟩)
          simpa [g,seedsOn,show j.val ≠ a.val from fun h => hne (Fin.ext h)] using hh
        have ha' : g (π i) a = !(g i a) := by
          simpa [g,seedsOn] using hπ i a (mem_image.mpr ⟨a,hsub ha,rfl⟩)
        unfold χ at *
        rw [← mul_prod_erase _ _ ha,← mul_prod_erase z (fun j => sign (g i j)) ha,hr,ha']
        cases g i a <;> simp [sign]
      have eq := Equiv.sum_comp π (fun i => χ z (g i))
      simp only [neg,sum_neg_distrib] at eq
      have hz : ∑ i, χ z (g i) = 0 := by linarith
      have hz' : avg (χ z) = 0 := by
        simpa [coeff] using flip_zero z (fun _ => 1) ha (fun _ => rfl)
      rw [avg_mul,avg_mul,hz']
      simp [avg,hz]
    simp [hf.vanish hsub]
  have hi : f = synth (coeff f) := funext (fun x => (inversion f x).symm)
  change avg (fun i => f (g i)) - avg f = 0
  apply sub_eq_zero.mpr
  conv_lhs => arg 1; ext i; rw [hi]
  conv_rhs => rw [hi]
  unfold synth
  rw [avg_sum _ (fun z i => coeff f z * χ z (g i)),avg_sum _ (fun z x => coeff f z * χ z x)]
  exact sum_congr rfl (fun z _ => hx z)

theorem disc_sub (G : Fin l → Cube n) (f g : Fn n) :
    disc G (fun x => f x - g x) = disc G f - disc G g := by
  unfold disc; rw [avg_sub,avg_sub]; ring

theorem disc_sum {α : Type} (G : Fin l → Cube n) (s : Finset α) (f : α → Fn n)
    {a : ℚ} (h : ∀ i ∈ s, |disc G (f i)| ≤ a) :
    |disc G (fun x => ∑ i ∈ s, f i x)| ≤ s.card * a := by
  unfold disc
  rw [avg_sum _ (fun i j => f i (G j)),avg_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ a h).trans_eq (nsmul_eq_mul ..))

def Weight (k : ℕ) (f : Fn n) := (∀ x, |f x| ≤ 1) ∧ ∃ s : SetN n, s.card ≤ k ∧ On s f

theorem Weight.mul {f g : Fn n} {m : ℕ} (hf : Weight k f) (hg : Weight m g) :
    Weight (k+m) (fun x => f x * g x) := by
  obtain ⟨hf,s,hs,hf'⟩ := hf
  obtain ⟨hg,z,hz,hg'⟩ := hg
  refine ⟨fun x => ?_,s ∪ z,(card_union_le ..).trans (Nat.add_le_add hs hz),fun x y e => ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (hf x) (hg x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp only [hf' x y (fun i hi => e i (mem_union_left _ hi)),
      hg' x y (fun i hi => e i (mem_union_right _ hi))]

theorem weight_one (k : ℕ) : Weight (n := n) k (fun _ => 1) :=
  ⟨fun _ => by simp,∅,by simp,fun _ _ _ => rfl⟩

def terms (n k : ℕ) := (univ : Finset (SetN n)).filter (fun s => s.card ≤ k)

theorem terms_bound (hn : n ≤ 2^u) (k : ℕ) : (terms n k).card ≤ 2^(k+1+u*k) := by
  have he : terms n k = univ.filter (fun s : SetN n => s.card ∈ range (k+1)) := by
    ext; simp [terms]
  rw [he,← sum_card_fiberwise_eq_card_filter]
  have hh (i) (hi : i ∈ range (k+1)) :
      (univ.filter (fun s : SetN n => s.card = i)).card ≤ (2^u)^k := by
    rw [← Fintype.card_subtype,Fintype.card_finset_len,Fintype.card_fin]
    exact (Nat.choose_le_pow n i).trans ((Nat.pow_le_pow_left hn i).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp hi))))
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [smul_eq_mul,card_range,pow_add,← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)

def low (k : ℕ) (f : Test n) : Fn n := fun x => ∑ s ∈ terms n k, coeff (val f) s * χ s x

theorem low_error (k : ℕ) (f : Test n) :
    avg (fun x => (val f x - low k f x)^2) = tail k (val f) := by
  have he : low k f = synth (fun s => if s.card ≤ k then coeff (val f) s else 0) := by
    funext x; simp [low,terms,sum_filter,synth,ite_mul]
  rw [parseval (fun x => val f x - low k f x),he]
  apply sum_congr rfl
  intro s _
  rw [coeff_sub,synth_coeff]
  by_cases h : s.card ≤ k <;> simp [h,show k < s.card ↔ ¬ s.card ≤ k by omega]

theorem coeff_bound (f : Test n) (s : SetN n) : |coeff (val f) s| ≤ 1 := by
  have hh (x : Cube n) : |val f x * χ s x| ≤ 1 := by
    rw [abs_mul,chi_abs]; cases e : f x <;> simp [val,bit,e]
  exact abs_le.mpr ⟨(avg_const (α := Cube n) (-1)).symm.le.trans (avg_mono (fun x => (abs_le.mp (hh x)).1)),
    (avg_mono (fun x => (abs_le.mp (hh x)).2)).trans (avg_const _).le⟩

theorem disc_low (G : Fin l → Cube n) (k m : ℕ) {h₀ : Fn n} (h : Weight k h₀)
    (f : Test n) (g : Fn n) {a : ℚ}
    (hh : ∀ z : Fn n, Weight (k+m) z → |disc G (fun x => z x * g x)| ≤ a) :
    |disc G (fun x => h₀ x * (low m f x * g x))| ≤ (terms n m).card * a := by
  let w := fun (s : SetN n) x => h₀ x * (coeff (val f) s * χ s x)
  have hw (s) (hs : s ∈ terms n m) : Weight (k+m) (w s) := by
    apply h.mul
    refine ⟨fun x => ?_,s,(mem_filter.mp hs).2,fun x y e => ?_⟩
    · rw [abs_mul,chi_abs,mul_one]; exact coeff_bound ..
    exact congrArg (fun a => coeff (val f) s * a) (chi_on s x y e)
  have he : (fun x => h₀ x * (low m f x * g x)) =
      fun x => ∑ s ∈ terms n m, w s x * g x := by
    funext x
    simp only [low,w,sum_mul,mul_sum,mul_assoc]
  rw [he]
  exact disc_sum G _ (fun s x => w s x * g x) (fun s hs => hh _ (hw s hs))

#print axioms wise_exact
end Oracle.PH.Fool
