module
public import ErrorRows
public import ProfileExponent
public import PrimeReciprocals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DivisorProfiles.Error
open Finset GrowingBudget GrowingBudget.FreqModel
open scoped Classical
noncomputable section
variable {m l s t : ℕ} {P : Finset ℕ} {C γ ρ r c : ℝ}

/-- Only erroneous *acceptances* count. -/
def badInputs (P : Finset ℕ) (f : Input m → Bool) :=
  (accepted f).filter fun x => ∃ p ∈ P, p ∣ value x

private theorem countRows (S : Finset (Fin m)) (T : Finset (Input m)) :
    ((T.card:ℝ)) = ∑ a : Bits Sᶜ, ((univ.filter fun v => merge S a v ∈ T).card:ℝ) := by
  let F : Bits Sᶜ × Bits S ≃ Input m := {
    toFun := fun p => merge S p.1 p.2
    invFun := fun x => (fun i => x i.val,fun i => x i.val)
    left_inv := by
      rintro ⟨a,v⟩; apply Prod.ext
      · funext i; simp [merge,box]
      · funext i; simp [merge,box]
    right_inv := by intro x; funext i; by_cases e : i ∈ S <;> simp [merge,box,e] }
  have h := Fintype.sum_equiv F (fun p => if merge S p.1 p.2 ∈ T then (1:ℝ) else 0)
    (fun x => if x ∈ T then (1:ℝ) else 0) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter] using h.symm

private theorem accounting {I X : Type} [Fintype I] [Fintype X] {M K Z R : ℝ}
    (row : I → X → Bool) (L E : I → ℝ) (hp : 0 < K) (hm : 0 < M)
    (size : (Fintype.card I:ℝ)*M = Z) (hρ : 0 < ρ ∧ ρ < 1)
    (hL : ∀ i, L i ≤ M) (hE : ∀ i, 0 ≤ E i)
    (lower : 2*Z/K ≤ ρ*(∑ i, L i) - ∑ i, E i)
    (cost : ∀ D : Finset I, ∀ u, (∀ i ∈ D, row i = u ∧ M ≤ K*L i ∧ E i ≤ ρ*L i) → (D.card:ℝ) ≤ R) :
    Z/K ≤ (univ.image row).card * (R*M) := by
  let D := univ.filter fun i => M ≤ K*L i ∧ E i ≤ ρ*L i
  let w := fun i => ρ*L i - E i
  have high (i : I) : w i ≤ M := by
    have a := mul_le_mul_of_nonneg_left (hL i) hρ.1.le
    unfold w; linarith [hE i,mul_lt_mul_of_pos_right hρ.2 hm]
  have low : (∑ i ∈ univ \ D, w i) ≤ Z/K := by
    calc
      _ ≤ ∑ _i ∈ univ \ D, M/K := by
        apply sum_le_sum; intro i hi
        by_cases b : E i ≤ ρ*L i
        · have le : K*L i < M := lt_of_not_ge fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e,b⟩)
          have u : L i ≤ M/K := (le_div_iff₀ hp).mpr (by linarith)
          unfold w; linarith [hE i,mul_le_mul_of_nonneg_left u hρ.1.le,
            mul_lt_mul_of_pos_right hρ.2 (show 0 < M/K by positivity)]
        · unfold w; linarith [show 0 < M/K by positivity]
      _ ≤ ∑ _i : I, M/K := sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := D)) (fun _ _ _ => by positivity)
      _ = Z/K := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,size]
  have top : (∑ i ∈ D, w i) ≤ (univ.image row).card * (R*M) := by
    rw [← sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem row (mem_univ i) : ∀ i ∈ D, row i ∈ univ.image row),
      ← nsmul_eq_mul,← sum_const]
    apply sum_le_sum; intro u _
    apply (sum_le_card_nsmul _ _ _ (fun i _ => high i)).trans
    rw [nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ hm.le
    exact cost _ u fun i hi => ⟨(mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2⟩
  rw [mul_sum,← sum_sub_distrib,← sum_sdiff (subset_univ D)] at lower
  change 2*Z/K ≤ (∑ i ∈ univ \ D, w i) + ∑ i ∈ D, w i at lower
  rw [mul_div_assoc] at lower
  linarith only [lower,low,top]

private theorem lower_mass {X L E : ℝ} (hx : 0 ≤ X) (hc : 0 < C)
    (hr : r < ρ) (slack : 1 ≤ C*((ρ-r)*c)) (hm : c*(2*X) ≤ ((m:ℝ)+1)^2*L) (he : E ≤ r*L) :
    2*X/(C*((m:ℝ)+1)^2) ≤ ρ*L-E := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right slack hx,
    mul_le_mul_of_nonneg_left hm (mul_nonneg hc.le (sub_nonneg.mpr hr.le)),
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C*((m:ℝ)+1)^2)]

theorem profile_estimate (reg : Regime P (m+1) l s t C γ ρ) (hr : r < ρ) (slack : 1 ≤ C*((ρ-r)*c))
    {f : Input m → Bool} (hm : c*2^(m+1) ≤ ((m:ℝ)+1)^2*(accepted f).card)
    (he : ((badInputs P f).card:ℝ) ≤ r*(accepted f).card)
    (j : ℕ) (hj : j+2*(2*l) ≤ m) :
    (2:ℝ)^(s*t) ≤ 4*C*((m:ℝ)+1)^2*profileNumber (block m j (2*(2*l))) f*2^(2*(2*l)) := by
  let S := block m j (2*(2*l))
  let row := fun (a : Bits Sᶜ) (v : Bits S) => f (merge S a v)
  let M := (2:ℝ)^(2*(2*l))
  let K := C*((m:ℝ)+1)^2
  let L := fun a : Bits Sᶜ => ((univ.filter fun v => merge S a v ∈ accepted f).card:ℝ)
  let E := fun a : Bits Sᶜ => ((univ.filter fun v => merge S a v ∈ badInputs P f).card:ℝ)
  let R := 2*(2:ℝ)^(m+1)*(1/2^s)^t
  have hc := reg.pos
  have sc : S.card = 2*(2*l) := block_card hj
  have size : (Fintype.card (Bits Sᶜ):ℝ)*M = 2^m := by
    simp only [Bits,M,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
    rw [← sc,card_compl_add_card,Fintype.card_fin]
  have cap (a) : L a ≤ M := by
    have eq : (Fintype.card (Bits S):ℝ) = M := by simp [M,Bits,sc]
    rw [← eq]; exact Nat.cast_le.mpr (card_le_univ _)
  rw [pow_succ 2 m,mul_comm ((2:ℝ)^m)] at hm
  have low := lower_mass (by positivity : (0:ℝ) ≤ 2^m) hc hr slack hm he
  rw [countRows S (accepted f),countRows S (badInputs P f)] at low
  have cost (D : Finset (Bits Sᶜ)) (u : Bits S → Bool)
      (h : ∀ a ∈ D, row a = u ∧ M ≤ K*L a ∧ E a ≤ ρ*L a) : (D.card:ℝ) ≤ R := by
    rcases D.eq_empty_or_nonempty with e|⟨a,ha⟩
    · rw [e,card_empty,Nat.cast_zero]; unfold R; positivity
    obtain ⟨off,inj,lim,rep⟩ := offsets (m := m) (j := j) (k := 2*(2*l))
    let T := univ.filter fun v => u v = true
    let A := T.image off
    have yes (b) (hb : b ∈ D) (v) : merge S b v ∈ accepted f ↔ u v = true := by
      simp only [accepted,mem_filter,mem_univ,true_and]
      rw [← (h b hb).1]
    have num (b) (hb : b ∈ D) : L b = (A.card:ℝ) := by
      simp only [L,A,T,card_image_of_injective _ inj,yes b hb]
    have dense := (h a ha).2.1
    rw [num a ha] at dense
    have small (b) (hb : b ∈ D) : ((errors P A j (base (S := S) b)).card:ℝ) ≤ ρ*A.card := by
      rw [← num b hb]
      apply le_trans _ (h b hb).2.2
      have eq : errors P A j (base (S := S) b) = (univ.filter fun v => merge S b v ∈ badInputs P f).image off := by
        ext z; simp only [errors,A,T,mem_filter,mem_image,badInputs,mem_univ,true_and,yes b hb]
        constructor
        · rintro ⟨⟨v,hv,rfl⟩,p,hp,dv⟩
          refine ⟨v,⟨hv,p,hp,?_⟩,rfl⟩
          rw [merge_value,rep]; exact dv
        · rintro ⟨v,⟨hv,p,hp,dv⟩,rfl⟩
          rw [merge_value,rep] at dv
          exact ⟨⟨v,hv,rfl⟩,p,hp,dv⟩
      rw [eq,card_image_of_injective _ inj]
    have ib : Function.Injective (base (S := S)) := fun _ _ e => bitSum_inj Sᶜ (Nat.add_left_cancel e)
    rw [← card_image_of_injective D ib]
    apply exceptional reg j (A := A) _ (by simpa [M,K] using dense)
    · intro y hy; obtain ⟨b,_,rfl⟩ := mem_image.mp hy; rw [base,pow_succ]; have := bitSum_lt b; omega
    · intro y hy; obtain ⟨b,hb,rfl⟩ := mem_image.mp hy; exact small b hb
    · intro y hy; obtain ⟨v,_,rfl⟩ := mem_image.mp hy; exact mem_range.mpr (lim v)
  have up := accounting row L E (by unfold K; positivity : 0 < K) (by unfold M; positivity) size reg.rho cap
    (fun _ => Nat.cast_nonneg _) low cost
  change (2:ℝ)^m/K ≤ (profileNumber S f:ℝ)*(R*M) at up
  unfold R K M at up
  rw [pow_succ 2 m,one_div,inv_pow,← pow_mul] at up
  change (2:ℝ)^(s*t) ≤ 4*C*((m:ℝ)+1)^2*profileNumber S f*2^(2*(2*l))
  field_simp at up
  linarith only [up]

#print axioms profile_estimate
end
end DivisorProfiles.Error
