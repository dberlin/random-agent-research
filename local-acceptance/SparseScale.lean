import SparseLists
import RestrictedLaw
import RegularTree

namespace LocalAcceptance.Sparse
open Real Finset RestrictionEnvelope
open GrowingBudget (segments cap Lists CutLaw groups smallRate D Law)
open GrowingBudget.Restrict
open scoped Classical
noncomputable section
variable {m w r K B L : ℕ} {k₀ : ℝ}

def rounds (k₀ : ℝ) : ℕ := 2^(12*cap k₀-1)

def invRate (k₀ : ℝ) : ℕ := 2^(16*cap k₀)

def correlations (P : Lists m (segments k₀) w) (V : Finset (Finset (Fin (segments k₀))))
    (s : GrowingBudget.Scale) :=
  (∑ I : ↥(groups V (D k₀)), liveCorrelation (uniform P.domain) (fun x => x.val)
      (fun x => code P I.val x.val) s.p) ≤ 4 / 2^(11*cap k₀)

/-- Start the dyadic search at B·L/m. Unlike a constant density search,
this keeps the selected live layer O(L), uniformly in the program. -/
theorem sparse_scale (hk : 1 ≤ k₀) (hm : 0 < m) (P : Lists m (segments k₀) w)
    (hne : P.domain.Nonempty) (V : Finset (Finset (Fin (segments k₀))))
    (hv : V.card ≤ 2*segments k₀) (hb : 0 < B*L) (room : 2^rounds k₀ * (B*L) ≤ m) :
    ∃ s : GrowingBudget.Scale, s.H = cap k₀ ∧ (B:ℝ)*L ≤ s.p*m ∧
      s.p*m ≤ (2:ℝ)^rounds k₀ * (B*L) ∧ correlations P V s := by
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let u := (B:ℝ)*L/m
  have hpos : (0:ℝ) < B*L := by exact_mod_cast hb
  have hu : 0 < u := by unfold u; positivity
  have hr : (2:ℝ)^rounds k₀ * u ≤ 1 := by
    unfold u
    rw [← mul_div_assoc, div_le_one (by positivity : 0 < (m:ℝ))]
    exact_mod_cast room
  have hG : Fintype.card ↥(groups V (D k₀)) ≤ 2^cap k₀ := by
    rw [Fintype.card_coe]; exact GrowingBudget.groups_card hk V hv
  obtain ⟨i,hi,hc⟩ := growing_common_rate (uniform P.domain) (fun x => x.val)
    (fun I : ↥(groups V (D k₀)) => fun x => code P I.val x.val)
    (fun _ => by unfold uniform; positivity) (uniform_sum _ hne) (GrowingBudget.cap_pos hk) hu hG hr
  have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi.le
  have hq := (mul_le_mul_of_nonneg_right hle hu.le).trans hr
  refine ⟨⟨cap k₀,2^i*u,by positivity,hq⟩,rfl,?_,?_,hc⟩
  · change _ ≤ 2^i*u*m
    rw [mul_assoc,show u*m = (B:ℝ)*L from div_mul_cancel₀ _ (by positivity)]
    exact le_mul_of_one_le_left hpos.le (one_le_pow₀ (by norm_num))
  · change 2^i*u*m ≤ _
    rw [mul_assoc,show u*m = (B:ℝ)*L from div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right hle hpos.le

/-- Exceptions can depend on the entire live set. Their expected size,
not the size of a union over the exponentially many live sets, is paid. -/
theorem indexed_bad (P : Lists m r w) (hne : P.domain.Nonempty) (s : GrowingBudget.Scale)
    (E : Cube m → Finset (GrowingBudget.Input m)) {a : ℝ} (ha : 0 < a) (hw : s.p*w ≤ 2*a) :
    sample s.p univ.toList (fun F => avg P.domain (fun x => bad (E F) ⌊4*a⌋₊ (restrict P F x))) ≤
      sample s.p univ.toList (fun F => ((E F).card:ℝ))/P.domain.card + r*(1/a) := by
  let u := ⌊4*a⌋₊
  let f := fun (F : Cube m) => fun (x : GrowingBudget.Input m) => if x ∈ E F then (1:ℝ) else 0
  have add (F : Cube m) (x : GrowingBudget.Input m) :
      flag P (E F) u F x = f F x + flag P ∅ u F x := by simp [flag,f]
  have point (F : Cube m) : avg P.domain (fun x => bad (E F) u (restrict P F x)) ≤
      (E F).card / (P.domain.card:ℝ) + avg P.domain (fun x => bad ∅ u (restrict P F x)) := by
    change avg P.domain (fun x => avg (GrowingBudget.Restrict.part P.domain (outside F) x) (flag P (E F) u F)) ≤
      _ + avg P.domain (fun x => avg (GrowingBudget.Restrict.part P.domain (outside F) x) (flag P ∅ u F))
    rw [avg_split,avg_split,show flag P (E F) u F = fun x => f F x + flag P ∅ u F x from funext (add F),
      avg_add]
    apply add_le_add _ le_rfl
    unfold avg f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2)))
      (by positivity)
  apply (sample_mono s.pos.le s.le_one _ fun F _ => point F).trans
  rw [sample_add,sample_div]
  apply add_le_add le_rfl
  simpa [u] using bad_estimate P hne s ∅ ha hw

theorem indexed_charge (hk : 1 ≤ k₀) (hm : 0 < m) (P : Lists m (segments k₀) w)
    (hne : P.domain.Nonempty) (V : Finset (Finset (Fin (segments k₀)))) (s : GrowingBudget.Scale)
    (hc : correlations P V s) (size : (2:ℝ)^(32*cap k₀) ≤ s.p*m)
    (hw : s.p*w ≤ 2*base k₀ (s.p*m))
    (deficit : log ((2:ℝ)^m / P.domain.card) ≤ s.p*m / (2:ℝ)^(16*cap k₀))
    (E : Cube m → Finset (GrowingBudget.Input m))
    (he : invRate k₀ * sample s.p univ.toList (fun F => ((E F).card:ℝ)) ≤ P.domain.card) :
    ∃ μ : Law P, μ.X.Nonempty ∧ GrowingBudget.Restrict.charge (s.p*m) (groups V (D k₀))
      (E μ.live) ⌊4*base k₀ (s.p*m)⌋₊ μ < smallRate k₀*(s.p*m)/2 := by
  let n := s.p*m
  let a := base k₀ n
  let u := ⌊4*a⌋₊
  let G := groups V (D k₀)
  have hn : 0 < n := mul_pos s.pos (by positivity)
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) (base_large hk size)
  have lossBd : sample s.p univ.toList (fun F => avg P.domain (fun x => loss (restrict P F x))) ≤
      2*(n/2^(16*cap k₀)) := by
    apply (sample_mono s.pos.le s.le_one _ fun F _ => loss_avg P hne F).trans
    rw [sample_const,div_le_iff₀ (by positivity : 0 < log 2)]
    apply deficit.trans
    change n/2^(16*cap k₀) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left GrowingBudget.half_le_log_two
      (show 0 ≤ n/2^(16*cap k₀) by positivity)]
  have failBd : sample s.p univ.toList (fun F => avg P.domain (fun x => bad (E F) u (restrict P F x))) ≤
      1/2^(16*cap k₀) + segments k₀*(1/a) := by
    apply (indexed_bad P hne s E ha hw).trans
    apply add_le_add _ le_rfl
    have hN : 0 < (P.domain.card:ℝ) := by exact_mod_cast card_pos.mpr hne
    rw [div_le_div_iff₀ hN (by positivity),one_mul,mul_comm]
    simpa [invRate] using he
  let f := fun F x => GrowingBudget.Restrict.charge n G (E F) u (restrict P F x)
  have bd : sample s.p univ.toList (fun F => avg P.domain (f F)) < smallRate k₀*n/2 := by
    apply lt_of_le_of_lt _ (total_cost_lt hk size)
    unfold f GrowingBudget.Restrict.charge
    simp only [avg_add,avg_mul]
    change sample s.p univ.toList (fun F => avg P.domain (fun _ => ((F.card:ℝ)-n)^2/n) +
      avg P.domain (fun x => loss (restrict P F x)) +
      avg P.domain (fun x => ∑ I : ↥G, (restrict P F x).tc I.val) +
      n * avg P.domain (fun x => bad (E F) u (restrict P F x))) ≤ _
    simp only [avg_const _ hne,sample_add,sample_mul]
    exact add_le_add (add_le_add (add_le_add (variance_estimate s hm) lossBd)
      (tc_estimate P s G hm hc)) (mul_le_mul_of_nonneg_left failBd hn.le)
  obtain ⟨F,hF⟩ := exists_sample_lt s.pos.le s.le_one bd
  obtain ⟨x,hx,h⟩ := exists_avg_lt _ hne hF
  exact ⟨restrict P F x,part_ne _ _ hx,h⟩

def amplification (k₀ : ℝ) (B : ℕ) : ℕ := (2*B + 4*segments k₀ + 1)*2^(32*cap k₀)

def ceiling (k₀ : ℝ) (B : ℕ) : ℕ := 2^rounds k₀ * amplification k₀ B

theorem amplification_pos (k₀ : ℝ) (B : ℕ) : 0 < amplification k₀ B := by
  unfold amplification; positivity

theorem large_enough (s : GrowingBudget.Scale)
    (hs : (amplification k₀ B:ℝ)*L ≤ s.p*m) (hL : 0 < L) :
    (2:ℝ)^(32*cap k₀) ≤ s.p*m ∧ 2*(B:ℝ)*L ≤ s.p*m ∧
      ((4:ℝ)*segments k₀+1)*L ≤ s.p*m / (2:ℝ)^(16*cap k₀) := by
  have h1 := one_le_pow₀ (n := 32*cap k₀) (by norm_num : (1:ℝ) ≤ 2)
  have hp : (2:ℝ)^(16*cap k₀) ≤ 2^(32*cap k₀) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  unfold amplification at hs
  push_cast at hs
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ hs
    exact (le_mul_of_one_le_left (by positivity) (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) hl)
  · apply le_trans _ hs
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (by linarith : 2*(B:ℝ) ≤ 2*B+4*segments k₀+1).trans
      (le_mul_of_one_le_right (by positivity) h1)
  · rw [le_div_iff₀ (by positivity),mul_right_comm]
    apply le_trans _ hs
    gcongr; linarith

theorem schedule_loss {g n : ℕ} (hm : K+2 ≤ m)
    (hL : Nat.clog 2 g + Nat.clog 2 m ≤ L) (hn : 0 < n)
    (hd : 2^m ≤ (g*g*(width K m r + 1))^r * n * 2^L) :
    log ((2:ℝ)^m/n) ≤ (4*(r:ℝ)+1)*L := by
  have hg : g ≤ 2^L := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hm' : m ≤ 2^L := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : width K m r + 1 ≤ 2^L * 2^L := by
    apply le_trans _ (Nat.mul_le_mul hm' hm')
    unfold width
    have := Nat.div_le_self (K*m) r
    nlinarith only [this,Nat.mul_le_mul_right m hm,hm,Nat.zero_le K]
  have hs : g*g*(width K m r+1) ≤ 2^(4*L) := by
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul hg hg) hw)
    rw [← pow_add,← pow_add,show L+L+(L+L) = 4*L by omega]
  have hd' : 2^m ≤ 2^((4*r+1)*L)*n := by
    apply hd.trans
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs r)))
    rw [mul_right_comm,← pow_mul,← pow_add,show 4*L*r+L = (4*r+1)*L by ring]
  have hle : (2:ℝ)^m/n ≤ (2:ℝ)^((4*r+1)*L) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hd')
  apply (log_le_log (by positivity) hle).trans
  rw [log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) GrowingBudget.log_two_le

theorem cut_width (s : GrowingBudget.Scale) (hk : 1 ≤ k₀) (hK : K ≤ k₀)
    (hs : (2:ℝ)^(32*cap k₀) ≤ s.p*m) :
    s.p * width K m (segments k₀) ≤ 2*base k₀ (s.p*m) := by
  have h := Nat.div_mul_le_self (K*m) (segments k₀)
  have hw : (width K m (segments k₀) : ℝ) ≤ (K:ℝ)*m/segments k₀+1 := by
    unfold width
    rw [Nat.cast_add,Nat.cast_one]
    apply add_le_add _ le_rfl
    exact (le_div_iff₀ (seg_pos _)).mpr (by exact_mod_cast h)
  apply (mul_le_mul_of_nonneg_left hw s.pos.le).trans
  have he : (K:ℝ) ≤ k k₀ := hK.trans ((by linarith : k₀ ≤ k₀+1).trans (Nat.le_ceil _))
  have h' : s.p * (K*m / segments k₀) ≤ base k₀ (s.p*m) := by
    rw [← mul_div_assoc,mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (mul_nonneg s.pos.le (by positivity)))
      (seg_pos _).le
  rw [mul_add,mul_one]
  linarith only [h',s.le_one,base_large hk hs]

theorem indexed_cut (hk : 1 ≤ k₀) (hm : 0 < m) (P : Lists m (segments k₀) w)
    (hne : P.domain.Nonempty) (V : Finset (Finset (Fin (segments k₀)))) (s : GrowingBudget.Scale)
    (hc : correlations P V s) (size : (2:ℝ)^(32*cap k₀) ≤ s.p*m)
    (hw : s.p*w ≤ 2*base k₀ (s.p*m))
    (deficit : log ((2:ℝ)^m / P.domain.card) ≤ s.p*m / (2:ℝ)^(16*cap k₀))
    (E : Cube m → Finset (GrowingBudget.Input m))
    (he : invRate k₀ * sample s.p univ.toList (fun F => ((E F).card:ℝ)) ≤ P.domain.card) :
    ∃ F : Cube m, ∃ S : CutLaw (K := k₀) P s (E F) V, S.μ.live = F := by
  obtain ⟨μ,hμ,h⟩ := indexed_charge hk hm P hne V s hc size hw deficit E he
  obtain ⟨S,heq⟩ := from_charge_eq hk size V (E μ.live) μ hμ h
  exact ⟨μ.live,S,congrArg (fun ν => ν.live) heq⟩

#print axioms schedule_loss
#print axioms indexed_cut
#print axioms sparse_scale
#print axioms indexed_charge
end
end LocalAcceptance.Sparse
