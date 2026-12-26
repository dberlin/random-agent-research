module
public import RoundingProfile
import all RoundingProfile
import all WeightedRounding

/-! Joint-profile rounding. The linear operator and all its cutoffs are shared
by every monomial. Only the *proof of its degree* depends on the monomial:
a Taylor coefficient beyond the available slot degree vanishes. -/

@[expose] public section
noncomputable section
namespace PartialComposition.JointProfile
open Weighted WeightedRounding RoundingProfile Round Smooth Disk Form Finset
open scoped Classical ContDiff

variable {Ω I J K : Type} {x : J → Ω → ℝ} {F : Field Ω I} {d c m : ℕ}

open Polynomial in
private theorem high_zero (f : Form x d c F) (y : I → Ω → ℝ) (z : Ω) (w : I → ℂ)
    (i : ℕ) (hi : d < i) : (series (line F y z w)).coeff i = 0 := by
  induction f generalizing i with
  | @scalar c p t =>
    have q : series (line (fun z _ => (p z:ℂ)) y z w) = C (p z:ℂ) :=
      series_of fun _ => eval_C.symm
    rw [q,coeff_C,ite_eq_right hi.ne']
  | @add d c F G f g ih jh =>
    change (series (fun s => line F y z w s + line G y z w s)).coeff i = 0
    rw [series_add (f.line_poly ..) (g.line_poly ..),coeff_add,ih i hi,jh i hi,add_zero]
  | @slot d c F a f ih =>
    have q : series (line (fun z w => F z w*w a) y z w) =
        series (line F y z w)*C (w a)+series (line F y z w)*C (y a z:ℂ)*X := by
      apply series_of; intro t
      rw [eval_add,eval_mul,eval_mul,eval_mul,eval_X,eval_C,eval_C,(f.line_poly ..).eval]
      unfold line; ring
    cases i with
    | zero => omega
    | succ i =>
      rw [q,coeff_add,coeff_mul_X,coeff_mul_C,coeff_mul_C,ih (i+1) (by omega),
        ih i (by omega),zero_mul,zero_mul,add_zero]
  | mono _ _ _ ih => exact ih i (by omega)

private theorem truncate_min (f : Form x d c F) (y : I → Ω → ℝ) (h : ∀ i, Deg x m (y i))
    (N : ℕ) : Form x d (c+min d N*m) (cut F y N) := by
  have eq : cut F y (min d N) = cut F y N := by
    funext z w
    apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right d N)))
    intro i hi he
    exact high_zero f y z w i (by simp only [mem_range] at hi he; omega)
  rw [← eq]; exact f.truncate y h _

/-- At scale `i` both the shared cutoff and the individual degree apply. -/
def layers (b M n : ℕ) := ∑ i ∈ range n, 4^i * min b (k M i)

private theorem evaluate_joint {A : ℕ → I → Ω → ℝ} (D : ∀ j i, Deg x (m*4^j) (A j i))
    (f : Form x d c F) (M j : ℕ) :
    ∃ P, Deg x (c+d*m+4*m*layers d M j) P ∧ ∀ z, evaluate A M j F z = (P z:ℂ) := by
  induction j generalizing F c with
  | zero =>
    simpa only [layers,range_zero,sum_empty,mul_zero,add_zero,evaluate,cascade] using
      f.apply_real (m:=m) (A 0) (fun i => by simpa using D 0 i)
  | succ j ih =>
    obtain ⟨P,p,q⟩ := ih (truncate_min f _ (diff_degree D j) (k M j))
    refine ⟨P,p.mono (le_of_eq ?_),q⟩
    rw [layers,layers,sum_range_succ,pow_succ]; ring

private theorem layers_linear (b M n : ℕ) : layers b M n ≤ 2*M := by
  suffices 4*layers b M n + 8*(M/4^n) ≤ 8*M by omega
  induction n with
  | zero => simp [layers]
  | succ n ih =>
    have t := Smooth.charge M n 1
    rw [one_mul,mul_one] at t
    have l := Nat.mul_le_mul_left (4^n) (min_le_right b (k M n))
    rw [show layers b M (n+1) = layers b M n + 4^n * min b (k M n) by
      rw [layers,layers,sum_range_succ]]
    rw [pow_succ 4 n] at t ⊢
    linarith

/- The potential 4 v x/(v+x) sums the two geometric bounds without
choosing an integer nearest the crossover x = v. -/
private theorem potential_step {u v a S : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (lo : a ≤ u) (hi : a*u ≤ v^2) (ih : S*(v+u) ≤ 4*v*u) :
    (S+a)*(v+4*u) ≤ 4*v*(4*u) := by
  have av : a ≤ v := by nlinarith
  have t : a*(v+u)*(v+4*u) ≤ 12*v^2*u := by
    linarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg v),
      mul_le_mul_of_nonneg_right av (mul_nonneg hv hu.le),
      mul_le_mul_of_nonneg_right hi hu.le,mul_nonneg (sq_nonneg v) hu.le]
  apply (mul_le_mul_iff_of_pos_right (show 0 < v+u by positivity)).mp
  linarith only [t,mul_le_mul_of_nonneg_right ih (show 0 ≤ v+4*u by positivity)]

/-- The square-root bound for the installed scale convention (degree `4^i`,
cutoff `M/16^i`). Even counting the full slot degree anew at each scale suffices. -/
theorem layers_sqrt (b M n : ℕ) : (layers b M n:ℝ) ≤ 4*Real.sqrt (b*M:ℝ) := by
  by_cases hb : b = 0
  · simp [hb,layers]
  let v := Real.sqrt (b*M:ℝ)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  let u (i : ℕ) := (4:ℝ)^i*b
  have hu (i) : 0 < u i := by unfold u; positivity
  have t : (layers b M n:ℝ)*(v+u n) ≤ 4*v*u n := by
    induction n with
    | zero => simp only [layers,range_zero,sum_empty,Nat.cast_zero,zero_mul]; have := hu 0; positivity
    | succ n ih =>
      rw [show layers b M (n+1) = layers b M n + 4^n * min b (k M n) by
        rw [layers,layers,sum_range_succ],Nat.cast_add,
        show u (n+1) = 4*u n by unfold u; rw [pow_succ]; ring]
      refine potential_step (hu n) hv ?_ ?_ ih
      · unfold u; exact_mod_cast Nat.mul_le_mul_left (4^n) (min_le_left b (k M n))
      · rw [show v^2 = (b*M:ℝ) from Real.sq_sqrt (by positivity)]
        unfold u
        have l := (Nat.mul_le_mul_right (16^n) (min_le_right b (k M n))).trans
          (Nat.div_mul_le_self M (16^n))
        have e : 4^n * min b (k M n) * (4^n*b) ≤ b*M := by
          apply le_trans _ (Nat.mul_le_mul_left b l)
          rw [show (16:ℕ) = 4*4 by decide,mul_pow]; exact le_of_eq (by ring)
        exact_mod_cast e
  apply (mul_le_mul_iff_of_pos_right (hu n)).mp
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hv) (Nat.cast_nonneg _)).trans t

variable [Fintype I] {w : I → ℝ} {B : ℝ}

def bandDegree (e : K → I → ℕ) (B : ℝ) (w : I → ℝ) (a : K) (g : ℕ) :=
  ∑ i ∈ band B w g, e a i

def envelope (D : ℕ → ℕ) (g : ℕ) : ℝ := max (D g:ℝ) (Real.sqrt (2^g))

def score (D b : ℕ → ℕ) (G : ℕ) : ℝ :=
  ∑ g ∈ range G, decay g * Real.sqrt (b g * envelope D g)

def peak (s : Finset K) (e : K → I → ℕ) (B : ℝ) (w : I → ℝ) (G : ℕ) : ℝ :=
  if hs : s.Nonempty then
    s.sup' hs fun a => score (classDegree s e B w) (bandDegree e B w a) G
  else 0

/-- The joint profile `J_*`, including the original truncated profile as one
of the two alternatives and taking the empty maximum to be zero. -/
def jointProfile (s : Finset K) (e : K → I → ℕ) (B : ℝ) (w : I → ℝ) (G : ℕ) : ℝ :=
  min (profile (classDegree s e B w) G) (1 + peak s e B w G ^ 2)

theorem joint_one (s : Finset K) (e : K → I → ℕ) (G : ℕ) :
    1 ≤ jointProfile s e B w G :=
  le_min (profile_one ..) (le_add_of_nonneg_right (sq_nonneg _))

private theorem layer_price (D : ℕ → ℕ) (g h b : ℕ) :
    let M := cap (D g) h (shift g)
    (layers b M M:ℝ) ≤ 8 * Real.sqrt (b * envelope D g) / 4^h + 4*16^shift g := by
  intro M
  by_cases l : D g / 16^h ≤ 16^shift g
  · have t : layers b M M ≤ 4 * 16^shift g :=
      (layers_linear ..).trans (by unfold M cap; omega)
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast t)
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply (layers_sqrt ..).trans
  have t : (M:ℝ)*16^h ≤ 4*envelope D g := by
    have q : M * 16^h ≤ 4*D g := by
      apply le_trans (Nat.mul_le_mul_right _ (show M ≤ 4*(D g / 16^h) by unfold M cap; omega))
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    exact (show (M:ℝ)*16^h ≤ 4*D g by exact_mod_cast q).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  have nn : 0 ≤ envelope D g := (Nat.cast_nonneg _).trans (le_max_left ..)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← pow_mul,mul_comm h,pow_mul,show (4:ℝ)^2=16 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg b)]

private theorem reserves (G : ℕ) : (∑ g ∈ range G, decay g * 16^shift g) ≤ 16777217 := by
  simpa only [cap,Nat.zero_div,Nat.zero_add,Nat.cast_pow,Nat.cast_ofNat] using
    paid (fun _ => 0) G

/-- Each monomial pays a bounded total for its own retained corrections.
The cap and the precision are common to all monomials, even when different
terms attain the class maxima. -/
theorem aggregate (s : Finset K) (e : K → I → ℕ) (B : ℝ) (w : I → ℝ) (G : ℕ)
    (a : K) (ha : a ∈ s) :
    let D := classDegree s e B w
    let h := depth (jointProfile s e B w G)
    let M := fun g => cap (D g) h (g/8+5)
    (∑ g ∈ range G, decay g * layers (bandDegree e B w a g) (M g) (M g)) ≤ 67108876 := by
  intro D h M
  let L := jointProfile s e B w G
  let b := bandDegree e B w a
  rcases min_choice (profile D G) (1 + peak s e B w G ^ 2) with eq | eq
  · have h' : h = depth (profile D G) := congrArg depth eq
    calc
      _ ≤ ∑ g ∈ range G, 2*(decay g * (M g:ℝ)) := by
        apply sum_le_sum; intro g _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast layers_linear (b g) (M g) (M g))
          (decay_pos g).le
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        unfold M; rw [h']
        change 2*(∑ g ∈ range G, decay g * (cap (D g) (depth (profile D G)) (shift g):ℝ)) ≤ _
        linarith [paid D G]
  have sq : peak s e B w G ^ 2 ≤ ((4:ℝ)^h)^2 := by
    rw [← pow_mul,mul_comm h,pow_mul,show (4:ℝ)^2=16 by norm_num]
    have t : L < 16^h := depth_cover (joint_one ..)
    have l : L = 1 + peak s e B w G ^ 2 := eq
    linarith
  have q : score D b G ≤ 4^h := by
    apply le_trans _ (le_of_sq_le_sq sq (by positivity))
    rw [peak,dite_eq_left (show s.Nonempty from ⟨a,ha⟩)]
    exact le_sup' (f:=fun a => score D (bandDegree e B w a) G) ha
  calc
    _ ≤ ∑ g ∈ range G, (8*(decay g * Real.sqrt (b g * envelope D g))/4^h +
        4*(decay g * 16^shift g)) := by
      apply sum_le_sum; intro g _
      exact (mul_le_mul_of_nonneg_left (layer_price D g h (b g)) (decay_pos g).le).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum]
      have l : 8*score D b G / 4^h ≤ 8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      unfold score at l; linarith [reserves G]

/-! Reprice the same class operators, keeping the common error analysis.
The inexpensive singleton rules need no change. -/

private def surcharge (s : Finset K) (e : K → I → ℕ) (B : ℝ) (w : I → ℝ)
    (G h : ℕ) (a : K) : ℕ ⊕ I → ℝ
  | .inl g =>
    let M := cap (classDegree s e B w g) h (shift g)
    B * decay g * layers (bandDegree e B w a g) M M
  | .inr _ => (((16*Fintype.card I:ℕ):ℝ)+1)*(B*decay G)

private theorem total_surcharge (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (hn : 0 < Fintype.card I) (G : ℕ) (hg : cutoffIndex (Fintype.card I) ≤ G)
    (a : K) (ha : a ∈ s) :
    let h := depth (jointProfile s e B w G)
    (∑ g ∈ parts I G, surcharge s e B w G h a g) ≤ 67108893*B := by
  intro h
  have scale : (Fintype.card I:ℝ)^2 * decay G ≤ 1 := by
    rw [dec,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp hg
  have q : (Fintype.card I:ℝ) * (16*(Fintype.card I:ℝ)+1) ≤ 17*(Fintype.card I:ℝ)^2 := by
    nlinarith [show (1:ℝ) ≤ Fintype.card I by exact_mod_cast hn]
  rw [parts,sum_disjSum]
  simp only [surcharge,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,
    mul_assoc B,← Finset.mul_sum,RoundingProfile.shift,h]
  have l := aggregate s e B w G a ha
  dsimp only at l
  linarith only [mul_le_mul_of_nonneg_left l hb.le,
    mul_le_mul_of_nonneg_right q (mul_nonneg hb.le (decay_pos G).le),
    mul_le_mul_of_nonneg_left scale hb.le]

private def Valid (s : Finset K) (e : K → I → ℕ) (B : ℝ) (w : I → ℝ)
    (G h : ℕ) (g : ℕ ⊕ I) (P : K → (I → ℝ) → ℝ) :=
  (∀ a ∈ s, Cost w (RoundingProfile.charge h *
    (2*bill (slice B w G g) w e a + surcharge s e B w G h a g)) (P a)) ∧
  ∀ z : Box I, Rule s (partVal (slice B w G g) e)
    (fun i => plateau (bits h) (z.val i)) (fun a => P a z.val) (loss I g)

set_option maxHeartbeats 800000 in
private theorem band_rule (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (G h g : ℕ) (hg : g < G) :
    ∃ P, Valid s e B w G h (.inl g) P := by
  let u := band B w g
  let b := B * decay g
  let D := classDegree s e B w g
  let M := cap D h (shift g)
  let T := fun i (z : Box I) => if i ∈ u then z.val i else 0
  have t (i) (z : Box I) : |T i z| ≤ 1 := by
    unfold T; split; exact z.property i; simp
  have bp : 0 ≤ b := mul_nonneg hb.le (decay_pos g).le
  have ht (i) : ∃ p, Cost w b p ∧ ∀ z : Box I, p z.val = T i z := by
    by_cases hi : i ∈ u
    · exact ⟨_,(Cost.var i).mono (class_price g i hi).2,fun _ => by simp [T,hi]⟩
    · exact ⟨_,(Cost.const 0).mono bp,fun _ => by simp [T,hi]⟩
  let U := fun a => u.sigma fun i => range (e a i)
  let σ : (Σ _ : I, ℕ) → I := Sigma.fst
  have card (a) : (U a).card = bandDegree e B w a g := by simp [U,card_sigma,u,bandDegree]
  have bound (a) (ha : a ∈ s) : (U a).card ≤ D := by
    rw [card]; exact le_sup (f:=fun a => bandDegree e B w a g) ha
  let A := fun j i z => poly offset (bits h) j (T i z)
  have ad : ∀ j i, Deg T (cost offset h*1*4^j) (A j i) :=
    fun j i => poly_degree (Deg.var i) offset _ _
  have deg (a) : Deg T (0+(U a).card*(cost offset h*1)+4*(cost offset h*1)*layers (U a).card M M)
      (operator offset h (shift g) D T (monomial σ (U a))) := by
    obtain ⟨Q,p,q⟩ := evaluate_joint ad (monomial_form T σ (U a)) M M
    have eq : operator offset h (shift g) D T (monomial σ (U a)) = Q := by
      funext z; change (evaluate A M M (monomial σ (U a)) z).re = Q z
      rw [q,Complex.ofReal_re]
    rwa [eq]
  choose P p eq using fun a => RoundingProfile.lift bp ht (deg a)
  unfold Valid; rw [slice_band hb pos hg]
  refine ⟨P,fun a _ => (p a).mono ?_,fun z => ⟨fun i => plateau_bound (z.property i) _,?_⟩⟩
  · have l : ((U a).card:ℝ)*b ≤ 2*bill u w e a := by
      rw [card,bandDegree,Nat.cast_sum,sum_mul,bill,Finset.mul_sum]
      apply sum_le_sum; intro i hi
      have q : b ≤ 2*w i := (class_price g i hi).1
      linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (e a i))]
    simp only [surcharge,← card,zero_add,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change _ ≤ 9*(cost offset h:ℝ)*(2*bill u w e a + b * layers (U a).card M M)
    have v := Nat.cast_nonneg (α:=ℝ) (cost offset h)
    linarith only [mul_le_mul_of_nonneg_left l v,
      mul_nonneg (mul_nonneg v bp) (Nat.cast_nonneg (layers (U a).card M M)),
      mul_nonneg v (mul_nonneg (Nat.cast_nonneg (U a).card) bp)]
  intro q unit
  have norm (z : Box I) (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) :
      |∑ a ∈ s, (∏ i ∈ U a, y (σ i))*q a| ≤ 2 := by
    simpa only [U,prod_sigma,σ,prod_const,card_range,partVal,u] using unit y hy
  have r := class_estimate s U σ T t (fun a _ => q a) D h (shift g) bound 2 (by norm_num)
    norm (Classical.choose_spec Round.sequence) z
  have val (a) : (∏ i ∈ U a, plateau (bits h) (T (σ i) z)) =
      partVal (band B w g) e a (fun i => plateau (bits h) (z.val i)) := by
    simp only [U,prod_sigma,σ,prod_const,card_range,partVal]
    apply prod_congr rfl; intro i hi; simp [T,hi]
  simp only [val] at r
  simp only [eq,loss]
  exact r.trans_eq (by ring)

private theorem rules (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G h : ℕ) :
    ∃ P : ℕ ⊕ I → K → (I → ℝ) → ℝ, ∀ g ∈ parts I G, Valid s e B w G h g (P g) := by
  have single (g : ℕ ⊕ I) : ∃ P, g ∈ parts I G → Valid s e B w G h g P := by
    by_cases hg : g ∈ parts I G
    · suffices ∃ P, Valid s e B w G h g P by
        obtain ⟨P,p⟩ := this; exact ⟨P,fun _ => p⟩
      cases g with
      | inl g => exact band_rule s e hb pos G h g (mem_range.mp (inl_mem_disjSum.mp hg))
      | inr i =>
        have a := slice_cheap (B:=B) pos G i
        exact cheap_rule s w e h (16*Fintype.card I) (by positivity) _ (mul_nonneg hb.le (decay_pos G).le)
          i _ a.1 a.2
    exact ⟨fun _ _ => 0,fun l => (hg l).elim⟩
  choose P hp using single; exact ⟨P,hp⟩

open Real

def jointConstant : ℝ := 9*29*(WeightedRounding.scale offset:ℝ)*67108895*4

set_option maxHeartbeats 700000 in
/-- The finite-order plateau version, with a common precision and the same
error reserve as in `RoundingProfile.profile_round`. -/
theorem joint_round (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G : ℕ) (hg : cutoffIndex (Fintype.card I) ≤ G)
    (price : ∀ a ∈ s, weight w (e a) ≤ B)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1) :
    let L := jointProfile s e B w G
    ∃ R, Cost w (jointConstant * B * log (2*L)) R ∧ ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
      |value s α e (fun i => plateau (bits (depth L)) (z i)) - R z| ≤ 3/128 := by
  intro L
  let h := depth L
  let r := parts I G
  obtain ⟨P,hP⟩ := rules s e hb pos hn G h
  refine ⟨fun z => ∑ a ∈ s, (∏ g ∈ r, P g a z)*α a,?_,?_⟩
  · have cp : 0 ≤ RoundingProfile.charge h := by unfold RoundingProfile.charge; positivity
    have target : RoundingProfile.charge h * (67108895*B) ≤ jointConstant * B * log (2*L) := by
      have c : (cost offset h:ℝ) ≤ 29*(WeightedRounding.scale offset:ℝ)*((h:ℝ)+1) := by
        exact_mod_cast cost_linear offset h
      have l : 1 ≤ L := joint_one ..
      have b := c.trans (mul_le_mul_of_nonneg_left (depth_log l) (by positivity))
      unfold RoundingProfile.charge jointConstant
      linarith only [mul_le_mul_of_nonneg_right b hb.le]
    apply Cost.mono _ target
    apply cost_sum _ _ (by positivity); intro a ha
    let t := fun g => RoundingProfile.charge h *
      (2*bill (slice B w G g) w e a + surcharge s e B w G h a g)
    have p := cost_prod (w:=w) r (fun g => P g a) t (fun g hg => (hP g hg).1 a ha)
    apply (p.mul (Cost.const (α a))).mono
    have base : ∑ g ∈ r, bill (slice B w G g) w e a ≤ B := by
      apply le_trans _ (price a ha)
      unfold bill slice r
      rw [sum_fiberwise_of_maps_to (assigned (w:=w) (B:=B) G)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (pos i).le
    have q : ∑ g ∈ r, surcharge s e B w G h a g ≤ 67108893*B :=
      total_surcharge s e hb hn G hg a ha
    unfold t
    rw [add_zero,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith only [base,q]) cp
  intro z hz
  have q := total_loss G hn
  have nn (g) (_ : g ∈ r) : 0 ≤ loss I g := by
    cases g with
    | inl g => exact div_nonneg (decay_pos _).le (by norm_num)
    | inr i => unfold loss; positivity
  have res := chain s (parts I G) α (fun g => partVal (slice B w G g) e)
    (fun _ i => plateau (bits h) (z i)) (fun g a => P g a z) (loss I) nn
    (q.trans (by norm_num)) (fun g hg => (hP g hg).2 ⟨z,hz⟩)
    (fun y hy => by rw [split_value s α e pos price G]; exact unit _ (fun i => hy _ i))
  rw [split_value s α e pos price G] at res
  exact res.trans q

/-- Smooth rounding at the minimum joint price. Both bounds apply to the
same polynomial, without a multilinearity restriction on the input. -/
theorem smooth_joint_round (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I)
    (price : ∀ a ∈ s, weight w (e a) ≤ B)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1) :
    let L := jointProfile s e B w (cutoffIndex (Fintype.card I))
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, |t| ≤ 1 → |H t| ≤ 1) ∧
      (∀ t, 1/3 ≤ t → H t = 1) ∧ (∀ t, t ≤ -(1/3) → H t = -1) ∧
      ∃ R, Cost w (jointConstant*B*log (2*L)) R ∧
        Cost w (148*jointConstant*B*log (log (4+(Fintype.card I:ℝ)))) R ∧
        ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
        |value s α e (fun i => H (z i)) - R z| ≤ 1/32 := by
  intro L
  obtain ⟨R,c,q⟩ := joint_round s α e hb pos hn _ le_rfl price unit
  let S := Set.univ.pi fun _ : I => Set.Icc (-1:ℝ) 1
  have compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have cont : Continuous (value s α e) := by unfold value; fun_prop
  obtain ⟨δ,p,near⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) (1/128) (by norm_num)
  obtain ⟨H,a,l,r,u⟩ := smooth_plateau (depth L) p
  refine ⟨H,a,fun t ht => (u t ht).1,l,r,R,c,c.mono ?_,fun z hz => ?_⟩
  · have l₁ : 1 ≤ L := joint_one ..
    have l₂ : L ≤ profile (classDegree s e B w) (cutoffIndex (Fintype.card I)) := min_le_left ..
    have t := (log_le_log (by linarith : 0 < 2*L)
      (mul_le_mul_of_nonneg_left l₂ (by norm_num))).trans
        (profile_loglog _ _ hn (class_bound s e hb pos price))
    have nn : 0 ≤ jointConstant*B := by unfold jointConstant; positivity
    exact (mul_le_mul_of_nonneg_left t nn).trans_eq (by ring)
  have v := near (fun i => H (z i)) (fun i _ => abs_le.mp (u _ (hz i)).1)
    (fun i => plateau (bits (depth L)) (z i)) (fun i _ => abs_le.mp (plateau_bound (hz i) _))
    ((dist_pi_le_iff p.le).mpr (fun i => by rw [Real.dist_eq]; exact (u _ (hz i)).2))
  rw [Real.dist_eq] at v
  exact (abs_sub_le _ _ _).trans ((add_le_add v (q z hz)).trans (by norm_num))

#check jointProfile
#check layers_sqrt
#print axioms layers_sqrt
#check aggregate
#print axioms aggregate
#check joint_round
#print axioms joint_round
#check smooth_joint_round
#print axioms smooth_joint_round
end PartialComposition.JointProfile
