module

public import PromisePriceCorrection

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset Spectral BinExtraction ProductLaw Weighted ParityReset
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {D j q r t : ℕ}

def topBin (D : ℕ) := Nat.log 2 D + 1

def rate (q : ℕ) := 8*q^3*charge

def extra (q D : ℕ) (w : I → ℕ) (j : ℕ) :=
  charge * (q^2 * 2^j * (topBin D-j) + ∑ i : Band D w j, w i.val)

structure Safe (g : ∀ i, Promise (Cube (J i))) (D t : ℕ) (K : Kernel J) : Prop where
  floor : ∀ p, Deg (blocks J).coord D p → (∀ x, |p x| ≤ 2) → ∀ z a b,
    (∀ x, complete g x z → a ≤ sgn b * p x) → a - toll t ≤ sgn b * act K p z

lemma Safe.cap {K : Kernel J} (h : Safe g D t K) {p : Blocks J → ℝ} {a : ℝ}
    (d : Deg (blocks J).coord D p) (b : ∀ x, |p x| ≤ a) (le : a ≤ 2) (z : Cube I) :
    |act K p z| ≤ a+toll t := by
  have l := h.floor p d (fun x => (b x).trans le) z (-a) true
    (fun x _ => by simpa [sgn] using (abs_le.mp (b x)).1)
  have u := h.floor p d (fun x => (b x).trans le) z (-a) false
    (fun x _ => by simpa [sgn] using neg_le_neg (abs_le.mp (b x)).2)
  norm_num [sgn] at l u
  rw [abs_le]; constructor <;> linarith

lemma safe_avg (P : System g r) {K : Kernel J}
    (close : ∀ p, Deg (blocks J).coord D p → (∀ x, |p x| ≤ 2) → ∀ z,
      |avg P p z - act K p z| ≤ toll t) : Safe g D t K := by
  constructor
  intro p d c z a b hit
  have lo := avg_floor P p z a (sgn b) hit
  have err := abs_le.mp (close p d c z)
  cases b <;> norm_num [sgn] at lo ⊢ <;> linarith only [lo,err]

def Efficient (q D j : ℕ) (w : I → ℕ) (K : Kernel (Group J D w j)) :=
  ∀ d, d ≤ D → ∀ p, Deg (blocks (Group J D w j)).coord d p →
  ∃ k, Budget w bit k (fun z => act K p (restrictSigns z)) ∧
    q^2*k ≤ rate q*d + extra q D w j

lemma exact_local (both : ∀ i, Unbounded.Nonconstant (g i))
    (small : ∀ i : Band D (actual g) j, actual g i.val ≤ 8*q*charge) :
    ∃ K : Kernel (Group J D (actual g) j), Safe (localInner g D j) D (topBin D-j) K ∧
      Efficient q D j (actual g) K := by
  choose a ha using (show ∀ i b, ∃ y, g i y = some b from both)
  let u (z : Cube (Band D (actual g) j)) : Blocks (Group J D (actual g) j) := fun i => a i.val (z i)
  let K : Kernel (Group J D (actual g) j) := fun z x => if u z = x then 1 else 0
  have eval (p : Blocks (Group J D (actual g) j) → ℝ) (z) : act K p z = p (u z) := by
    simp [act,K]
  refine ⟨K,⟨?_⟩,?_⟩
  · intro p _ _ z c b l
    rw [eval]
    exact (sub_le_self _ (by unfold toll; positivity)).trans (l _ (fun i => ha _ _))
  intro d _ p h
  simp_rw [eval]
  have m := budget_subst (w:=actual g) (k:=8*q*charge) h (fun z => u (restrictSigns z)) (by
    intro i
    exact unary i.1.val (small i.1) (fun b => bit i.2 (a i.1.val b)))
  refine ⟨_,m,?_⟩
  refine le_trans ?_ (Nat.le_add_right _ _)
  unfold rate
  exact le_of_eq (by ring)

lemma upper_local (both : ∀ i, Unbounded.Nonconstant (g i)) (q D : ℕ) :
    ∃ K : Kernel (Group J D (actual g) (topBin D)),
      Safe (localInner g D (topBin D)) D (topBin D-topBin D) K ∧
      Efficient q D (topBin D) (actual g) K := by
  let P := samples (j:=topBin D) g D (Nat.succ_pos _) (fun i => Unbounded.bdeg_pos (both i))
  let K : Kernel (Group J D (actual g) (topBin D)) := fun z x => column P 0 x z
  have eval (p : Blocks (Group J D (actual g) (topBin D)) → ℝ) : act K p = slice P 0 p :=
    funext fun z => (slice_expand P 0 p z).symm
  refine ⟨K,safe_avg P ?_,?_⟩
  · intro p h c z
    rw [eval,Nat.sub_self]
    have e := deviation P (n:=2^topBin D) (by positivity) le_rfl p h c z
    have hz : D / 2^topBin D = 0 := depth_bound le_rfl
    rwa [hz] at e
  intro d _ p _
  rw [eval]
  have b := budget_subst (w:=actual g) (k:=univ.sup (actual g)) (slice_degree P 0 p)
    (restrictSigns (D:=D) (w:=actual g) (j:=topBin D))
    (fun i => (Budget.var i.val).mono (le_sup (f:=actual g) (mem_univ i.val)))
  exact ⟨_,b,by simp⟩

lemma regular_local (both : ∀ i, Unbounded.Nonconstant (g i)) (hq : 0 < q)
    (hj : 0 < j) (v : 4*q ≤ 2^j) (used : depth D j ≠ 0) :
    ∃ K : Kernel (Group J D (actual g) j), Safe (localInner g D j) D (topBin D-j) K ∧
      Efficient q D j (actual g) K := by
  let n := 2^j/(4*q)
  have hn : 0 < n := Nat.div_pos v (by positivity)
  have vn : 2^j ≤ 8*q*n := by
    have l : 2^j < 4*q*(n+1) := Nat.lt_mul_div_succ _ (by positivity)
    nlinarith [Nat.mul_le_mul_left (4*q) hn]
  let P := samples g D hj (fun i => Unbounded.bdeg_pos (both i))
  have fit : 16384*(4*q)*n ≤ 16384*2^j := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  obtain ⟨K,b,h⟩ := corrected P hn hq (topBin D-j) fit
  let w := actual g
  let u : Band D w j → ℕ := fun i => w i.val
  have le (i : Band D w j) : 2^j ≤ u i := by
    have a := tariff hj i.property (show 0 < w i.val from Unbounded.bdeg_pos (both i.val))
    change 2^j ≤ w i.val
    norm_num at a
    omega
  have total : 2^j * Fintype.card (Band D w j) ≤ ∑ i : Band D w j, w i.val := by
    simpa only [sum_const,card_univ,smul_eq_mul,mul_comm] using
      sum_le_sum (s:=univ) (fun i _ => le i)
  refine ⟨K,safe_avg P (fun p _ => b p),?_⟩
  intro d _ p hp
  let B := rate q*d + extra q D w j
  have support (S : Finset (Band D w j)) (nz : walshCoeff (act K p) S ≠ 0) :
      q^2 * (∑ i ∈ S, u i) ≤ B := by
    have e : ∑ i ∈ S, u i ≤ S.card * (2^j * charge) := by
      simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=S) (fun i _ =>
        show u i ≤ 2^j * charge from wire_cap i.property used)
    apply (Nat.mul_le_mul_left _ e).trans
    rcases h d p hp S nz with a|a|a
    · refine le_trans ?_ (Nat.le_add_left _ _)
      unfold extra
      rw [Nat.mul_add]
      refine le_trans ?_ (Nat.le_add_right _ _)
      exact (Nat.mul_le_mul_left (q^2) (Nat.mul_le_mul_right (2^j*charge) a)).trans_eq (by ring)
    · refine le_trans ?_ (Nat.le_add_left _ _)
      unfold extra
      rw [Nat.mul_add]
      refine le_trans ?_ (Nat.le_add_left _ _)
      calc
        _ = charge * (2^j*(q^2*S.card)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ a).trans total)
    · refine le_trans ?_ (Nat.le_add_right _ _)
      calc
        _ ≤ q^2 * (S.card * (8*q*n * charge)) := by gcongr
        _ = rate q * (n*S.card) := by unfold rate; ring
        _ ≤ _ := Nat.mul_le_mul_left _ a
  have localBound : Budget u bit (B/q^2) (act K p) := by
    apply budget_iff.mpr
    intro S big
    by_contra nz
    have a : ∑ i ∈ S, u i ≤ B/q^2 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [Nat.mul_comm]; exact support S nz)
    apply big.not_ge
    change (∑ i ∈ S, (u i:ℝ)) ≤ ((B/q^2:ℕ):ℝ)
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr a
  exact ⟨_,copy_budget (w:=w) (fun i : Band D w j => i.val) (fun _ => rfl) localBound,
    Nat.mul_div_le ..⟩

lemma local_transfer (both : ∀ i, Unbounded.Nonconstant (g i)) (hq : 0 < q) (dp : 0 < D)
    (hj : j ≤ topBin D) :
    ∃ K : Kernel (Group J D (actual g) j), Safe (localInner g D j) D (topBin D-j) K ∧
      Efficient q D j (actual g) K := by
  rcases hj.eq_or_lt with rfl|lt
  · exact upper_local both q D
  have used : depth D j ≠ 0 := (Nat.div_pos
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ lt)).trans
      (Nat.pow_log_le_self 2 dp.ne')) (by positivity)).ne'
  by_cases h : 4*q ≤ 2^j
  · exact regular_local both hq (Nat.pos_of_ne_zero (by intro e; rw [e,pow_zero] at h; omega)) h used
  exact exact_local both (fun i => (wire_cap i.property used).trans (Nat.mul_le_mul_right _ (by omega)))

end PartialComposition.PriceDensity
