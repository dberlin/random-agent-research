import WireDAG
import WirePacking

noncomputable section
namespace Wire
open ProductPacking Finset Real
open scoped Classical BigOperators
variable {b : ℕ}

def score (A : Finset (Fin b)) (u x : Word b) := lin (part (fun i => bit (u i)) A) x

lemma score_bound (A : Finset (Fin b)) (u : Word b) {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter fun x : Word b => r*b ≤ score A u x).card : ℝ) ≤ (2:ℝ)^b * exp (-(r^2)*b/2) := by
  let w := part (fun i => bit (u i)) A
  have m : mass w ≤ b := by
    unfold w; rw [mass_part]
    have e (a : Bool) : bit a ^ 2 = 1 := by cases a <;> norm_num [bit]
    simp_rw [e]; simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ A)
  have pt (x : Word b) : exp (r^2*b) * ind (r*b ≤ score A u x) ≤ exp (r * lin w x) := by
    unfold ind; split
    · rename_i h; rw [mul_one,exp_le_exp,sq,mul_assoc]; exact mul_le_mul_of_nonneg_left h hr
    rw [mul_zero]; positivity
  have a := expect_le_expect (s:=univ) fun x _ => pt x
  rw [← mul_expect,avg_ind] at a
  have h : (𝔼 x : Word b, exp (r * lin w x)) ≤ exp (r^2 * mass w / 2) := by
    convert lin_exp w r using 2; congr 1; exact Subsingleton.elim _ _
  have t := (a.trans h).trans (exp_le_exp.mpr (show r^2*mass w / 2 ≤ r^2*b/2 by gcongr))
  simp only [Word,Cube,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at t
  rw [mul_comm ((2:ℝ)^b),← div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (exp_pos (r^2*b))
  rw [← Real.exp_add,show r^2*(b:ℝ) + -(r^2)*b/2 = r^2*b/2 by ring]; exact t

lemma mask_bound {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (hk : (k:ℝ) ≤ (1/2-r)*b) :
    ((masks b k).card : ℝ) ≤ (2:ℝ)^b * exp (-((2*r)^2)*b/2) := by
  let f := fun (s : Finset ℕ) (i : Fin b) => decide (i.val ∉ s)
  apply le_trans _ (score_bound univ (fun _ : Fin b => true) (show 0 ≤ 2*r by positivity))
  apply Nat.cast_le.mpr; apply card_le_card_of_injOn f
  · intro s hs
    have hp := mem_filter.mp hs
    have eq (i : Fin b) : part (fun _ => bit true) univ i * bit (f s i) = 1 - 2*ind (i.val ∈ s) := by
      by_cases h : i.val ∈ s <;> norm_num [part,bit,f,ind,h]
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    have maskSum : (∑ i ∈ range b, ind (i ∈ s)) = (( (range b).filter fun i => i ∈ s).card:ℝ) := by
      simp only [ind, ← sum_boole]; congr!
    unfold score lin; simp_rw [eq]; rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,Fin.sum_univ_eq_sum_range (fun i => ind (i ∈ s)),maskSum,filter_mem_eq_inter,
      inter_eq_right.mpr (mem_powerset.mp hp.1)]
    linarith [(Nat.cast_le (α:=ℝ)).mpr hp.2]
  · intro s hs v hv he; ext i; by_cases h : i < b
    · have e := congrFun he ⟨i,h⟩; simp [f] at e; exact e
    · have a := mem_powerset.mp (mem_filter.mp hs).1
      have c := mem_powerset.mp (mem_filter.mp hv).1
      exact iff_of_false (fun hi => h (mem_range.mp (a hi))) (fun hi => h (mem_range.mp (c hi)))

lemma delete_estimate {m k : ℕ} (hm : m ≤ b-1) {r : ℝ} (hr : 0 ≤ r) (hk : (k:ℝ) ≤ (1/2-r)*b)
    (hm' : (m:ℝ) ≤ r^2*b) :
    ((deleted (2^(b-1)) b (2^m) k).card:ℝ) ≤ 2 * (2:ℝ)^(2*b) * exp (-(r^2)*b) := by
  have a := (Nat.cast_le (α:=ℝ)).mpr (deleted_bound (Nat.pow_le_pow_right (by decide : 0 < 2) hm) b k)
  push_cast at a
  have l : (2:ℝ)^m ≤ exp (r^2*b) := by
    apply le_trans _ (exp_le_exp.mpr hm'); rw [← mul_one (m:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  refine a.trans (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (mask_bound hr hk) l (by positivity) (by positivity)) (by positivity)) (by positivity)) ?_)
  rw [two_mul b,pow_add,mul_assoc ((2:ℝ)^b) (exp _),← Real.exp_add]
  rw [show -((2*r)^2)*b/2 + r^2*b = -(r^2)*b by ring]; exact le_of_eq (by ring)

def exceptional (A : Finset (Fin b)) (U : Finset (Word b)) (δ : ℝ) :=
  (primes b).filter fun p => ∃ u ∈ U, δ*b ≤ score A u (bits b p)

lemma exceptional_bound (A : Finset (Fin b)) (U : Finset (Word b)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((exceptional A U δ).card:ℝ) ≤ U.card * ((2:ℝ)^b * exp (-(δ^2)*b/2)) := by
  let S := fun u => univ.filter fun x : Word b => δ*b ≤ score A u x
  have h : (exceptional A U δ).card ≤ (U.biUnion S).card := by
    apply card_le_card_of_injOn (bits b)
    · intro p hp; obtain ⟨u,hu,hs⟩ := (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    · intro p hp q hq; exact bits_inj (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
        (mem_Ico.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
  apply le_trans ((Nat.cast_le (α:=ℝ)).mpr (h.trans card_biUnion_le))
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]; exact sum_le_sum fun u _ => score_bound A u hδ

lemma complete_close (A : Finset (Fin b)) (x w u : Word b) (h : ∀ i ∈ A, w i = u i)
    {δ : ℝ} (hc : dist x w ≤ (1/2-δ)*b) (he : score A u x < δ*b) :
    ∃ a, dist x (complete A w a) ≤ (1/2-δ/2)*b := by
  have e : dist x (complete A w true) + dist x (complete A w false) = 2*dist x w + score A u x := by
    unfold dist score lin; rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _; by_cases hi : i ∈ A
    · simp only [part,complete,hi,↓reduceIte,h i hi]; cases x i <;> cases u i <;> norm_num [ind,bit]
    simp [part,complete,hi]; ring
  by_contra! hn; linarith only [hc,he,e,hn true,hn false]

lemma primes_density (b : ℕ) (hb : 21 ≤ b) :
    (2:ℝ)^b ≤ 6 * b * (primes b).card := by
  let m := b-1
  have e : m+1=b := by unfold m; omega
  have eq : 2^b = 2*2^m := by rw [← e,pow_succ,mul_comm]
  have h := dyadic_density m (by omega)
  have sub : primeBin (2^m) ⊆ primes b := by
    intro p hp; obtain ⟨hi,pr⟩ := mem_filter.mp hp
    obtain ⟨a,c⟩ := mem_Ioc.mp hi
    have u : 2^1 ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    have p2 : 2 < p := lt_of_le_of_lt u a
    have ne : p ≠ 2*2^m := fun h => by
      have := pr.eq_one_or_self_of_dvd 2 (by rw [h]; exact dvd_mul_right _ _)
      omega
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨a.le,by rw [eq]; exact lt_of_le_of_ne c ne⟩,pr⟩
  have a := h.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have h' : 2^b ≤ 6*b*(primes b).card := by rw [eq]; nlinarith
  exact_mod_cast h'

lemma card_primes_le (b : ℕ) : (primes b).card ≤ 2^b :=
  (card_le_card (show primes b ⊆ range (2^b) from fun _ h =>
    mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2)).trans (card_range _).le

def pairs (b : ℕ) := primes b ×ˢ primes b
def encoded (b : ℕ) (p : ℕ × ℕ) := bits (2*b) (p.1*p.2)

lemma pair_count (V : Finset (Word (2*b))) :
    ((pairs b).filter fun z => encoded b z ∈ V).card ≤ 2*V.card := by
  have h : ((pairs b).filter fun z => encoded b z ∈ V).card ≤ ((univ : Finset Bool) ×ˢ V).card := by
    apply card_le_card_of_injOn (fun z => (decide (z.1 ≤ z.2), encoded b z))
    · intro z hz; exact mem_product.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    rintro ⟨p,q⟩ h ⟨r,s⟩ h' he
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp h').1
    simp only [Prod.mk.injEq,decide_eq_decide] at he
    have eq : p*q=r*s := bits_inj (prod_lt hp hq) (prod_lt hr hs) he.2
    have pp : p.Prime := (mem_filter.mp hp).2
    rcases pp.dvd_mul.mp (show p ∣ r*s by rw [← eq]; exact dvd_mul_right _ _) with a|a
    · have e : p = r := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hr).2).mp a
      subst r; rw [Nat.eq_of_mul_eq_mul_left pp.pos eq]
    · have e : p = s := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hs).2).mp a
      subst s; rw [mul_comm r] at eq
      have := Nat.eq_of_mul_eq_mul_left pp.pos eq
      ext <;> simp <;> omega
  simpa using h

def succeeds (δ : ℝ) (F : Word (2*b) → Word b) (z : ℕ × ℕ) :=
  min (dist (bits b z.1) (F (encoded b z))) (dist (bits b z.2) (F (encoded b z))) ≤ (1/2-δ)*b

def prob (b : ℕ) (P : ℕ × ℕ → Prop) : ℝ := ((pairs b).filter P).card / ((primes b).card:ℝ)^2

theorem transfer (δ : ℝ) (F : Word (2*b) → Word b) (A : Finset (Fin b)) (U : Finset (Word b))
    (hc : ∀ x, ∃ u ∈ U, ∀ i ∈ A, F x i = u i)
    (m k : ℕ) (B : ℝ) (hb : 21 ≤ b) (hB : 0 ≤ B)
    (hd : ((deleted (2^(b-1)) b (2^m) k).card:ℝ) ≤ 2 * (2:ℝ)^(2*b) * B)
    (he : ((exceptional A U δ).card:ℝ) ≤ 2^b * B)
    (ha : ∀ a, ((univ.filter (fun x => event b m k (1/2-δ/2) x (complete A (F x) a))).card:ℝ)
      ≤ (2:ℝ)^(2*b)*B) : prob b (succeeds δ F) ≤ 360 * (b:ℝ)^2 * B := by
  let E := exceptional A U δ
  let G := fun a => univ.filter (fun x => event b m k (1/2-δ/2) x (complete A (F x) a))
  let D := (deleted (2^(b-1)) b (2^m) k).image (bits (2*b))
  let V := D ∪ (G true ∪ G false)
  let Z := (pairs b).filter (fun z => encoded b z ∈ V)
  have single {p q : ℕ} (hp : p ∈ primes b) (hq : q ∈ primes b)
      (h : dist (bits b p) (F (bits (2*b) (p*q))) ≤ (1/2-δ)*b) :
      p ∈ E ∨ bits (2*b) (p*q) ∈ V := by
    by_cases e : p ∈ E
    · exact Or.inl e
    right; by_cases cl : clean b m k (p*q)
    · obtain ⟨u,hu,eq⟩ := hc (bits (2*b) (p*q))
      have lt : score A u (bits b p) < δ*b := lt_of_not_ge fun h => e (mem_filter.mpr ⟨hp,u,hu,h⟩)
      obtain ⟨a,ha⟩ := complete_close A _ _ _ eq h lt
      have m' : bits (2*b) (p*q) ∈ G a := mem_filter.mpr ⟨mem_univ _,p,hp,q,hq,cl,rfl,ha⟩
      exact mem_union_right _ (by cases a; exact mem_union_right _ m'; exact mem_union_left _ m')
    · exact mem_union_left _ (mem_image_of_mem _ (show p*q ∈ deleted (2^(b-1)) b (2^m) k by
        unfold clean at cl; exact not_not.mp cl))
  have sub : (pairs b).filter (succeeds δ F) ⊆ (E ×ˢ primes b) ∪ (primes b ×ˢ E) ∪ Z := by
    rintro ⟨p,q⟩ h; obtain ⟨hpq,hs⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    simp only [succeeds,encoded,min_le_iff] at hs
    rcases hs with h|h
    · rcases single hp hq h with e|v
      · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨e,hq⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hpq,v⟩)
    · rw [mul_comm p q] at h
      rcases single hq hp h with e|v
      · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hp,e⟩))
      rw [mul_comm q p] at v; exact mem_union_right _ (mem_filter.mpr ⟨hpq,v⟩)
  have nv : V.card ≤ (deleted (2^(b-1)) b (2^m) k).card + ((G true).card + (G false).card) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_union_le _ _))
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ((pair_count V).trans (Nat.mul_le_mul_left _ nv))))
  rw [card_product,card_product] at bound
  have bn := (Nat.cast_le (α:=ℝ)).mpr bound
  push_cast at bn
  have bp := primes_density b hb
  have pp : 0 < ((primes b).card:ℝ) := by
    by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 6*(b:ℝ) by positivity) h
    exact (not_lt_of_ge (bp.trans this)) (by positivity)
  have p : ((primes b).card:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast card_primes_le b
  have h1 := mul_le_mul he p (Nat.cast_nonneg _) (by positivity)
  have h2 := ha true; have h3 := ha false
  rw [show (2:ℝ)^(2*b) = 2^b * 2^b by rw [two_mul b,pow_add]] at hd h2 h3
  unfold prob; rw [div_le_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bp 2) hB
  change ((E.card:ℝ) * (primes b).card) ≤ _ at h1
  unfold G at bn
  linarith only [bn,h1,h2,h3,hd,h4]

#print axioms transfer
#print axioms delete_estimate
#print axioms exceptional_bound
end Wire
