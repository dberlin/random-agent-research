module
public import QErrors
@[expose] public section
namespace MissingWord.Quantum
open MissingWord.Xor Finset Filter Function Matrix
open scoped Classical
noncomputable section
namespace Block
variable {n K L R : ℕ}

theorem parameters {s : ℝ} (h : s<1) : ∃ K R L : ℕ,0<K ∧ s ≤ 1-L*epsilon K R-(1/2:ℝ)^L := by
  let δ := (1-s)/3
  have p : 0<δ := by unfold δ; linarith
  obtain ⟨L,l⟩ := exists_pow_lt_of_lt_one p (by norm_num : (1/2:ℝ)<1)
  obtain ⟨K,k⟩ := exists_nat_gt ((L+1:ℝ)/δ)
  have k0 : (0:ℝ)<K := lt_trans (by positivity) k
  obtain ⟨R,r⟩ := exists_pow_lt_of_lt_one (by positivity : 0<δ/(L+1:ℝ))
    (show 1-1/(72*(K:ℝ))<1 by linarith [show (0:ℝ)<1/(72*K) by positivity])
  refine ⟨K,R,L,by exact_mod_cast k0,?_⟩
  have a : (L:ℝ)*(1/(2*(K:ℝ))) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ p).mp k]
  have b := mul_le_mul_of_nonneg_left r.le (Nat.cast_nonneg (α:=ℝ) L)
  have c : (L:ℝ)*(δ/(L+1:ℝ)) ≤ δ := by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  unfold epsilon; linarith [show 3*δ=1-s by unfold δ; ring]

def constant (K R L : ℕ) : ℝ := 1+L*(2+R*(7+3*((stride K:ℝ)+10)))

theorem budget (p : 0<K) (l : 4*K ≤ 2^n) (h : 10≤n) (g : (n:ℝ)^6≤2^n) (R L : ℕ) :
    (qubits n (stride K) (depth n K) R L:ℝ) ≤ constant K R L*Real.sqrt (2^n) := by
  let a := stride K
  let j := depth n K
  obtain ⟨u,_,jn⟩ := depth_bounds p l
  have jn' : j≤n := jn
  let t := Real.sqrt ((2:ℝ)^n)
  have q : (3:ℝ)^j ≤ t := by
    rw [show t=Real.sqrt ((2:ℝ)^n) from rfl,Real.le_sqrt (by positivity) (by positivity),← pow_mul,mul_comm j,pow_mul]
    have e : 9^j ≤ (2:ℕ)^n := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<4*K)) u
    norm_num; exact_mod_cast e
  have seed : seedBits n j ≤ 4*n^3 := calc
    _ ≤ (2*n)*(2*n)*n := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) jn'
    _ = _ := by ring
  have t0 : 0≤t := Real.sqrt_nonneg _
  have t1 : (n:ℝ)^3 ≤ t := by
    unfold t; rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul]; exact g
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have nt : (n:ℝ) ≤ t := le_trans (by simpa using pow_le_pow_right₀ np (show 1≤3 by decide)) t1
  have s : (seedBits n j:ℝ) ≤ 4*t := by
    have r : (seedBits n j:ℝ) ≤ 4*(n:ℝ)^3 := by exact_mod_cast seed
    linarith
  have w : (work n a j:ℝ) ≤ 3*((a:ℝ)+10)*t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 3*(a+10:ℝ)))
    exact_mod_cast work_bound n a j
  have z : (trialCost n a j:ℝ) + (n+1:ℝ) ≤ (7+3*((a:ℝ)+10))*t := by
    unfold trialCost; push_cast; linarith
  change (qubits n a j R L:ℝ) ≤ constant K R L*t
  unfold qubits proposalCost reportBits constant; push_cast
  change _ ≤ (1+L*(2+R*(7+3*((a:ℝ)+10))))*t
  linarith [mul_le_mul_of_nonneg_left (show (n+1:ℝ)≤2*t by linarith) (Nat.cast_nonneg (α:=ℝ) L),
    mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ L*(R:ℝ))]

def blank : Prior (reg Unit) (reg Unit) where
  index := Unit
  finite := inferInstance
  state _ := vacuum
  norm := by simp [squares,vacuum]

theorem blank_answer {X Z : Type} (P : Prob X Z (reg Unit) (reg Unit)) (z : Z) (x y : X) :
    answer P blank z x y = P x y vacuum z := by
  change ∑ _ : Unit,P x y vacuum z = _
  simp

theorem guess_mass (x y : Instance n) :
    (∑ _z ∈ valid x y,(Fintype.card (Label n):ℝ)⁻¹) =
      1-avg (fun z : Label n => if z ∉ valid x y then (1:ℝ) else 0) := by
  rw [← avg.const (X:=Label n) 1,← avg.sub]
  unfold avg; rw [Finset.mul_sum]
  conv_lhs => rw [← univ_inter (valid x y),← sum_ite_mem]
  apply sum_congr rfl; intro z _; by_cases e : z ∈ valid x y <;> simp [e]

theorem tight (n : ℕ) : ∃ x y : Instance n, avg (fun z : Label n => if z ∉ valid x y then (1:ℝ) else 0) = 1/2 := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=Fin (2^n)) (β:=Label n)
    (by simp [Label,Wire,pow_succ])
  let y : Instance n := fun _ _ => false
  refine ⟨e,y,?_⟩; rw [← counting e y]; congr 1; funext z
  by_cases h : z ∈ valid e y
  · simp [h,(correct_iff ..).mp h]
  · have q : (rows e y z).Nonempty := nonempty_iff_ne_empty.mpr (mt (correct_iff ..).mpr h)
    obtain ⟨i,p⟩ := q
    have a (k : Wire n) : k ∈ rows e y z ↔ z=e (index n k) := by
      have b : plus e y (index n k) = e (index n k) := by funext r; simp [plus,y]
      simp only [rows,hits,mem_filter,mem_univ,true_and,match_iff,b]
    have r : rows e y z={i} := by
      ext k; rw [a,(a i).mp p,mem_singleton,e.injective.eq_iff,(index n).injective.eq_iff]; exact eq_comm
    simp [r,h]
end Block
open Block

/-- The only initial state has one basis vector per party. All shared
proposals, fingerprint seeds, index registers and reports are charged. -/
theorem unassisted_upper {s : ℝ} (hu : s<1) :
    ∃ C : ℝ,0<C ∧ ∃ n₀ : ℕ,∀ n≥n₀,∃ c : ℕ,∃ P : Prob (Rows (2^n) (n+1)) (Word (n+1)) (reg Unit) (reg Unit),
      Runs _ _ _ _ c P ∧ (∀ x y,s ≤ ∑ z ∈ valid x y,answer P blank z x y) ∧ c ≤ C*Real.sqrt (2^n) := by
  obtain ⟨K,R,L,p,r⟩ := parameters hu
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 6 (by norm_num : (1:ℝ)<2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨N,b⟩ := eventually_atTop.mp t
  refine ⟨constant K R L,by unfold constant; positivity,max N (max (4*K) 10),fun n hn => ?_⟩
  have l : 4*K≤2^n := le_trans (by omega) (Nat.lt_two_pow_self (n:=n)).le
  have g : (n:ℝ)^6 ≤ 2^n := ((div_lt_one (by positivity : (0:ℝ)<2^n)).mp (b n (by omega))).le
  obtain ⟨P,q,e⟩ := protocol n (stride K) (depth n K) R L
  refine ⟨_,P,q,fun x y => ?_,budget p l (by omega) g R L⟩
  simp only [blank_answer,e]; exact r.trans (success x y p l R L)

/-- Uniform guessing needs no communication. Its worst-case success is
exactly one half, witnessed by a table with no repeated xor row. -/
theorem uniform_guess (n : ℕ) :
    ∃ P : Prob (Rows (2^n) (n+1)) (Word (n+1)) (reg Unit) (reg Unit),Runs _ _ _ _ 0 P ∧
    (∀ z x y,answer P blank z x y = (Fintype.card (Word (n+1)):ℝ)⁻¹) ∧
    (∀ x y,1/2 ≤ ∑ z ∈ valid x y,answer P blank z x y) ∧
    ∃ x y,∑ z ∈ valid x y,answer P blank z x y = 1/2 := by
  let G : Amp (Label n) Unit := Matrix.of fun _ _ => (scale (Label n):ℂ)
  have b : Isometry G := by
    apply iso_of_columns; intro i j
    simp [G]; rw [← Complex.ofReal_mul,← sq,scale_sq,Complex.ofReal_inv,Complex.ofReal_natCast]
    simp
  obtain ⟨P,q,h⟩ := ((Reach.start (Instance n)).left (fun _ => G) (fun _ => b)).measure (fun _ => some)
  have eq (z : Label n) (x y : Instance n) : answer P blank z x y = (Fintype.card (Label n):ℝ)⁻¹ := by
    rw [blank_answer,h]; simp [readout,vacuum,G,Complex.normSq_apply,← sq,scale_sq]
  refine ⟨P,q,eq,fun x y => ?_,?_⟩
  · simp only [eq,guess_mass]; linarith [probability_half x y]
  · obtain ⟨x,y,e⟩ := tight n; refine ⟨x,y,?_⟩; simp only [eq,guess_mass,e]; norm_num

theorem quantum_theta {s : ℝ} (l : 1/2<s) (u : s<1) :
    ∃ b C : ℝ,0<b ∧ 0<C ∧ ∃ n₀ : ℕ,∀ n≥n₀,
      (∀ (U V : Register) (ψ : Prior U V) (c : ℕ)
        (P : Prob (Rows (2^n) (n+1)) (Word (n+1)) U V),Runs _ _ U V c P →
        (∀ x y,s ≤ ∑ z ∈ valid x y,answer P ψ z x y) → b*Real.sqrt (2^n) ≤ c) ∧
      (∃ c : ℕ,∃ P : Prob (Rows (2^n) (n+1)) (Word (n+1)) (reg Unit) (reg Unit),
        Runs _ _ _ _ c P ∧ (∀ x y,s ≤ ∑ z ∈ valid x y,answer P blank z x y) ∧ c ≤ C*Real.sqrt (2^n)) := by
  obtain ⟨b,p,N,h⟩ := entangled_lower l u.le
  obtain ⟨C,q,M,g⟩ := unassisted_upper u
  exact ⟨b,C,p,q,max N M,fun n hn => ⟨h n (by omega),g n (by omega)⟩⟩

#print axioms quantum_theta
#print axioms Block.budget
#print axioms unassisted_upper
#print axioms uniform_guess
end
end MissingWord.Quantum
