module
public import FoolProofPeel

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
open Finset Word
variable {n w d : ℕ}

def tape (x : Cube n) : Tape := fun i => if h : i < n then x ⟨i,h⟩ else false

def sampleWord : (n : ℕ) → Cube n → Word
  | 0, _ => empty
  | n+1, x => push (sampleWord n (fun i => x i.castSucc)) (x (Fin.last n))

theorem sample_len (x : Cube n) : len (sampleWord n x) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sampleWord,len,ih]

theorem sample_read (x : Cube n) : readBit (sampleWord n x) = tape x := by
  funext i
  induction n with
  | zero => simp [tape,sampleWord,readBit]
  | succ n ih =>
    rw [sampleWord,readBit,sample_len,ih]
    by_cases h : i = n
    · subst i; simp [tape,Fin.last]
    · simp only [tape,ite_eq_right h]
      split_ifs <;> first | rfl | omega

theorem mean_cube (p : Price) (n : ℕ) : mean p n empty = avg (fun x => p (sampleWord n x)) := by
  induction n generalizing p with
  | zero => simp [sampleWord,mean]
  | succ n ih =>
    let e : Bool × Cube n ≃ Cube (n+1) := Fin.snocEquiv (fun _ => Bool)
    have he (b : Bool) (x : Cube n) : sampleWord (n+1) (e (b,x)) = push (sampleWord n x) b := by
      change sampleWord (n+1) (Fin.snoc (α := fun _ => Bool) x b) = _
      simp [sampleWord]
    have ha : avg (fun x => p (sampleWord (n+1) x)) = avg (fun y => p (sampleWord (n+1) (e y))) := by
      unfold avg
      rw [Equiv.sum_comp e (fun x => p (sampleWord (n+1) x)),Fintype.card_congr e]
    rw [ha,avg_prod,mean_swap]
    simp only [mean,cat,ih,he]
    unfold avg
    rw [Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,add_comm]

theorem prob_cube (n : ℕ) (f : Predicate) : prob n f = avg (val (fun x : Cube n => f (tape x))) := by
  rw [prob,mean_cube]
  simp only [sample_read]
  rfl

theorem count_sum (p : ℕ → Bool) (l : ℕ) : (count p l : ℚ) = ∑ i ∈ range l, bit (p i) := by
  induction l with
  | zero => simp [count]
  | succ l ih => rw [count,Nat.cast_add,ih,sum_range_succ]; cases p l <;> simp [bit]

theorem empirical_cube (n bits : ℕ) (G : ℕ → Tape) (f : Predicate) (hl : localTo n f) :
    empirical bits G f = avg (fun i => val (fun x => f (tape x)) (seedsOn n bits G i)) := by
  have he (i : Fin (2^bits)) : f (tape (seedsOn n bits G i)) = f (G i) :=
    hl _ _ (fun j hj => by simp [tape,seedsOn,hj])
  simp only [empirical,count_sum,avg,val,he,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun i => bit (f (G i)))]

theorem form_neg {g : Test n} (hw : 0 < w) (hg : Form w d g) : Form w (d+1) (fun x => !(g x)) := by
  refine ⟨{g},by rw [card_singleton]; exact hw,by simpa using hg,?_⟩
  funext x; cases e : g x <;> simp [nor,e]

theorem form_nor (m : ℕ) (hm : m ≤ w) (g : ℕ → Test n) (hg : ∀ i, Form w d (g i))
    (f : Test n) (he : ∀ x, f x = true ↔ ∀ i < m, g i x = false) : Form w (d+1) f := by
  refine ⟨(range m).image g,card_image_le.trans (by simpa using hm),?_,?_⟩
  · intro a ha; obtain ⟨i,_,rfl⟩ := mem_image.mp ha; exact hg i
  · funext x; apply Bool.eq_iff_iff.mpr; simp [nor,he]

theorem ac_form {f : Predicate} (n : ℕ) (hw : 0 < w) (h : AC w d f) :
    Form w (2*d) (fun x : Cube n => f (tape x)) := by
  induction d generalizing f with
  | zero =>
    change Literal f at h
    change Tree 1 _
    rcases h with ⟨b,rfl⟩ | ⟨i,b,rfl⟩
    · exact .const ..
    by_cases hi : i < n
    · simp only [tape,dite_eq_left hi]
      exact .query ⟨i,hi⟩ (fun y _ => y == b) (fun _ => .const ..)
    · simp only [tape,dite_eq_right hi]; exact .const ..
  | succ d ih =>
    obtain ⟨pol,m,hm,g,hg,he⟩ := h
    rw [Nat.mul_succ,show 2*d+2 = 2*d+1+1 by omega]
    cases pol
    · apply form_nor m hm (fun i x => !(g i (tape x))) (fun i => form_neg hw (ih (hg i)))
      intro x
      have hh := not_congr (he (tape x))
      simpa using hh
    · have hh : Form w (2*d+1) (fun x : Cube n => !(f (tape x))) := by
        apply form_nor m hm (fun i x => g i (tape x)) (fun i => ih (hg i))
        intro x
        simpa using not_congr (he (tape x))
      simpa using form_neg hw hh

#print axioms ac_form
#print axioms prob_cube
#print axioms empirical_cube
end Oracle.PH.Fool
