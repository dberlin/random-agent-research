module

public import AngularFamilyShortRaw
public import AngularFamilyValueBatch

/-! The two contributions to radial row a have k−j = a or k−j = a−1.
Retain their descending order exactly, skipping the inactive traversal
and stopping once even k+1 is too small. A single table shares the two
parity streams between all spatial powers, radial rows and channels. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
open Dot Dot.Acc

def memo {α : Type} (n : ℕ) (f : ℕ → α) : ℕ → α :=
  let values := ((List.range n).map f).toArray
  fun i => match values[i]? with
    | some v => v
    | none => f i

private lemma memo_eq {α : Type} (n : ℕ) (f : ℕ → α) : memo n f = f := by
  funext i
  by_cases h : i < n <;> simp [memo,List.getElem?_map,h]

/-- Only m ≤ 31, j ≤ m and spatial indices below 176 are cached. The
stream still agrees everywhere with the exact recurrence interface. -/
def fastSamples (bits : ℕ) : Samples :=
  let s := JetBatch.samples bits 0 176
  { s with M := memo 32 fun m => memo (m+1) fun j => memo 176 (s.M m j) }

theorem fastSamples_eq (bits : ℕ) : fastSamples bits = Moments.samples bits := by
  simp only [fastSamples,memo_eq,JetBatch.samples_eq]

theorem fastSamples_valid {bits : ℕ} (hb : bits ≤ 2304) (i : ℕ) : (fastSamples bits).Valid bits i := by
  rw [fastSamples_eq]
  exact Moments.valid hb i

def sparse (a : ℕ) (step : ℕ → ℕ → Acc → Acc) : ℕ → Acc → Acc
  | 0, u => u
  | k+1, u =>
    if a ≤ k+1 then
      let v := if a = 0 then u else step k (k+1-a) u
      let w := if a ≤ k then step k (k-a) v else v
      sparse a step k w
    else u

private lemma trim (f : ℕ → Acc → Acc) {m n : ℕ} (h : m ≤ n)
    (hf : ∀ i, m ≤ i → i < n → ∀ u, f i u = u) (u : Acc) : foldRows f n u = foldRows f m u := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [foldRows,hf n hn (by omega),ih (fun i hi hi' => hf i hi (by omega))]

private lemma idle (f : ℕ → Acc → Acc) (n : ℕ) (h : ∀ i, i < n → ∀ u, f i u = u) (u : Acc) :
    foldRows f n u = u := trim f (Nat.zero_le n) (fun i _ => h i) u

variable {a : ℕ} {step : ℕ → ℕ → Acc → Acc}

private def Active (a : ℕ) (step : ℕ → ℕ → Acc → Acc) :=
  ∀ k j, a ≠ k-j → a ≠ k-j+1 → ∀ u, step k j u = u

private lemma inner (hs : Active a step) (k : ℕ) (hk : a ≤ k+1) (u : Acc) :
    foldRows (step k) (k+1) u =
      let v := if a = 0 then u else step k (k+1-a) u
      if a ≤ k then step k (k-a) v else v := by
  dsimp only
  by_cases ha : a = 0
  · subst a
    rw [ite_eq_left rfl,ite_eq_left (Nat.zero_le _),Nat.sub_zero,foldRows]
    exact idle _ _ (fun j hj => hs k j (by omega) (by omega)) _
  rw [ite_eq_right ha,trim (step k) (show k+1-a+1 ≤ k+1 by omega)
    (fun j hj hj' => hs k j (by omega) (by omega)),foldRows]
  by_cases h : a ≤ k
  · rw [ite_eq_left h,show k+1-a = k-a+1 by omega,foldRows]
    exact idle _ _ (fun j hj => hs k j (by omega) (by omega)) _
  rw [ite_eq_right h,show k+1-a = 0 by omega,foldRows]

private lemma sparse_eq (hs : Active a step) (n : ℕ) (u : Acc) :
    sparse a step n u = foldRows (fun k => foldRows (step k) (k+1)) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [sparse]
    split
    · next hk => rw [foldRows,inner hs k hk,ih]
    · next hk =>
      symm
      exact idle _ _ (fun l hl v => idle _ _ (fun j hj => hs l j (by omega) (by omega)) v) u

def fastDRow (s : Samples) (bits a i : ℕ) : Acc :=
  if a < 32 ∧ i < 177 then sparse a (dStep s a i) 31 (start s bits a i) else empty

def fastERow (s : Samples) (a i : ℕ) : Acc :=
  if a < 32 ∧ i < 177 then sparse a (eStep s a i) 31 empty else empty

theorem fastDRow_eq (s : Samples) (bits a i : ℕ) : fastDRow s bits a i = rawDRow s bits a i := by
  have hs : Active a (dStep s a i) := by
    intro k j h h' u
    simp only [dStep,ite_eq_right h,ite_eq_right h']
  rw [fastDRow,rawDRow,sparse_eq hs]

theorem fastERow_eq (s : Samples) (a i : ℕ) : fastERow s a i = rawERow s a i := by
  have hs : Active a (eStep s a i) := by
    intro k j h h' u
    simp only [eStep,ite_eq_right h,ite_eq_right h']
  rw [fastERow,rawERow,sparse_eq hs]

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Short
