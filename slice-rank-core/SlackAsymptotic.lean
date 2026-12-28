module

public import SlackOriginalRows
public import SlackEndSharp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackOriginal
open Classical Finset FullPair Joint.TwoList Rectangular
open SlackExample (allowed co)

/-- Reserve two slots (repair and indicator), then cap the square budget by
one tenth of the cutoff. The square-root comparisons hold even at e = 3. -/
theorem parameters (q e : ℕ) (hq : 100 ≤ q) (he : 3 ≤ e) :
    let t := q / 10
    let k := Nat.sqrt (min (e-2) t)
    1 ≤ k ∧ k+2 ≤ t ∧ 5*t+k+k*k+2 < q ∧ k*k+2 ≤ e ∧
      k*k ≤ min e q ∧ Nat.sqrt (1 + min e q) + 1 ≤ 10*k ∧
      ∀ s : ℕ, s*q^3*(Nat.sqrt (1 + min e q) + 1) ≤ 80000 * (s*t^2*(1+t*k)) := by
  intro t k
  let n := min (e-2) t
  have ht : 10 ≤ t := by unfold t; omega
  have scale : q ≤ 20*t := by unfold t; omega
  have cap : 10*t ≤ q := by unfold t; omega
  have hk : 0 < k := Nat.sqrt_pos.mpr (by unfold n; omega : 0 < n)
  have lo : k*k ≤ n := Nat.sqrt_le n
  have hi : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have a := lo.trans (min_le_right (e-2) t)
  have b := lo.trans (min_le_left (e-2) t)
  have room : k+2 ≤ t := by nlinarith
  have big : 1 + min e q ≤ 20*n := by unfold n; omega
  have root : Nat.sqrt (1 + min e q) + 1 ≤ 10*k := by
    have step := Nat.mul_le_mul (show k+1 ≤ 2*k by omega) (show k+1 ≤ 2*k by omega)
    nlinarith [Nat.sqrt_le (1 + min e q)]
  refine ⟨hk,room,by omega,by omega,by omega,root,?_⟩
  intro s
  calc
    _ ≤ s*(20*t)^3*(10*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 3)) root
    _ = 80000 * (s*t^2*(t*k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

/-- One marker assignment works in every field. The exact count includes the
zero letter in every primary fibre, not just the batch positions. -/
theorem sharp (J : Type) [Fintype J] (q e : ℕ) (hq : 100 ≤ q) (he : 3 ≤ e) :
    let t := q / 10
    let k := Nat.sqrt (min (e-2) t)
    let N := Fintype.card J*t^2*(1+t*k)
    ∃ M : Markers t k, Slack.fourScale (Fintype.card J) q e ≤ 80000 * N ∧
      ∀ (F : Type) [Field F],
        (∀ j : J, ∀ b, rank (allowed b) (data F M j) = 5*t+k) ∧
        (∀ S : ∀ i, Finset (Grid J t k i), Good M F q e S →
          positions J univ ⊆ S out ∧ N ≤ (S out).card) ∧
        (∀ W : Submodule F (Index J t k → F), Contains M q e W → N ≤ Module.finrank F W) := by
  intro t k N
  obtain ⟨_,room,len,slack,_,_,bound⟩ := parameters q e hq he
  obtain ⟨M,all⟩ := original J room
  refine ⟨M,bound _,fun F _ => ?_⟩
  obtain ⟨ranks,boxes,spaces⟩ := all F
  refine ⟨ranks,fun S keep => ⟨positions_forced M univ ?_ S keep,
    boxes q e (by omega) (by omega) S keep⟩,spaces q e len slack⟩
  intro z _
  unfold charge; split <;> omega

variable {J F : Type} [Field F] [Fintype J] {t k q e : ℕ}

/-- Specialize the general fixed-generator capture test to the printed rows. -/
theorem contains_of_captures {M : Markers t k} {W : Submodule F (Index J t k → F)}
    (h : Slack.Captures (data F M) out q e W) : Contains M q e W := by
  intro j K _ c g u a b len near legal cuts dg du db eq obstruction
  let f (i : K) (B : Finset Axis) := if B = (c i).fixed then g i else u i
  refine h j _ (allowed true) K (fun i => (c i).pat) f a b len near
    ⟨_,legal,?_⟩ (fun i => (cuts i).1) ?_ ?_ ?_ ?_
  · have er : co.rest = @Finset.erase Axis (fun _ _ => Classical.propDecidable _) univ out := by
      ext i; rw [SlackExample.rest_iff]; simp [co,single]
    ext B; simp only [Cut.pat,mem_insert,mem_singleton,er]; rfl
  · intro i B mem
    simp only [Cut.pat,mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl
    · simpa only [f,ite_true] using dg i
    · rw [show f i (c i).rest = u i from ite_eq_right (c i).diff.symm]
      exact du i
  · intro x y agree
    exact db x y fun i hi => agree i fun eio =>
      (SlackExample.rest_iff _ _).mp hi (by simp [co,single,eio])
  · intro x
    rw [eq]
    simp [eval,Cut.pat,f,Cut.diff,Ne.symm (Cut.diff _)]
  · rintro ⟨v,hv,same,rep⟩
    apply obstruction
    refine ⟨fun i => v i (c i).rest,fun i => hv i _ (by simp [Cut.pat]),?_⟩
    intro x
    rw [rep]
    refine sum_congr rfl fun i _ => ?_
    have fix := same i (c i).fixed (by simp [Cut.pat]) (cuts i).2
    simp [Cut.pat,Cut.diff,fix,f]

/-- Theorem 25 for all slack values, with the minimum example below three
and the common-baseline interpolation example otherwise. -/
theorem four_lower (F J : Type) [Field F] [Fintype J] (q e : ℕ) (hq : 100 ≤ q) :
    Slack.FourLower F J q e := by
  rcases lt_or_ge e 3 with he | he
  · obtain ⟨t,p,_,boxes,spaces⟩ := MonomialCover.Example.bounded_slack F J q e (by omega) he
    refine ⟨Option (Fin 3),inferInstance,inferInstance,MonomialCover.Example.Alphabet J 3 t p,
      inferInstance,none,MonomialCover.Example.data F (le_refl 3) t p,by simp,?_,?_⟩
    · exact fun S h => boxes S fun j => (h j _ MonomialCover.available).1
    · intro W h
      apply spaces W
      rintro j l P a b U len near ok ⟨f,dep,rep⟩ hb eq miss
      refine h j _ MonomialCover.available (Fin l) P f a b (by simpa using len) (by simpa using near)
        (MonomialCover.singleton none (some 0) (by decide)) ok dep hb ?_ ?_
      · intro x; rw [eq,rep]; rfl
      · rintro ⟨u,hu,_,total⟩
        exact miss ⟨u,hu,total⟩
  · obtain ⟨M,bound,all⟩ := sharp J q e hq he
    obtain ⟨_,boxes,spaces⟩ := all F
    refine ⟨Axis,inferInstance,inferInstance,Grid J _ _,inferInstance,out,data F M,
      by simp [Axis],?_,?_⟩
    · intro S h
      exact bound.trans (Nat.mul_le_mul_left _ (boxes S fun j => h j _ (allowed false)).2)
    · intro W h
      exact bound.trans (Nat.mul_le_mul_left _ (spaces W (contains_of_captures h)))

#check parameters
#print axioms parameters
#check sharp
#print axioms sharp
#check contains_of_captures
#print axioms contains_of_captures
#check four_lower
#print axioms four_lower
end SliceCore.Block.SlackOriginal
