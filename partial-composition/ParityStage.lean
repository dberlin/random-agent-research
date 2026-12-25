module
public import ParityOptimum
public import ParityArithmetic
public import ParityNeutral
public import ParityPadding
import all ParitySignal

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal
open scoped Classical
noncomputable section
variable {N t c e : ℕ} {l : List ℕ}

def dist (N : ℕ) := 4 * groups N / 11 + 1

theorem local_exact (v : Valid N) (room : inputs N l < 2^labels N) :
    ∃ g, readsBit N l g ∧ (active N g).card = price v l := by
  obtain ⟨g,h,le⟩ := local_optimum v l room
  exact ⟨g,h,le.antisymm (local_lower v room h)⟩

theorem local_distance (large : 16 ≤ depth N) (v : Valid N) (room : inputs N l < 2^labels N) :
    dist N ≤ price v l := by
  obtain ⟨g,h,eq⟩ := local_exact v room
  rw [← eq]; exact active_distance large g (readsBit_ne h)

theorem slope (v : Valid N) (room : inputs N (t::l) < 2^labels N) (lt : e < c) :
    base N t l (menu N c e) = amount c e (price v (t::l)) := by
  obtain ⟨g,h,eq⟩ := local_exact v room
  obtain ⟨f,pay,lo,bit⟩ := (total_minima room (P:=menu N c e) (fun _ => ⟨_,rfl⟩)).1
  apply le_antisymm
  · rw [← eq]
    exact base_le (P:=menu N c e) ⟨rfl,(reads_cons g).mp h⟩
  · change base N t l (menu N c e) = amount c e (active N f).card at pay
    rw [pay]
    exact (increasing lt).monotone (local_lower v room ((reads_cons f).mpr ⟨lo,bit⟩))

private theorem singleton_bound {P : Price N} {g : Mask (labels N)} {d : ℕ}
    (p : P g d) (h : readsAll N (t::l) g) :
    delta N t l P + base N t l P ≤ d := by
  obtain ⟨bit,z⟩ := zero_slot h
  have a : priced N t l P g d := ⟨p,(reads_cons g).mp bit⟩
  have b : delta N t l P ≤ d - base N t l P := by
    apply Nat.sInf_le (s:=oddBills N t l P)
    exact ⟨{first N},fun _ => (g,d),by simp,⟨fun _ _ => a,fun s => by simpa using z s⟩,
      by simp [extra]⟩
  exact (Nat.add_le_add_right b _).trans_eq (Nat.sub_add_cancel (base_le a))

theorem leaf_prices (room : inputs N (t::l) < 2^labels N) :
    base N t l (leaf N) = 1 ∧ delta N t l (leaf N) = 0 := by
  obtain ⟨f,h,b,z⟩ := pure_signal room
  have a : readsAll N (t::l) f := by
    intro bit s low
    rw [separate_fields, z, h, b, one_mul, one_mul]
  have bound := singleton_bound (P:=leaf N) (d:=1) (Or.inl rfl) a
  obtain ⟨g,p,_,neg⟩ := (total_minima room (P:=leaf N) (fun _ => ⟨1,Or.inl rfl⟩)).1
  rcases p with eq | ⟨_,free⟩
  · exact ⟨eq,by omega⟩
  · unfold half at neg; rw [free] at neg; norm_num at neg

structure Small (N c e : ℕ) : Prop where
  lt : e < c
  bound : dist N * e ≤ (groups N - 2*dist N) * c

theorem stage (large : 16 ≤ depth N) (v : Valid N) (fit : Fits N (t::l))
    (chain : (t::l).IsChain (fun x y => 2*y+1 ≤ 3*x)) (lt : e < c) :
    let b := delta N t l (menu N c e)
    let a := amount c e (price v (t::l))
    Small N a b ∧ (b = 0 ↔ neutral v t l) ∧ (l = [] → b = 0) := by
  have room := label_room large fit chain
  have eq := slope v room lt
  have iff := delta_iff v room (increasing lt) eq
  refine ⟨?_,iff,?_⟩
  · obtain ⟨g,h,le⟩ := padded_mask large (t::l) fit chain
    have b := singleton_bound (P:=menu N c e) (g:=g) (d:=amount c e (active N g).card) rfl h
    rw [eq] at b
    obtain ⟨_,big,even⟩ := group_bound large
    obtain ⟨x,y⟩ := surcharge big even rfl (local_distance large v room) lt
      (b.trans ((increasing lt).monotone le))
    exact ⟨x,y⟩
  · intro nil
    apply iff.mpr
    subst l
    obtain ⟨g,h,opt⟩ := local_exact v room
    exact empty_neutral v h opt

#check local_exact
#print axioms local_exact
#check leaf_prices
#print axioms leaf_prices
#check stage
#print axioms stage
end
end PartialComposition.Secret.Linear.ParityPrice
