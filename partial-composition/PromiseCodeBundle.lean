module

public import PromiseCodeOrbit
public import GapFace
public import SingletonMarkov

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Majority
open scoped Classical
namespace Inner

variable {m k H N D : ℕ} {η : ℝ}

abbrev Slot (m H N : ℕ) := Cube (Fin m) × Fin N × Fin H
abbrev Strip (m H N : ℕ) := Cube (Slot m H N)

def mean (z : Cube (Fin m)) := (∑ i, bit i z)/(m:ℝ)

def fill (z : Cube (Fin m)) (s : Finset (Fin H)) (u : Cube (Fin N)) : Strip m H N :=
  fun ⟨x,j,l⟩ => if x=z ∧ l ∉ s then !u j else false

def mark (z : Cube (Fin m)) (j : Fin N) (s : Finset (Fin H)) : Strip m H N :=
  fill z s (Interpolate.singleFlip j)

def blank : Strip m H N := fun _ => false

lemma clear (z : Cube (Fin m)) (s : Finset (Fin H)) :
    fill z s (fun _ : Fin N => true) = blank := by
  funext p
  simp [fill,blank]

lemma erase (z : Cube (Fin m)) (j : Fin N) : mark z j (univ : Finset (Fin H)) = blank := by
  funext p
  simp [mark,fill,blank]

def readout (v : Strip m H N) :=
  (∑ x, mean x * ∑ j, ∑ l, ((1+bit (x,j,l) v)/2))/(H:ℝ)

lemma affine : Deg (bit (I:=Slot m H N)) 1 readout := by
  apply Deg.div
  apply Deg.sum univ (fun x v => mean x * ∑ j, ∑ l, ((1+bit (x,j,l) v)/2))
  intro x _
  apply Deg.smul
  exact Deg.sum univ (fun j v => ∑ l, ((1+bit (x,j,l) v)/2)) fun j _ =>
    Deg.sum univ (fun l v => ((1+bit (x,j,l) v)/2)) fun l _ =>
      ((Deg.constant 1).add (Deg.var _)).div _

lemma mean_bound (z : Cube (Fin m)) (p : 0 < m) : |mean z| ≤ 1 := by
  unfold mean
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs ..).trans
  simp [bit,abs_sgn]

lemma read_mark (z : Cube (Fin m)) (j : Fin N) (s : Finset (Fin H)) :
    readout (mark z j s) = mean z * ((H:ℝ)-s.card) / H := by
  have e (x : Cube (Fin m)) (i : Fin N) (l : Fin H) :
      (1+bit (x,i,l) (mark z j s))/2 =
        if x=z then (if i=j then (if l ∈ sᶜ then (1:ℝ) else 0) else 0) else 0 := by
    by_cases a : x=z <;> by_cases b : i=j <;> by_cases c : l ∈ s <;>
      norm_num [mark,bit,fill,sgn,Interpolate.singleFlip,a,b,c]
  have h : s.card ≤ H := by simpa using card_le_univ s
  unfold readout
  simp only [e]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp only [ite_true]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · have count : (∑ l : Fin H, if l ∈ sᶜ then (1:ℝ) else 0) = (H:ℝ)-s.card := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,
          card_compl,Fintype.card_fin,Nat.cast_sub h]
      simp only [ite_true,count]
    intro i _ hij
    simp [hij]
  intro y _ hy
  simp [hy]

lemma calibrated (z : Cube (Fin m)) (j : Fin N) (s : Finset (Fin H)) (p : 0 < m)
    (hp : 0 < H) (size : s.card ≤ D) (room : (D:ℝ) ≤ η*H) :
    |readout (mark z j s)-mean z| ≤ η := by
  have hn : (0:ℝ) < H := by positivity
  rw [read_mark,show mean z * ((H:ℝ)-s.card) / H - mean z = -(mean z*s.card)/H by
    field_simp; ring,abs_div,abs_neg,abs_mul,abs_of_pos hn,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card),
    div_le_iff₀ hn]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (mean_bound z p)).trans
    ((Nat.cast_le.mpr size).trans room)

lemma fill_degree (z : Cube (Fin m)) (s : Finset (Fin H)) (i : Slot m H N) :
    Deg bit 1 (fun u => bit i (fill z s u)) := by
  rcases i with ⟨x,j,l⟩
  by_cases h : x=z ∧ l ∉ s
  · have e : (fun u : Cube (Fin N) => bit (x,j,l) (fill z s u)) = fun u => -bit j u := by
      funext u
      simp only [bit,fill,ite_eq_left h]
      cases u j <;> norm_num [sgn]
    rw [e]
    exact (Deg.var j).neg
  simp only [bit,fill,ite_eq_right h]
  exact Deg.constant _

lemma mark_degree (z : Cube (Fin m)) (j : Fin N) (i : Slot m H N) :
    Deg GapFace.coord 1 (fun s => bit i (mark z j s)) := by
  rcases i with ⟨x,y,l⟩
  by_cases h : x=z ∧ y=j
  · have e : (fun s : Finset (Fin H) => bit (x,y,l) (mark z j s)) = fun s => -GapFace.coord l s := by
      funext s
      by_cases a : l ∈ s <;> norm_num [bit,mark,fill,Interpolate.singleFlip,h.1,h.2,GapFace.coord,sgn,a]
    rw [e]
    exact (Deg.var l).neg
  have e : (fun s : Finset (Fin H) => bit (x,y,l) (mark z j s)) = fun _ => -1 := by
    funext s
    by_cases a : x=z
    · have b : y ≠ j := fun b => h ⟨a,b⟩
      simp [bit,mark,fill,Interpolate.singleFlip,b,sgn]
    simp [bit,mark,fill,a,sgn]
  rw [e]
  exact Deg.constant _

end Inner

end PartialComposition.Unbounded.PromiseCode
