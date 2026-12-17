module
public import Protection
@[expose] public section
namespace BinaryBound
open scoped Classical
variable {n c d k : ℕ} {t : Drawing n} {l : List (Step n)} {S : List (Table n)}

namespace Shape

def gates : Shape → ℕ
  | leaf .. => 0
  | node _ u v => u.gates+v.gates+1

/-- Simulate the scoped dictionary with postorder numbers instead of truth tables. -/
def scan (d : ℕ) (A : List ℕ) : Shape → List ℕ
  | leaf i => [A[i]?.getD 0]
  | node b u v => u.scan d A ++ v.scan (d+u.gates) (if b then A else A++List.range' d u.gates)
end Shape

@[simp] theorem Drawing.gates (t : Drawing n) : t.shape.gates=t.vals.length := by
  induction t <;> simp [Drawing.shape,Shape.gates,Drawing.vals,Nat.add_assoc, *]

def late (c : ℕ) (H : List ℕ) := (H.filter fun i => decide (c ≤ i)).length

def miss (H : List ℕ) (d k : ℕ) := ((List.range' d k).filter fun i => decide (i ∉ H)).length

theorem miss_add (H : List ℕ) (d i j : ℕ) : miss H d (i+j)=miss H d i + miss H (d+i) j := by
  unfold miss; rw [← List.range'_append,List.filter_append,List.length_append,one_mul]

theorem miss_bound (H : List ℕ) (c d k : ℕ) : d+k ≤ max c d + late c H + miss H d k := by
  let A := List.range' d k
  let F := A.filter fun i => decide (i ∈ H)
  let B := F.filter fun i => decide (i<c)
  let C := F.filter fun i => decide (c ≤ i)
  have nod : A.Nodup := List.nodup_range'
  have nf : F.Nodup := nod.filter _
  have b : B.length ≤ c-d := by
    have h : B.toFinset ⊆ (List.range' d (c-d)).toFinset := by
      intro i x; simp [B,F,A] at x ⊢; omega
    have g := Finset.card_le_card h
    rw [List.toFinset_card_of_nodup (nf.filter _),List.toFinset_card_of_nodup List.nodup_range',List.length_range'] at g
    exact g
  have e : C.length ≤ late c H := by
    have h : C.toFinset ⊆ (H.filter (fun i => decide (c ≤ i))).toFinset := by
      intro i x; simp [C,F] at x ⊢; tauto
    have g := (Finset.card_le_card h).trans (List.toFinset_card_le _)
    rw [List.toFinset_card_of_nodup (nf.filter _)] at g; exact g
  have split (J : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
      (J.filter fun i => decide (P i)).length + (J.filter fun i => decide (¬P i)).length = J.length := by
    induction J with
    | nil => rfl
    | cons i J ih => by_cases j : P i <;> simp [j] at * <;> omega
  have g : B.length+C.length=F.length := by simpa [B,C] using split F (· < c)
  have h : F.length + miss H d k = k := by simpa [F,A,miss] using split A (· ∈ H)
  omega

/-- All entries below the cut must keep early postorder numbers. -/
def Early (c : ℕ) (A : List ℕ) := ∀ i x,i<c → A[i]?=some x → x<c

theorem Early.extend {A : List ℕ} (e : Early c A) (b : A.length=d ∨ d+k≤c ∨ c≤A.length) :
    Early c (A++List.range' d k) := by
  intro i x h t
  by_cases u : i<A.length
  · rw [List.getElem?_append_left u] at t; exact e i x h t
  rw [List.getElem?_append_right (by omega)] at t
  obtain ⟨v,z⟩ := List.getElem?_eq_some_iff.mp t
  simp at v z; omega

variable {name : Table n → ℕ}

theorem index_split {α : Type} {u v : List α} {x : α} {g : α → ℕ}
    (h : (u++v++[x]).map g=List.range' d (u.length+v.length+1)) :
    u.map g=List.range' d u.length ∧ v.map g=List.range' (d+u.length) v.length ∧ g x=d+u.length+v.length := by
  rw [List.map_append,List.map_append,List.map_singleton,List.range'_1_concat,← List.range'_append] at h
  rw [one_mul] at h
  have z := congrArg (List.take u.length) h
  simp [List.take_append] at z
  refine ⟨z,?_⟩
  rw [z,List.append_assoc,List.append_assoc,List.append_cancel_left_eq] at h
  simpa [Nat.add_assoc] using h

theorem Drawing.scan (ok : t.ok l S) (names : t.vals.map name=List.range' d t.vals.length)
    (al : t.aligned c S.length) (early : Early c (S.map name))
    (bound : S.length=d ∨ d+t.vals.length ≤ c ∨ c ≤ S.length) :
    t.shape.scan d (S.map name) = t.refs.map name ∧
      (38:ℚ)^(t.vals.length+1)*(22/19:ℚ)^late c (t.refs.map name) ≤ t.mass c := by
  induction t generalizing S d with
  | leaf i x =>
    rw [Drawing.ok] at ok
    have q : (S.map name)[i]?=some (name x) := by simp [ok]
    refine ⟨by simp [shape,Shape.scan,q,refs],?_⟩
    by_cases h : i<c
    · have z := early _ _ h q; norm_num [late,refs,mass,vals,h,not_le.mpr z]
    · by_cases z : c ≤ name x <;> norm_num [late,refs,mass,vals,h,z]
  | node b t u v lu rv =>
    rw [Drawing.ok] at ok
    rw [aligned] at al
    rw [vals,List.length_append,List.length_append,List.length_singleton] at names bound
    obtain ⟨m,j,_⟩ := index_split names
    obtain ⟨le,lb⟩ := lu ok.2.1 m al.2.1 early (by omega)
    have vb : (if b then S else S++u.vals).length=d+u.vals.length ∨
        d+u.vals.length+v.vals.length ≤ c ∨ c ≤ (if b then S else S++u.vals).length := by
      split
      next h => have cut := al.1 h; unfold cross at cut; omega
      next => rw [List.length_append]; omega
    have ve : Early c ((if b then S else S++u.vals).map name) := by
      split; exact early
      rw [List.map_append,m]; exact early.extend (by rw [List.length_map]; omega)
    obtain ⟨re,rb⟩ := rv ok.2.2 j (by simpa [apply_ite List.length] using al.2.2) ve vb
    constructor
    · simp only [shape,Shape.scan,Drawing.gates,le,refs,List.map_append]
      split_ifs at * <;> simpa [List.map_append,m] using re
    · rw [mass,Nat.cast_mul]
      simp only [vals,refs,List.length_append,List.length_singleton,List.map_append]
      have e : late c (u.refs.map name ++ v.refs.map name)=late c (u.refs.map name)+late c (v.refs.map name) := by simp [late]
      rw [e,show u.vals.length+v.vals.length+1+1=u.vals.length+1+(v.vals.length+1) by omega,pow_add,pow_add (22/19:ℚ),mul_mul_mul_comm]
      exact mul_le_mul lb rb (by positivity) (by positivity)

noncomputable def serial (d : ℕ) (v : List (Table n)) (x : Table n) := if x ∈ v then d+v.idxOf x else 0

theorem serial_map {v : List (Table n)} (h : v.Nodup) (d) : v.map (serial d v)=List.range' d v.length := by
  apply List.ext_getElem; simp
  intro i hi hj; rw [List.getElem_map,List.getElem_range',serial,ite_eq_left (List.getElem_mem _)]
  have hv : i<v.length := by simpa using hi
  have e : v.idxOf v[i] = i := by
    have m := List.idxOf_lt_length_iff.mpr (List.getElem_mem (l:=v) hv)
    have t : (⟨_,m⟩ : Fin v.length) = ⟨i,hv⟩ := List.nodup_iff_injective_get.mp h (List.getElem_idxOf m)
    exact congrArg Fin.val t
  simp [e]

#print axioms Drawing.scan
end BinaryBound
