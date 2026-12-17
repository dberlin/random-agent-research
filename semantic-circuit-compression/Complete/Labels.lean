module
public import Flags
@[expose] public section
namespace BinaryBound

structure Count where
  all : ℕ
  safe : ℕ

namespace Count

def get (a : Count) (check : Bool) := if check then a.safe else a.all

def width (a b : Count) (t : Tag) := a.get t.checks * b.get t.swap.checks

def beginAt (a b : Count) : Tag → ℕ
  | .both => 0
  | .parity => a.width b .both
  | .plain => 2 * a.width b .both
  | .left => 2 * a.width b .both + a.width b .plain
  | .right => 2 * a.width b .both + a.width b .plain + a.width b .left

def choose (a b : Count) (x : ℕ) : Tag :=
  if x < a.beginAt b .parity then .both else
  if x < a.beginAt b .plain then .parity else
  if x < a.beginAt b .left then .plain else
  if x < a.beginAt b .right then .left else .right

def pair (a b : Count) (hit : Bool) : Count :=
  let m := a.beginAt b .right + a.width b .right
  ⟨m, if hit then m else a.beginAt b .left⟩

theorem branch {a b : Count} {hit q : Bool} {t : Tag} {i j : ℕ}
    (hi : i<a.get t.checks) (hj : j<b.get t.swap.checks)
    (ok : q=true → t.mixed=true → hit=true) :
    let x := a.beginAt b t+i*b.get t.swap.checks+j
    x < (pair a b hit).get q ∧ a.choose b x=t ∧
    (x-a.beginAt b t)/b.get t.swap.checks=i ∧ (x-a.beginAt b t)%b.get t.swap.checks=j := by
  let n := b.get t.swap.checks
  have hn : 0<n := lt_of_le_of_lt (Nat.zero_le _) hj
  have e : i*n+j < a.width b t := by
    have := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at this
    change j<n at hj; unfold width; change i*n+j < a.get t.checks*n; omega
  have sub : a.beginAt b t+i*n+j-a.beginAt b t=i*n+j := by omega
  have rem : (i*n+j)%n=j := by rw [Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have div : (i*n+j)/n=i := by rw [Nat.mul_comm i,Nat.mul_add_div hn,Nat.div_eq_of_lt hj,Nat.add_zero]
  dsimp only; unfold n at sub div rem e; rw [sub,div,rem]
  refine ⟨?_,?_,rfl,rfl⟩
  · rw [Nat.add_assoc]
    apply lt_of_lt_of_le (Nat.add_lt_add_left e _)
    have ep : a.width b .parity=a.width b .both := rfl
    cases t <;> cases q <;> cases hit <;>
      simp [Tag.mixed,pair,get,beginAt,ep] at ok ⊢ <;> omega
  · rw [Nat.add_assoc]
    have ep : a.width b .parity=a.width b .both := rfl
    generalize i*b.get t.swap.checks+j=z at e ⊢
    clear hi hj hn sub div rem
    unfold choose
    cases t <;> split_ifs <;> first | rfl | (simp only [beginAt,ep] at *; omega)

def Ideal (m : ℚ) (a : Count) :=
  ((a.all:ℚ)≤m ∧ (a.safe:ℚ)≤m) ∨
  ((a.all:ℚ)≤m*(22/19) ∧ (a.safe:ℚ)≤m*(13/20)*(22/19))

set_option maxHeartbeats 800000 in
theorem transfer {x y : ℚ} {a b : Count} (l : Ideal x a) (r : Ideal y b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a.all:ℚ)*b.all*2 + (a.safe:ℚ)*b.safe ≤ 5*x*y*(13/20) ∧
    (a.all:ℚ)*b.all*2 + (a.safe:ℚ)*b.safe + (a.all:ℚ)*b.safe + (a.safe:ℚ)*b.all ≤ 5*x*y := by
  have p := mul_nonneg hx hy
  rcases l with ⟨l,m⟩|⟨l,m⟩ <;> rcases r with ⟨r,s⟩|⟨r,s⟩ <;>
    have v := mul_le_mul l r (by positivity) (by positivity) <;>
    have w := mul_le_mul m s (by positivity) (by positivity) <;>
    have u := mul_le_mul l s (by positivity) (by positivity) <;>
    have t := mul_le_mul m r (by positivity) (by positivity) <;>
    constructor <;> linarith only [p,v,w,u,t]
end Count

namespace Shape

def costs (H : List ℕ) (d : ℕ) : Shape → Count
  | leaf .. => ⟨1,1⟩
  | node _ u v => (u.costs H d).pair (v.costs H (d+u.gates)) (decide (d+u.gates+v.gates ∈ H))

theorem cost_ideal (H : List ℕ) (d : ℕ) (t : Shape) :
    Count.Ideal (5^t.gates * (19/22)^miss H d t.gates) (t.costs H d) := by
  induction t generalizing d with
  | leaf i => left; simp [costs,gates,miss]
  | node b u v lu rv =>
    have z := Count.transfer (lu d) (rv (d+u.gates)) (by positivity) (by positivity)
    rw [costs,gates,miss_add,miss_add,pow_succ,pow_add,pow_add (19/22:ℚ),pow_add (19/22:ℚ)]
    have e : miss H (d+(u.gates+v.gates)) 1 = if d+u.gates+v.gates ∈ H then 0 else 1 := by
      by_cases h : d+u.gates+v.gates ∈ H <;> simp [miss,← Nat.add_assoc,h]
    rw [e]
    by_cases h : d+u.gates+v.gates ∈ H
    · left; simp only [h,decide_true,ite_true,Count.pair,Count.beginAt,Count.width,Tag.checks,Tag.swap,Count.get]
      push_cast; constructor <;> linarith only [z.2]
    · right; simp only [h,decide_false,ite_false,Count.pair,Count.beginAt,Count.width,Tag.checks,Tag.swap,Count.get,ite_true]
      push_cast; constructor
      · linarith only [z.2]
      · linarith only [z.1]

theorem cost_bound (H : List ℕ) (d : ℕ) (t : Shape) :
    ((t.costs H d).all:ℚ) ≤ 5^t.gates * (19/22)^miss H d t.gates * (22/19) := by
  rcases t.cost_ideal H d with h|h
  · exact h.1.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
  · exact h.1

variable {n : ℕ}

/-- Decode in postorder, carrying the actual computed dictionary only for
this path. The positive-port bit affects the legal rank range, not the
unranking routine: the two mixed tags are the last two blocks. -/
def load (H : List ℕ) (d : ℕ) (S : List (Table n)) (z : ℕ) : Shape → Table n × List (Table n)
  | leaf i => (S[i]?.getD (fun _ => false),[])
  | node shared u v =>
    let a := u.costs H d
    let b := v.costs H (d+u.gates)
    let t := a.choose b z
    let r := z-a.beginAt b t
    let w := b.get t.swap.checks
    let l := u.load H d S (r/w)
    let m := v.load H (d+u.gates) (if shared then S else S++l.2) (r%w)
    let x := Gate.value ⟨t,l.1,m.1⟩
    (x,l.2++m.2++[x])
end Shape

namespace Drawing
variable {n : ℕ} {f : Table n} {t : Drawing n} {l : List (Step n)}

def mixedRoot : Drawing n → Bool
  | leaf .. => false
  | node _ tag _ _ => tag.mixed

theorem root_step (t : Drawing n) (m : t.mixedRoot=true) : ∃ a ∈ t.steps,a.value=t.out ∧ a.tag.mixed=true := by
  cases t with
  | leaf => simp [mixedRoot] at m
  | node b p u v => exact ⟨⟨p,u.out,v.out⟩,by simp [steps],rfl,m⟩

theorem cover (h : Best (inputs n) l f) (g : Faithful l t) (name : Table n → ℕ)
    (u : Drawing n) (S : List (Table n)) (d : ℕ) (q : Bool)
    (ok : u.ok l S) (names : u.vals.map name=List.range' d u.vals.length)
    (sub : ∀ a ∈ u.steps,a ∈ t.steps)
    (allow : q=true → u.mixedRoot=true → u.out ∈ t.refs) :
    let H := t.refs.map name
    ∃ z,z < (u.shape.costs H d).get q ∧ u.shape.load H d S z=(u.out,u.vals) := by
  let H := t.refs.map name
  induction u generalizing S d q with
  | leaf i x =>
    rw [Drawing.ok] at ok
    exact ⟨0,by cases q <;> simp [shape,Shape.costs,Count.get],by simp [shape,Shape.load,ok,out,vals]⟩
  | node b p u v lu rv =>
    rw [Drawing.ok] at ok
    rw [vals,List.length_append,List.length_append,List.length_singleton] at names
    obtain ⟨m,j,o⟩ := index_split names
    have left (a) (e : a ∈ u.steps) := sub a (by simp [steps,e])
    have right (a) (e : a ∈ v.steps) := sub a (by simp [steps,e])
    have parent := sub ⟨p,u.out,v.out⟩ (by simp [steps])
    obtain ⟨i,hi,li⟩ := lu S d p.checks ok.2.1 m left (by
      intro w k; obtain ⟨a,u',e,r⟩ := root_step u k
      rw [← e]; exact g.hit h (left a u') parent r (.inl ⟨e.symm,w⟩))
    obtain ⟨k,hk,lk⟩ := rv _ _ p.swap.checks ok.2.2 j right (by
      intro w m; obtain ⟨a,v',e,r⟩ := root_step v m
      rw [← e]; exact g.hit h (right a v') parent r (.inr ⟨e.symm,w⟩))
    have good : q=true → p.mixed=true → decide (d+u.vals.length+v.vals.length ∈ H)=true := by
      intro r m; exact decide_eq_true (List.mem_map.mpr ⟨_,allow r m,o⟩)
    obtain ⟨bound,tag,div,rem⟩ := Count.branch (t:=p) hi hk good
    dsimp only; rw [shape,Shape.costs,Drawing.gates,Drawing.gates]
    refine ⟨_,bound,?_⟩
    simp only [Shape.load,Drawing.gates,tag,div,rem,li,lk]; rfl
end Drawing
#print axioms Shape.cost_bound
#print axioms Drawing.cover
end BinaryBound
