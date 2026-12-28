module
public import SequentialChoiceParams

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- A second sizing pass allocates the three templates. Keep unary m
    while counting it in binary, then compute the child-index width from
    128*m. The zero tape from the eighth power is reused for counting. -/
inductive Templates where
  | copy (pc : Clone)
  | power (src : List Bool) (pc : Eighth)
  | log (src z : List Bool) (pc : RoundLog)
  | save (src z : List Bool) (u v : List Unit) (m : List Bool)
  | count (src m : List Bool) (pc : CountUp)
  | shift (b : Fin 8) (src m x : List Bool)
  | bits (src m : List Bool) (pc : RoundLog)
  | index (src m : List Bool) (u : List Unit) (i : List Bool)
  | pad (m i : List Bool) (pc : Clone)
  | halt (src m i out : List Bool)

def Templates.live : Templates → Prop
  | .halt .. => False
  | _ => True

def templateStep : Templates → Templates
  | .copy (.halt src x) => .power src (.pad (.go x []))
  | .copy pc => .copy (cloneStep true pc)
  | .power src (.halt z x) => .log src z (.go true x [])
  | .power src pc => .power src (eighthStep pc)
  | .log src z (.halt u) => .save src z u [] []
  | .log src z pc => .log src z (logStep pc)
  | .save src z (_::u) v m => .save src z u (()::v) (false::m)
  | .save src z [] v m => .count src m (.next v z)
  | .count src m (.halt x) => .shift 7 src m x
  | .count src m pc => .count src m (countStep pc)
  | .shift ⟨0,_⟩ src m x => .bits src m (.go true x [])
  | .shift ⟨b+1,h⟩ src m x => .shift ⟨b,by omega⟩ src m (false::x)
  | .bits src m (.halt u) => .index src m u []
  | .bits src m pc => .bits src m (logStep pc)
  | .index src m (_::u) i => .index src m u (false::i)
  | .index src m [] i => .pad m i (.go src [])
  | .pad m i (.halt src out) => .halt src m i out
  | .pad m i pc => .pad m i (cloneStep false pc)
  | pc => pc

private theorem save_run (src z m : List Bool) (v : List Unit) (n : ℕ) :
    Path templateStep Templates.live (.save src z (List.replicate n ()) v m) (n+1)
      (.count src (List.replicate n false ++ m) (.next (List.replicate n () ++ v) z)) := by
  induction n generalizing m v with
  | zero => exact .more trivial (.nil _)
  | succ n ih =>
    have eq : List.replicate (n+1) () ++ v = List.replicate n () ++ (()::v) := by
      rw [List.replicate_add,List.append_assoc]; rfl
    rw [eq,List.replicate_succ,List.replicate_add,List.append_assoc]
    exact .more trivial (ih (false::m) (()::v))

private theorem index_run (src m i : List Bool) (n : ℕ) :
    Path templateStep Templates.live (.index src m (List.replicate n ()) i) (n+1)
      (.pad m (List.replicate n false ++ i) (.go src [])) := by
  induction n generalizing i with
  | zero => exact .more trivial (.nil _)
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_add,List.append_assoc]
    exact .more trivial (ih (false::i))

private theorem pad_run (src m : List Bool) (n : ℕ) (hn : n < 8) (w x : ℕ) :
    Path templateStep Templates.live (.shift ⟨n,hn⟩ src m (mask w x)) (n+1)
      (.bits src m (.go true (mask (w+n) (2^n*x)) [])) := by
  induction n generalizing w x with
  | zero => rw [pow_zero,one_mul]; exact .more trivial (.nil _)
  | succ n ih =>
    have eq : mask (w+1) (2*x) = false::mask w x := by
      simp [mask,List.ofFn_succ,Nat.testBit_zero,Nat.testBit_succ]
    have p := ih (by omega) (w+1) (2*x)
    rw [eq,show w+1+n = w+(n+1) by omega,← Nat.mul_assoc,← pow_succ] at p
    exact .more trivial p

def templateTime (d m b : ℕ) := 2*d+2+1+eighthTime d+1+(2*(8*d)+2)+1+(m+1)+
  (m*(2*d+3)+1)+1+8+(2*(d+7)+2)+1+(b+1)+(2*d+2)+1

theorem templates_run (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    let src := mask d N
    let t := templateTime d (labels N) (bits N)
    Path templateStep Templates.live (.copy (.go src [])) t
      (.halt src (List.replicate (labels N) false) (List.replicate (bits N) false) (List.replicate d false)) ∧
      t ≤ 1024*d^2 := by
  let d := Nat.log 2 N+1
  let src := mask d N
  let z := List.replicate d false
  let m := List.replicate (labels N) false
  let i := List.replicate (bits N) false
  have size := base_size large
  have pos : 0 < N := by omega
  have pm : 0 < labels N := Nat.clog_pos (by decide)
    (lt_of_lt_of_le (by decide : 1 < 2^8) (Nat.pow_le_pow_left (by omega : 2 ≤ N) 8))
  have fit : N < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have pow : N^8 < 2^(8*d) := by
    rw [Nat.mul_comm 8,pow_mul]; exact Nat.pow_lt_pow_left fit (by decide)
  have kn : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have fm := (valid large).le.trans_lt (kn.trans_lt fit)
  have mul : 128*labels N < 2^(d+7) := by
    rw [pow_add,Nat.mul_comm (2^d)]; exact Nat.mul_lt_mul_of_pos_left fm (by decide : 0 < 128)
  have a : Path templateStep Templates.live _ _ _ := (clone_run true src).lift .copy
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have b : Path templateStep Templates.live _ _ _ := (eighth_run fit).lift (.power src)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have c : Path templateStep Templates.live _ _ _ := (log_run (by positivity) pow).lift (.log src z)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have e := save_run src z [] [] (labels N)
  have f : Path templateStep Templates.live _ _ _ := (count_run d (labels N)).lift (.count src m)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have g := pad_run src m 7 (by decide) d (labels N)
  have h : Path templateStep Templates.live _ _ _ := (log_run (by positivity) mul).lift (.bits src m)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have j := index_run src m [] (bits N)
  have k : Path templateStep Templates.live _ _ _ := (clone_run false src).lift (.pad m i)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [show src.length = d from List.length_ofFn] at a k
  simp only [List.append_nil] at e j
  constructor
  · have p := ((((a.last trivial).trans b).last trivial).trans c).last trivial
    have q := (((p.trans e).trans f).last trivial).trans g
    exact ((((q.trans h).last trivial).trans j).trans k).last trivial
  · have bound := params_budget large
    change paramTime d (labels N) (bits N) + 1 ≤ 512*d^2 at bound
    unfold paramTime measureTime dimTime at bound
    change templateTime d (labels N) (bits N) ≤ 1024*d^2
    unfold templateTime
    have small := Nat.le_mul_of_pos_right (labels N) (by omega : 0 < 2*d+3)
    omega

#check templates_run
#print axioms templates_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
