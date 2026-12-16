module

public import BitYBinaryReduce

@[expose] public section

namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed SparseBitGcd
open SparseBitField (isZero)
open SparseBitPolynomial (Word)
set_option maxHeartbeats 2800000
variable {S : Type} {e : S → T} {w : S → ℕ} {a b : S → Word}

def climb (x : ZMod 2) (u : ℕ) := if u ≤ 0 then (if x.val ≤ 0 then 0 else 1) else u+1
def depth (a : Word) := a.foldr climb 0

theorem width_le (a : Word) : depth a ≤ a.length := by
  induction a with
  | nil => exact le_rfl
  | cons x xs ih =>
    change climb x (depth xs) ≤ xs.length+1
    unfold climb
    split_ifs <;> omega

theorem depth_eq (a : Word) : depth a = ((degree? a).map Nat.succ).getD 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change climb x (depth xs) = _
    rw [ih,degree?]
    cases v : degree? xs with
    | none => by_cases z : x=0 <;> simp [climb,z]
    | some d => simp [climb]

theorem zero_eq (a : Word) : (depth a ≤ 0) ↔ isZero a = true := by
  induction a with
  | nil => simp [depth,isZero]
  | cons x xs ih =>
    change climb x (depth xs) ≤ 0 ↔ _
    by_cases h : depth xs ≤ 0
    · simp [climb,h,isZero,ih.mp h]
    · simp [climb,h,isZero,mt ih.mpr h]

theorem rem_le (a b : Word) : (SparseBitGcd.rem a b).length ≤ max a.length b.length := by
  have h := width_le b
  rw [depth_eq] at h
  unfold SparseBitGcd.rem
  split
  · exact le_max_left _ _
  next u v =>
    rw [v] at h
    exact (SparseBitPolynomial.reduce_length _ _ _ _).trans (by simp at h; omega)

theorem Vec.depth (x : Vec e w a) : Bounded e w (fun s => BitYBinary.depth (a s)) := by
  have m := x.len.mono (fun s => width_le (a s))
  refine ⟨Num.of_small m ?_,m⟩
  apply fold (pack:=residue 2) (val:=fun _ => num) (step:=fun _ => climb)
    (start:=fun _ => 0) x.len x.fast (Fast.const _)
  let v := ctx (f:=a) e (residue 2) (fun _ => num) (fun _ => climb) (fun _ => 0)
  let r := fun u : Node a => u.s
  have curr : Num v (w ∘ r) (fun u => u.x.val) :=
    Num.of_small ((Small.const 2).mono (fun u => (ZMod.val_lt u.x).le)) front
  have prev : Num v (w ∘ r) (fun u => BitYBinary.depth u.xs) :=
    Num.of_small ((x.len.pull r).mono (fun u =>
      (width_le _).trans ((List.suffix_cons _ _).trans u.mem).length_le)) previous
  exact (prev.branch (.const 0) (curr.branch (.const 0) (.const 0) (.const 1))
    (prev.add (.const 1))).fast

theorem Vec.length (x : Vec e w a) : Bounded e w (fun s => (a s).length) := by
  have eq (l : Word) : l.foldr (fun _ u => u+1) 0 = l.length := by
    induction l <;> simp_all only [List.foldr_cons,List.foldr_nil,List.length_nil,List.length_cons]
  refine ⟨Num.of_small x.len ?_,x.len⟩
  apply equal (x:=fun s => num ((a s).foldr (fun _ u => u+1) 0)) _ (fun s => congrArg num (eq _))
  apply fold (pack:=residue 2) (val:=fun _ => num) (step:=fun _ _ u => u+1)
    (start:=fun _ => 0) x.len x.fast (Fast.const _)
  let v := ctx (f:=a) e (residue 2) (fun _ => num) (fun _ _ u => u+1) (fun _ => 0)
  let r := fun u : Node a => u.s
  have prev : Num v (w ∘ r) (fun u => u.xs.foldr (fun _ n => n+1) 0) :=
    Num.of_small ((x.len.pull r).mono (fun u =>
      (eq _).le.trans ((List.suffix_cons _ _).trans u.mem).length_le)) previous
  exact (prev.add (.const 1)).fast

theorem zeroBranch {l : S → ℕ} {x y : S → T} (h : Num e w l)
    (low : Fast e w x) (high : Fast e w y) :
    Fast e w (fun s => if l s ≤ 0 then x s else y s) := by
  obtain ⟨p,_,hp,t⟩ := h.fast
  obtain ⟨q,_,hq,g⟩ := low
  obtain ⟨r,_,hr,f⟩ := high
  refine ⟨.branch p q r,_,(hp.add (hq.max hr)).add (.const 1),?_⟩
  intro s c
  have b := t s c
  dsimp only at b ⊢
  split
  next z =>
    rw [Nat.eq_zero_of_le_zero z,num_zero] at b
    exact (Within.no b (g s c)).mono (by omega)
  next z => exact (Within.positive b (by omega) (f s c)).mono (by omega)

theorem Vec.rem (x : Vec e w a) (y : Vec e w b) :
    Vec e w (fun s => SparseBitGcd.rem (a s) (b s)) := by
  have k := y.depth.sub (.const 1)
  have u := y.take (k.add (.const 1))
  have z := u.reduce x k (x.length.sub k.num) (fun s => by simp)
  refine ⟨(x.len.max y.len).mono (fun _ => rem_le _ _),?_⟩
  apply equal (zeroBranch y.depth.num x.fast z.fast)
  intro s
  rw [depth_eq]
  unfold SparseBitGcd.rem
  cases degree? (b s) <;> simp

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.Vec.rem
