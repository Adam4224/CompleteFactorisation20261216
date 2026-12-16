module

public import BitYPreNormalize
public import BitYPreCoeffRing
public import GuardedEllipticStreaming
public import BitYUniform

@[expose] public section

/-! Guarded affine operations for the private elliptic lane.
A nonunit exits before any modular inverse is called. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYFeasible BitYPre
open GuardedCantorArithmetic GuardedEllipticArithmetic

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def affineTree {n : ℕ} : RawPoint (ZMod n) → T
  | .infinity => .nil
  | .affine x y => .pair (residue n x) (residue n y)

def affineX {n : ℕ} : RawPoint (ZMod n) → ZMod n
  | .infinity => 0
  | .affine x _ => x

def affineY {n : ℕ} : RawPoint (ZMod n) → ZMod n
  | .infinity => 0
  | .affine _ y => y

section Generic
variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem point_nil {p : ∀ s, RawPoint (ZMod (n s))} (arg : Fast e w (fun s => affineTree (p s))) :
    Fast e w (fun s => .bit (p s).isInfinity) := by
  obtain ⟨body,c,cap,run⟩ := arg
  refine ⟨.branch body (.literal (.bit true)) (.literal .nil),fun s => c s+2,cap.add (.const 2),?_⟩
  intro s ρ
  have h := run s ρ
  dsimp only at h ⊢
  cases code : p s <;> rw [code] at h
  · exact (Within.no h Within.literal).mono (by omega)
  · exact (Within.yes h Within.literal).mono (by omega)

theorem point_x {p : ∀ s, RawPoint (ZMod (n s))} (m : Modulus e w n)
    (arg : Fast e w (fun s => affineTree (p s))) :
    Coeff e w n (fun s => affineX (p s)) := by
  obtain ⟨body,c,fee,run⟩ := arg
  refine ⟨.fst body,fun s => c s+1,fee.add (.const 1),?_⟩
  intro s ρ
  have h := (run s ρ).fst
  dsimp only at h ⊢
  cases code : p s <;> rw [code] at h
  · simpa only [affineX,affineTree,T.left,residue_pos (m.pos s),ZMod.val_zero,num_zero] using h
  · exact h

theorem point_y {p : ∀ s, RawPoint (ZMod (n s))} (m : Modulus e w n)
    (arg : Fast e w (fun s => affineTree (p s))) :
    Coeff e w n (fun s => affineY (p s)) := by
  obtain ⟨body,c,fee,run⟩ := arg
  refine ⟨.snd body,fun s => c s+1,fee.add (.const 1),?_⟩
  intro s ρ
  have h := (run s ρ).snd
  dsimp only at h ⊢
  cases code : p s <;> rw [code] at h
  · simpa only [affineY,affineTree,T.right,residue_pos (m.pos s),ZMod.val_zero,num_zero] using h
  · exact h

theorem guarded_point {a : ∀ s, ZMod (n s)} {yes no : ∀ s, Result (RawPoint (ZMod (n s)))}
    (m : Modulus e w n) (x : Coeff e w n a)
    (hi : Fast e w (fun s => resultTree affineTree (yes s)))
    (lo : Fast e w (fun s => resultTree affineTree (no s))) :
    Fast e w (fun s => resultTree affineTree ((guardResult (a s)).bind (fun b => if b then yes s else no s))) := by
  let r := fun s => guardResult (a s)
  let ix := fun u : ResultInput r => u.1.1
  let b := fun u : ResultInput r => u.1.2
  have env : Fast (fun u : ResultInput r => .pair (e (ix u)) (.bit (b u))) (w ∘ ix) (e ∘ ix) :=
    Fast.input.left
  have test : Fast (fun u : ResultInput r => .pair (e (ix u)) (.bit (b u))) (w ∘ ix) (fun u => .bit (b u)) :=
    Fast.input.right
  apply Fast.result_bind (r := r) (k := fun s b => if b then yes s else no s)
    (fun _ => T.bit) (fun _ => affineTree) (guard_fast m x)
  apply Fast.split test
  · exact ((env.bind ix hi).pull Subtype.val).output_eq (fun u => by
      have flag : b u.1=true := u.2
      change resultTree affineTree (yes (ix u.1)) =
        resultTree affineTree (if b u.1 then yes (ix u.1) else no (ix u.1))
      rw [flag,ite_eq_left rfl])
  · exact ((env.bind ix lo).pull Subtype.val).output_eq (fun u => by
      have flag : b u.1=false := u.2
      change resultTree affineTree (no (ix u.1)) =
        resultTree affineTree (if b u.1 then yes (ix u.1) else no (ix u.1))
      rw [flag,ite_eq_right (by decide : false≠true)])

theorem coeff_sub {a b : ∀ s, ZMod (n s)} (m : Modulus e w n) (u : Coeff e w n a) (v : Coeff e w n b) :
    Coeff e w n (fun s => a s-b s) := by
  simpa only [sub_eq_add_neg] using Coeff.add m u (Coeff.neg m v)

theorem slope_fast {x₁ y₁ x₂ slope : ∀ s, ZMod (n s)} (m : Modulus e w n)
    (x : Coeff e w n x₁) (y : Coeff e w n y₁) (z : Coeff e w n x₂) (t : Coeff e w n slope) :
    Fast e w (fun s => resultTree affineTree (.ok (fromSlope (x₁ s) (y₁ s) (x₂ s) (slope s)))) := by
  let x₃ := coeff_sub m (coeff_sub m (Coeff.pow m t 2) x) z
  let y₃ := coeff_sub m (Coeff.mul m t (coeff_sub m x x₃)) y
  exact Fast.ok_tree (fun _ => affineTree) (x₃.fast.pair y₃.fast)

theorem affine_pair_fast {A x₁ y₁ x₂ y₂ : ∀ s, ZMod (n s)} (m : Modulus e w n)
    (ac : Coeff e w n A) (x : Coeff e w n x₁) (y : Coeff e w n y₁) (z : Coeff e w n x₂) (v : Coeff e w n y₂) :
    Fast e w (fun s => resultTree affineTree (add (A s) (.affine (x₁ s) (y₁ s)) (.affine (x₂ s) (y₂ s)))) := by
  let dx := coeff_sub m x z
  let dy := Coeff.add m y v
  have ordinary := slope_fast m x y z (Coeff.mul m (coeff_sub m y v) (Coeff.inv m dx))
  have doubled := slope_fast m x y z (Coeff.mul m
    (Coeff.add m (Coeff.mul m (Coeff.ofNat m (Num.const 3)) (Coeff.pow m x 2)) ac) (Coeff.inv m dy))
  have zero : Fast e w (fun s => resultTree affineTree (.ok (.infinity : RawPoint (ZMod (n s))))) :=
    Fast.const (resultTree (id : T → T) (.ok .nil))
  have guarded := guarded_point m dy doubled zero
  refine (guarded_point m dx ordinary guarded).output_eq (fun s => ?_)
  simp only [add,guardResult]
  cases GenusTwoCompositeDraw.test (x₁ s-x₂ s) with
  | factor d => rfl
  | unit => rfl
  | zero =>
    simp only [Result.bind,ite_eq_right (by decide : false≠true)]
    cases GenusTwoCompositeDraw.test (y₁ s+y₂ s) <;> simp only [Nat.cast_ofNat] <;> rfl

end Generic

structure AffineInput where
  n : ℕ
  big : 1<n
  A : ZMod n
  p : RawPoint (ZMod n)
  q : RawPoint (ZMod n)

def AffineInput.tree (s : AffineInput) : T :=
  .pair (num s.n) (.pair (residue s.n s.A) (.pair (affineTree s.p) (affineTree s.q)))

def AffineInput.width (s : AffineInput) : ℕ := s.n.size

theorem AffineInput.modulus : Modulus AffineInput.tree AffineInput.width AffineInput.n :=
  ⟨AffineInput.big,⟨Small.scale,Fast.input.left⟩⟩

theorem AffineInput.coeff : Coeff AffineInput.tree AffineInput.width AffineInput.n AffineInput.A :=
  ⟨Fast.input.right.left⟩

theorem AffineInput.left : Fast AffineInput.tree AffineInput.width (fun s => affineTree s.p) :=
  Fast.input.right.right.left

theorem AffineInput.right : Fast AffineInput.tree AffineInput.width (fun s => affineTree s.q) :=
  Fast.input.right.right.right

private theorem point_inf_eq {R : Type} (p : RawPoint R) (h : p.isInfinity=true) : p=.infinity := by
  cases p with
  | infinity => rfl
  | affine => contradiction

private theorem point_not_inf {n : ℕ} (p : RawPoint (ZMod n)) (h : p.isInfinity=false) :
    p=.affine (affineX p) (affineY p) := by
  cases p with
  | infinity => contradiction
  | affine => rfl

private theorem add_right_infinity {n : ℕ} (A : ZMod n) (p : RawPoint (ZMod n)) :
    add A p .infinity = .ok p := by cases p <;> rfl

theorem affine_add_fast : Fast AffineInput.tree AffineInput.width
    (fun s => resultTree affineTree (add s.A s.p s.q)) := by
  let m := AffineInput.modulus
  let pts := AffineInput.left
  let qts := AffineInput.right
  apply Fast.split (point_nil pts)
  · let ix := fun s : {s : AffineInput // s.p.isInfinity=true} => s.1
    refine (Fast.ok_tree (fun _ => affineTree) (qts.pull ix)).output_eq (fun s => ?_)
    have eq := point_inf_eq _ s.2
    change resultTree affineTree (.ok s.1.q) = resultTree affineTree (add s.1.A s.1.p s.1.q)
    rw [eq]
    rfl
  · let ix := fun s : {s : AffineInput // s.p.isInfinity=false} => s.1
    apply Fast.split (point_nil (qts.pull ix))
    · let j := fun s : {s : {s : AffineInput // s.p.isInfinity=false} // s.1.q.isInfinity=true} => s.1.1
      refine (Fast.ok_tree (fun _ => affineTree) (pts.pull j)).output_eq (fun s => ?_)
      have eq := point_inf_eq _ s.2
      change resultTree affineTree (.ok s.1.1.p) = resultTree affineTree (add s.1.1.A s.1.1.p s.1.1.q)
      rw [eq,add_right_infinity]
    · let j := fun s : {s : {s : AffineInput // s.p.isInfinity=false} // s.1.q.isInfinity=false} => s.1.1
      have run := affine_pair_fast m AffineInput.coeff (point_x m pts) (point_y m pts)
        (point_x m qts) (point_y m qts)
      refine (run.pull j).output_eq (fun s => ?_)
      have l := point_not_inf (j s).p s.1.2
      have r := point_not_inf (j s).q s.2
      dsimp only [Function.comp_def] at *
      exact congrArg (resultTree affineTree) (congrArg₂ (add (j s).A) l.symm r.symm)

noncomputable def affineBody : T := BitYSeed.body affine_add_fast

noncomputable def affinePrice (n : ℕ) : ℕ := (n.size+2)^BitYSeed.exp affine_add_fast

theorem affine_add_call (s : AffineInput) :
    Call (.pair affineBody .nil) s.tree (resultTree affineTree (add s.A s.p s.q)) (affinePrice s.n) :=
  ⟨affineBody,.nil,rfl,BitYSeed.priced affine_add_fast s (.pair affineBody .nil)⟩

end BitYPrivate
