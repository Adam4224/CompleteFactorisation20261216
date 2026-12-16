module

public import BitYPreDense
public import BitYPreResidue
public import BitXCodeFinsetImage

@[expose] public section

/-! Direct list arithmetic on low-degree-first residue vectors. Every
operation uses the heap's binary residues and walks only the represented lists. -/
namespace BitYPre

open BitXCode BitYCost BitCantorDenseCoefficients

set_option maxRecDepth 12000

def denseTree {n : ℕ} (a : Dense (ZMod n)) : T := a.foldr (fun x q => .pair (residue n x) q) .nil

theorem dense_repr {n : ℕ} (a : Dense (ZMod n)) : RL (RZ n) a (denseTree a) := by
  induction a with
  | nil => rfl
  | cons x p ih => exact ⟨_,_,rfl,rfl,ih⟩

theorem dense_eq {n : ℕ} {a : Dense (ZMod n)} {t : T} (h : RL (RZ n) a t) : t=denseTree a := by
  induction a generalizing t with
  | nil => exact h
  | cons x p ih =>
    obtain ⟨u,v,rfl,rfl,tail⟩ := h
    rw [ih tail]
    rfl

def pairTree (a b : T) : T := .pair a (.pair b .nil)

abbrev frame (x b ρ : T) : T := .pair x (.pair b ρ)

theorem residue_cast_counted {N A ρ : T} {n a i j : ℕ} (pos : 0<n)
    (hn : Within N ρ (num n) i) (ha : Within A ρ (num a) j) :
    Within (.app (.app zmodNatCastCode N) A) ρ (residue n a) (i+j+BitYArithmetic.divCost a n+50) := by
  let body := zmodNatCastBody (.fst .outer) .arg
  let env := frame (num a) body (frame (num n) (.lam body) ρ)
  have nPred : Within (.fst .outer) env (num n) 4 := Within.outer.left
  have ar : Within .arg env (num a) 2 := Within.arg
  have run := Within.positive (a := .mk (.literal (.bit false)) .arg) nPred pos (mod_apply ar nPred)
  have val := zmodNatCast_body nPred.value ar.value
  have cast : Within body env (residue n a) (BitYArithmetic.divCost a n+42) := within_value (run.mono (by omega)) val
  exact (Within.app (Within.app Within.lam hn Within.lam) ha cast).mono (by omega)

theorem map_body_counted {A B : Type*} (f : A → B) (enc : A → T) (out : B → T)
    (xs : List A) (fn cap : T) {c : ℕ} (hc : ∀ a ∈ xs, Call fn (enc a) (out (f a)) c) :
    Within fsMapBody (frame (xs.foldr (fun a t => .pair (enc a) t) .nil) fsMapBody (.pair fn cap))
      ((xs.map f).foldr (fun a t => .pair (out a) t) .nil) (xs.length*(c+19)+4) := by
  induction xs with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons a xs ih =>
    let env := frame ((a::xs).foldr (fun a t => .pair (enc a) t) .nil) fsMapBody (.pair fn cap)
    have h₁ := (hc a List.mem_cons_self).run (ρ := env) (p := .fst .outer) (q := .fst .arg) Within.outer.left Within.arg.left
    have h₂ := Within.app (ρ := env) (p := .self) (q := .snd .arg) Within.self Within.arg.right
      (ih (fun x h => hc x (List.mem_cons_of_mem _ h)))
    simpa only [fsMapBody,List.foldr_cons,List.map_cons,List.length_cons,Nat.succ_mul] using
      (Within.yes (a := .literal .nil) Within.arg (Within.mk h₁ h₂)).mono
        (show _ ≤ (xs.length+1)*(c+19)+4 by rw [Nat.succ_mul]; omega)

theorem map_counted {A B : Type*} (f : A → B) (enc : A → T) (out : B → T)
    (xs : List A) {F X fn ρ : T} {i j c : ℕ}
    (hf : Within F ρ fn i) (hx : Within X ρ (xs.foldr (fun a t => .pair (enc a) t) .nil) j)
    (hc : ∀ a ∈ xs, Call fn (enc a) (out (f a)) c) :
    Within (.app (.app fsMap F) X) ρ ((xs.map f).foldr (fun a t => .pair (out a) t) .nil)
      (i+j+xs.length*(c+19)+8) :=
  (Within.app (Within.app Within.lam hf Within.lam) hx
    (map_body_counted f enc out xs fn (.pair (.lam fsMapBody) ρ) hc)).mono (by omega)

def denseAddLoop : T :=
  let a := T.fst .arg
  let b := T.snd .arg
  let sum := T.app (.app (.app zmodAddCode .outer) (.fst a)) (.fst b)
  .branch a b (.branch b a (.mk sum (.app .self (.mk (.snd a) (.snd b)))))

def denseAddCode : T := .lam (.lam (.lam (.app (.mk (.literal denseAddLoop) (index 2)) (.mk (index 1) (index 0)))))

def denseUnitCost (n : ℕ) : ℕ := residueBasicCost n.size+90

theorem dense_add_body {n : ℕ} (pos : 0<n) (a b : Dense (ZMod n)) :
    Within denseAddLoop (frame (.pair (denseTree a) (denseTree b)) denseAddLoop (num n))
      (denseTree (add a b)) (a.length*denseUnitCost n+10) := by
  induction a generalizing b with
  | nil => exact (Within.no Within.arg.left Within.arg.right).mono (by simp)
  | cons x a ih =>
    cases b with
    | nil => exact (Within.yes Within.arg.left (Within.no Within.arg.right Within.arg.left)).mono (by
        simp only [List.length_cons,Nat.succ_mul,denseUnitCost]
        omega)
    | cons y b =>
      let env := frame (.pair (denseTree (x::a)) (denseTree (y::b))) denseAddLoop (num n)
      have first : Within (.fst (.fst .arg)) env (residue n x) 4 := Within.arg.left.left
      have second : Within (.fst (.snd .arg)) env (residue n y) 4 := Within.arg.right.left
      have hn : Within .outer env (num n) 3 := Within.outer
      have hd := mod_add_counted pos hn first second
      have tail := Within.mk (Within.arg.left.right : Within (.snd (.fst .arg)) env (denseTree a) 4)
        (Within.arg.right.right : Within (.snd (.snd .arg)) env (denseTree b) 4)
      have step := Within.yes (a := .snd .arg) Within.arg.left (Within.yes (a := .fst .arg) Within.arg.right
        (Within.mk hd (Within.app Within.self tail (ih b))))
      exact step.mono (by unfold denseUnitCost; rw [List.length_cons,Nat.succ_mul]; omega)

theorem dense_add_counted {N A B ρ : T} {n i j k : ℕ} {a b : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j)
    (hb : Within B ρ (denseTree b) k) :
    Within (.app (.app (.app denseAddCode N) A) B) ρ (denseTree (add a b))
      (i+j+k+a.length*denseUnitCost n+40) := by
  let body := T.app (.mk (.literal denseAddLoop) (index 2)) (.mk (index 1) (index 0))
  let env := frame (denseTree b) body (frame (denseTree a) (.lam body) (frame (num n) (.lam (.lam body)) ρ))
  have inN : Within (index 2) env (num n) 6 := indexed 2 rfl
  have inA : Within (index 1) env (denseTree a) 4 := indexed 1 rfl
  have inB : Within (index 0) env (denseTree b) 2 := indexed 0 rfl
  have run := Within.app (Within.mk (Within.literal (y := denseAddLoop)) inN) (Within.mk inA inB)
    (dense_add_body pos a b)
  exact (Within.app (Within.app (Within.app Within.lam hn Within.lam) ha Within.lam) hb run).mono (by omega)

def denseScaleCode : T := .lam (.lam (.lam (.app (.app fsMap (.app (.app zmodMulCode (index 2)) (index 1))) .arg)))
def denseNegCode : T := .lam (.lam (.app (.app fsMap (.app zmodNegCode (index 1))) .arg))

theorem dense_scale_counted {N A P ρ : T} {n i j k : ℕ} {a : ZMod n} {p : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (residue n a) j)
    (hp : Within P ρ (denseTree p) k) :
    Within (.app (.app (.app denseScaleCode N) A) P) ρ (denseTree (scale a p))
      (i+j+k+p.length*denseUnitCost n+40) := by
  let body := T.app (.app fsMap (.app (.app zmodMulCode (index 2)) (index 1))) .arg
  let env := frame (denseTree p) body (frame (residue n a) (.lam body) (frame (num n) (.lam (.lam body)) ρ))
  let rbody := zmodMulBody (.fst (.snd (.snd .outer))) (.fst .outer) .arg
  let cap := frame (residue n a) (.lam rbody) (frame (num n) (.lam (.lam rbody)) env)
  let fn := T.pair rbody cap
  have inN : Within (index 2) env (num n) 6 := indexed 2 rfl
  have inA : Within (index 1) env (residue n a) 4 := indexed 1 rfl
  have prepare : Within (.app (.app zmodMulCode (index 2)) (index 1)) env fn 15 :=
    Within.app (Within.app Within.lam inN Within.lam) inA Within.lam
  have applyOne (b : ZMod n) : Call fn (residue n b) (residue n (a*b)) (residueBasicCost n.size+18) := by
    apply Call.body
    exact (mod_mul_body pos Within.outer.right.right.left Within.outer.left Within.arg).mono (by omega)
  have run := map_counted (a*·) (residue n) (residue n) p prepare
    (Within.arg : Within .arg env (denseTree p) 2) (fun x _ => applyOne x)
  exact (Within.app (Within.app (Within.app Within.lam hn Within.lam) ha Within.lam) hp run).mono (by
    unfold denseUnitCost
    have h := Nat.mul_le_mul_left p.length (show residueBasicCost n.size+18+19≤residueBasicCost n.size+90 by omega)
    omega)

theorem dense_neg_counted {N P ρ : T} {n i j : ℕ} {p : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (hp : Within P ρ (denseTree p) j) :
    Within (.app (.app denseNegCode N) P) ρ (denseTree (neg p)) (i+j+p.length*denseUnitCost n+40) := by
  let body := T.app (.app fsMap (.app zmodNegCode (index 1))) .arg
  let env := frame (denseTree p) body (frame (num n) (.lam body) ρ)
  let rbody := zmodNegBody (.fst .outer) .arg
  let fn := T.pair rbody (frame (num n) (.lam rbody) env)
  have inN : Within (index 1) env (num n) 4 := indexed 1 rfl
  have prepare : Within (.app zmodNegCode (index 1)) env fn 7 := Within.app Within.lam inN Within.lam
  have applyOne (b : ZMod n) : Call fn (residue n b) (residue n (-b)) (residueBasicCost n.size+18) := by
    apply Call.body
    exact (mod_neg_body pos Within.outer.left Within.arg).mono (by omega)
  have run := map_counted Neg.neg (residue n) (residue n) p prepare
    (Within.arg : Within .arg env (denseTree p) 2) (fun x _ => applyOne x)
  exact (Within.app (Within.app Within.lam hn Within.lam) hp run).mono (by
    unfold denseUnitCost
    have h := Nat.mul_le_mul_left p.length (show residueBasicCost n.size+18+19≤residueBasicCost n.size+90 by omega)
    omega)

end BitYPre
