module

public import BitYLocalAccess

@[expose] public section

/-! The delayed traversal building the complete tuple. Each head is
prepared exactly once. A missing head returns its suffix immediately. -/
noncomputable section
namespace BitYLocal
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail smaller)
open BitYDelayCost (head closure)
open BitYCarried (pp pack Fits RTable RT room Prep Prepared size_self)
open KalaiLocalRootCRT (PrimePower moduli Tables prepareAll)
open KalaiLocalRootProgram (Code prepare)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Rate Cost)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000
variable {N W K H p q b n m e : ℕ} {D : ℤ} {L : Limits} {fs : List PrimePower}
variable {x y z a v s g u f t r ρ η : T} {i j k l : ℕ} {bits : List Bool}

namespace Build
open BitYCarried (prepBody prepEnv)
open BitYPick (Selects bounded)
variable {w w' : List Bool} {f : PrimePower}

noncomputable def step := YPrograms.code.KalaiLocalRootCRT.prepareAll._f
noncomputable def body := (T.right^[6]) step
noncomputable def base (D : ℤ) (b n : ℕ) (ρ : T) :=
  put [integer D,num b,num n] (curry 6 body) ρ
noncomputable def handler (u : T) := T.pair body.lam.lam u
noncomputable def env (u x r : T) (bits : List Bool) :=
  put [x,r,.bits bits] (curry 3 body) u

noncomputable def consArm := body.right.left.right.right
noncomputable def question := ((T.right^[4]) consArm).right.right
noncomputable def here (u x r : T) (f : PrimePower) (bits : List Bool) :=
  env u (.pair (pp f) x) r bits
noncomputable def ask (u x r : T) (f : PrimePower) (bits : List Bool) :=
  put [pp f,x,.bits bits,r] consArm (here u x r f bits)

def More (r : T) (w : List Bool) (u : T) (K : ℕ) :=
  ∃ g i j, Call r .nil g i ∧ Call g (.bits w) u j ∧ i+j ≤ K

theorem previous (h : More r w u K) {a b δ : T} {i j : ℕ} (x : Within a δ r i)
    (y : Within b δ (.bits w) j) :
    Within (((T.arg.app T.nil.literal).lam.app a).app b) δ u (i+j+K+10) := by
  obtain ⟨_,_,_,p,q,le⟩ := h
  exact (q.run (Within.app .lam x (p.run .arg .literal)) y).mono (by omega)

theorem atHead (h : Work D f.p f.e b n K H) (bits : List Bool) (ρ x r : T) :
    let out := single f.p f.e f.prime D b n bits
    ∃ y, Within question (ask (base D b n ρ) x r f bits) (.pair y (.bits out.2)) (H+120) ∧
      RO (Priced D (f.p^f.e) K) out.1 y := by
  intro out
  let e := ask (base D b n ρ) x r f bits
  obtain ⟨y,c,t⟩ := work f.prime h bits e
  have p := idx 3 (pp f) (env:=e) rfl
  have d := idx 9 (integer D) (env:=e) rfl
  have l := idx 8 (num b) (env:=e) rfl
  have a := idx 7 (num n) (env:=e) rfl
  have w := idx 1 (.bits bits) (env:=e) rfl
  refine ⟨y,?_,t⟩
  exact (Within.app (.app (.app (.app (.app (.app (.app .lam
    (.app .lam p Within.arg.fst) .lam) .literal .lam) d .lam)
    (.app .lam p Within.arg.snd.fst) .lam) l .lam) a .lam) w c).mono (by omega)

theorem empty (e : T) (bits : List Bool) :
    Within body (env e .nil .nil bits) (.pair (.pair .nil .nil) (.bits bits)) 400 := by
  have q := within_eval% body at (env e .nil .nil bits) using []
  exact q.mono (by decide)

theorem stop {e : T}
    (h : Within question (ask e x r f bits) (.pair .nil (.bits w)) H) :
    Within body (here e x r f bits) (.pair .nil (.bits w)) (H+500) := by
  have q := within_eval% body at (here e x r f bits) using [h]
  exact q.mono (by omega)

theorem missing {e : T}
    (h : Within question (ask e x r f bits) (.pair (.pair s .nil) (.bits w)) H)
    (t : More r w (.pair .nil (.bits w')) K) :
    Within body (here e x r f bits) (.pair .nil (.bits w')) (H+K+900) := by
  have q := within_eval% body at (here e x r f bits) using [h,previous t]
  exact q.mono (by omega)

theorem ready {e : T}
    (h : Within question (ask e x r f bits) (.pair (.pair s .nil) (.bits w)) H)
    (t : More r w (.pair (.pair v .nil) (.bits w')) K) :
    Within body (here e x r f bits) (.pair (.pair (.pair s v) .nil) (.bits w')) (H+K+900) := by
  have q := within_eval% body at (here e x r f bits) using [h,previous t]
  exact q.mono (by omega)

def cost (H n : ℕ) := n*(H+1400)+500
def All (N W b n K H : ℕ) :=
  ∀ f : PrimePower, f.p.size ≤ W → f.e ≤ W → (f.p^f.e).size ≤ W →
    Work (disc N) f.p f.e b n K H

theorem loop (all : All N W b n K H) (ok : Fits W fs) (bits : List Bool) (ρ η : T) :
    let v := prepareAll (disc N) b n fs bits
    ∃ y, More (delay tail (pack fs) (handler (base (disc N) b n ρ)) η) bits
        (.pair y (.bits v.2)) (cost H fs.length) ∧
      RO (Prepared N (bounded N K) fs) v.1 y := by
  induction fs generalizing bits with
  | nil =>
    let e := base (disc N) b n ρ
    have q := head (BitYDelayCost.stop tail (handler e) η) (Call.body .lam) (Call.body .lam)
    exact ⟨.pair .nil .nil,⟨_,_,_,q,Call.body (empty e bits),by simp [cost]⟩,_,rfl,rfl,trivial⟩
  | cons f fs ih =>
    let e := base (disc N) b n ρ
    let r := delay tail (pack fs) (handler e) η
    have p := head (BitYDelayCost.list (pp f) (pack fs) (handler e) η)
      (Call.body .lam) (Call.body .lam)
    obtain ⟨y,hd,rep⟩ := atHead (all f ok.prime ok.exponent ok.head) bits ρ (pack fs) r
    unfold single at hd rep
    dsimp only
    rw [prepareAll]
    cases eq : @prepare f.p ⟨f.prime⟩ (disc N) f.e b n bits with
    | mk opt w =>
      rw [eq] at hd rep
      cases opt with
      | none =>
        change y = .nil at rep
        subst y
        exact ⟨.nil,⟨_,_,_,p,Call.body (stop hd),by
          rw [List.length_cons]; unfold cost; rw [Nat.succ_mul fs.length]; omega⟩,rfl⟩
      | some c =>
        obtain ⟨v,rfl,hv,call⟩ := rep
        obtain ⟨x,q,t⟩ := ih ok.tail w
        cases ht : prepareAll (disc N) b n fs w with
        | mk opt w' =>
          rw [ht] at q t
          cases opt with
          | none =>
            change x = .nil at t
            subst x
            exact ⟨.nil,⟨_,_,_,p,Call.body (missing hd q),by
              rw [List.length_cons]; unfold cost at *; rw [Nat.succ_mul fs.length]; omega⟩,rfl⟩
          | some cs =>
            obtain ⟨s,rfl,hs,sel⟩ := t
            exact ⟨.pair (.pair v s) .nil,⟨_,_,_,p,Call.body (ready hd q),by
              rw [List.length_cons]; unfold cost; rw [Nat.succ_mul fs.length]; omega⟩,
              _,rfl,⟨_,_,rfl,hv,hs⟩,call,sel⟩

theorem full (all : All N (room N) L.blocks L.trials K H) :
    Prep N L (bounded N K) (cost H (room N)+100) := by
  intro fs ok cop le bits ρ
  let e := prepEnv N L fs bits ρ
  let u := base (disc N) L.blocks L.trials e
  have d := idx 4 (integer (disc N)) (env:=e) rfl
  have b := idx 3 (num L.blocks) (env:=e) rfl
  have a := idx 2 (num L.trials) (env:=e) rfl
  have f := idx 1 (pack fs) (env:=e) rfl
  have w := idx 0 (.bits bits) (env:=e) rfl
  have make : Within (((step.app (index 4)).app (index 3)).app (index 2)) e (handler u) 35 :=
    (Within.app (.app (.app .lam d .lam) b .lam) a .lam).mono (by decide)
  obtain ⟨y,⟨_,_,_,p,q,fit⟩,rep⟩ := loop all ok bits e (closure tail (pack fs) e)
  have len := Nat.mul_le_mul_right (H+1400) ok.length
  exact ⟨y,(q.run (BitYCarried.enter p f make) w).mono (by unfold cost at fit ⊢; omega),rep⟩

end Build
end BitYLocal
#print axioms BitYLocal.Build.full
