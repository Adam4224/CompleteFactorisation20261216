module

public import BitYPreDenseProduct
public import BitYPreDenseGrowth

@[expose] public section

/-! Visit bounds for trimming and inspecting the last nonzero coefficient
of a dense residue list. -/
namespace BitYPre

open BitXCode BitYCost BitCantorDenseCoefficients
open BitCantorDenseDegree (trim leading degree lc zero)

set_option maxRecDepth 12000

abbrev leadFrame (x b ρ : T) : T := .pair x (.pair b ρ)

def backHead : T := .fst (.fst .outer)

def backTest : T := .app (.app (.app zmodEqCode (.snd (.snd .outer))) backHead) (.literal .nil)

private theorem back_test_counted {n : ℕ} (pos : 0<n) (x : ZMod n) (rest : Dense (ZMod n))
    (v body loop : T) :
    Within backTest (leadFrame v body (leadFrame (denseTree (x::rest)) loop (num n)))
      (.bit (decide (x=0))) (residueBasicCost n.size+29) := by
  let env := leadFrame v body (leadFrame (denseTree (x::rest)) loop (num n))
  have number : Within (.snd (.snd .outer)) env (num n) 5 := Within.outer.right.right
  have coeff : Within backHead env (residue n x) 5 := Within.outer.left.left
  have z : residue n (0:ZMod n)=.nil := by rw [residue_pos pos,ZMod.val_zero,num_zero]
  have zero : Within (.literal .nil) env (residue n (0:ZMod n)) 1 := by rw [z]; exact Within.literal
  exact (mod_eq_counted pos number coeff zero).mono (by omega)

def denseTrimBack : T := .branch .arg (.branch backTest (.mk backHead (.literal .nil)) (.literal .nil))
  (.mk backHead .arg)

def denseTrimLoop : T := .branch .arg (.literal .nil)
  (.app (.lam denseTrimBack) (.app .self (.snd .arg)))

def denseTrimCode : T := .lam (.lam (.app (.mk (.literal denseTrimLoop) (index 1)) (index 0)))

theorem dense_trim_body {n : ℕ} (pos : 0<n) (a : Dense (ZMod n)) :
    Within denseTrimLoop (leadFrame (denseTree a) denseTrimLoop (num n))
      (denseTree (trim a)) (a.length*denseUnitCost n+4) := by
  induction a with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons x p ih =>
    let env := leadFrame (denseTree (x::p)) denseTrimLoop (num n)
    let inner := leadFrame (denseTree (trim p)) denseTrimBack env
    have past := Within.app (Within.self : Within .self env _ 2)
      (Within.arg.right : Within (.snd .arg) env (denseTree p) 3) ih
    have old : Within backHead inner (residue n x) 5 := Within.outer.left.left
    have cmp := back_test_counted pos x p (denseTree (trim p)) denseTrimBack denseTrimLoop
    have done : Within denseTrimBack inner (denseTree (trim (x::p))) (residueBasicCost n.size+50) := by
      cases found : trim p with
      | nil =>
        rw [trim,found]
        have nil : Within .arg inner .nil 2 := by
          simpa only [inner,found,denseTree,List.foldr_nil] using (Within.arg : Within .arg inner _ 2)
        by_cases zx : x=0
        · rw [decide_eq_true zx] at cmp
          rw [ite_eq_left zx]
          exact (Within.no nil (Within.yes cmp Within.literal)).mono (by omega)
        · rw [decide_eq_false zx] at cmp
          rw [ite_eq_right zx]
          exact (Within.no nil (Within.no cmp (Within.mk old Within.literal))).mono (by omega)
      | cons y q =>
        rw [trim,found]
        have tr : Within .arg inner (.pair (residue n y) (denseTree q)) 2 := by
          simpa only [inner,found,denseTree,List.foldr_cons] using (Within.arg : Within .arg inner _ 2)
        exact (Within.yes tr (Within.mk old tr)).mono (by omega)
    exact (Within.yes Within.arg (Within.app Within.lam past done)).mono (by
      rw [List.length_cons,Nat.succ_mul]
      unfold denseUnitCost
      omega)

theorem dense_trim_counted {N A ρ : T} {n i j : ℕ} {a : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j) :
    Within (.app (.app denseTrimCode N) A) ρ (denseTree (trim a)) (i+j+a.length*denseUnitCost n+100) := by
  let body := T.app (.mk (.literal denseTrimLoop) (index 1)) (index 0)
  let env := leadFrame (denseTree a) body (leadFrame (num n) (.lam body) ρ)
  have hn' : Within (index 1) env (num n) 4 := indexed 1 rfl
  have ha' : Within (index 0) env (denseTree a) 2 := indexed 0 rfl
  have run := Within.app (Within.mk (Within.literal (y := denseTrimLoop)) hn') ha' (dense_trim_body pos a)
  exact (Within.app (Within.app Within.lam hn Within.lam) ha run).mono (by omega)

def denseLeadingBack : T :=
  let nz := T.mk (.mk (.literal (num 0)) backHead) (.literal .nil)
  let advance := T.mk (.mk (.app succCode (.fst (.fst .arg))) (.snd (.fst .arg))) (.literal .nil)
  .branch .arg (.branch backTest nz (.literal .nil)) advance

def denseLeadingLoop : T := .branch .arg (.literal .nil)
  (.app (.lam denseLeadingBack) (.app .self (.snd .arg)))

def denseLeadingCode : T := .lam (.lam (.app (.mk (.literal denseLeadingLoop) (index 1)) (index 0)))

def denseLeadRound (n w : ℕ) : ℕ := residueBasicCost n.size+15*w+90

def leadingTree {n : ℕ} : Option (ℕ × ZMod n) → T
  | none => .nil
  | some (i,x) => .pair (.pair (num i) (residue n x)) .nil

theorem dense_leading_body {n w : ℕ} (pos : 0<n) (a : Dense (ZMod n)) (len : a.length≤w) :
    Within denseLeadingLoop (leadFrame (denseTree a) denseLeadingLoop (num n))
      (leadingTree (leading a)) (a.length*denseLeadRound n w+4) := by
  induction a with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons x p ih =>
    let env := leadFrame (denseTree (x::p)) denseLeadingLoop (num n)
    let inner := leadFrame (leadingTree (leading p)) denseLeadingBack env
    have hlen : p.length≤w := Nat.le_of_succ_le len
    have past := Within.app (Within.self : Within .self env _ 2)
      (Within.arg.right : Within (.snd .arg) env (denseTree p) 3) (ih hlen)
    have old : Within backHead inner (residue n x) 5 := Within.outer.left.left
    have cmp := back_test_counted pos x p (leadingTree (leading p)) denseLeadingBack denseLeadingLoop
    have done : Within denseLeadingBack inner (leadingTree (leading (x::p)))
        (residueBasicCost n.size+15*w+50) := by
      cases found : leading p with
      | none =>
        rw [leading,found]
        have nil : Within .arg inner .nil 2 := by
          simpa only [inner,found,leadingTree] using (Within.arg : Within .arg inner _ 2)
        by_cases zx : x=0
        · rw [decide_eq_true zx] at cmp
          rw [ite_eq_left zx]
          exact (Within.no nil (Within.yes cmp Within.literal)).mono (by omega)
        · rw [decide_eq_false zx] at cmp
          rw [ite_eq_right zx]
          exact (Within.no nil (Within.no cmp (Within.mk (Within.mk Within.literal old) Within.literal))).mono (by omega)
      | some v =>
        obtain ⟨i,c⟩ := v
        have isz : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
        have iw := isz.trans ((leading_index found).le.trans hlen)
        rw [leading,found]
        have tr : Within .arg inner (.pair (.pair (num i) (residue n c)) .nil) 2 := by
          simpa only [inner,found,leadingTree] using (Within.arg : Within .arg inner _ 2)
        exact (Within.yes tr (Within.mk (Within.mk (succ_apply tr.left.left) tr.left.right) Within.literal)).mono (by omega)
    exact (Within.yes Within.arg (Within.app Within.lam past done)).mono (by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul,denseLeadRound]
      omega)

theorem dense_leading_counted {N A ρ : T} {n i j w : ℕ} {a : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j) (len : a.length≤w) :
    Within (.app (.app denseLeadingCode N) A) ρ (leadingTree (leading a))
      (i+j+a.length*denseLeadRound n w+40) := by
  let body := T.app (.mk (.literal denseLeadingLoop) (index 1)) (index 0)
  let env := leadFrame (denseTree a) body (leadFrame (num n) (.lam body) ρ)
  have hn' : Within (index 1) env (num n) 4 := indexed 1 rfl
  have ha' : Within (index 0) env (denseTree a) 2 := indexed 0 rfl
  have run := Within.app (Within.mk (Within.literal (y := denseLeadingLoop)) hn') ha' (dense_leading_body pos a len)
  exact (Within.app (Within.app Within.lam hn Within.lam) ha run).mono (by omega)

def denseInspectCode (g : T) : T :=
  .lam (.lam (.app (.lam g) (.app (.app denseLeadingCode (index 1)) (index 0))))

def degreeBack : T := .branch .arg (.literal (num 0)) (.fst (.fst .arg))
def lcBack : T := .branch .arg (.literal .nil) (.snd (.fst .arg))
def zeroBack : T := .branch .arg (.literal (.bit true)) (.literal (.bit false))

def denseDegreeCode : T := denseInspectCode degreeBack
def denseLcCode : T := denseInspectCode lcBack
def denseZeroCode : T := denseInspectCode zeroBack

private theorem inspect_counted {N A ρ g y : T} {n i j : ℕ} {a : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j)
    (last : ∀ cap, Within g (leadFrame (leadingTree (leading a)) g cap) y 8) :
    Within (.app (.app (denseInspectCode g) N) A) ρ y
      (i+j+a.length*denseLeadRound n a.length+120) := by
  let body := T.app (.lam g) (.app (.app denseLeadingCode (index 1)) (index 0))
  let env := leadFrame (denseTree a) body (leadFrame (num n) (.lam body) ρ)
  have hn' : Within (index 1) env (num n) 4 := indexed 1 rfl
  have ha' : Within (index 0) env (denseTree a) 2 := indexed 0 rfl
  have got := dense_leading_counted pos hn' ha' (le_refl a.length)
  have run := Within.app Within.lam got (last env)
  exact (Within.app (Within.app Within.lam hn Within.lam) ha run).mono (by omega)

theorem dense_degree_counted {N A ρ : T} {n i j : ℕ} {a : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j) :
    Within (.app (.app denseDegreeCode N) A) ρ (num (degree a))
      (i+j+a.length*denseLeadRound n a.length+120) := by
  apply inspect_counted pos hn ha
  intro cap
  unfold degree
  cases h : leading a with
  | none => exact (Within.no Within.arg Within.literal).mono (by decide)
  | some v =>
    obtain ⟨_,_⟩ := v
    exact (Within.yes Within.arg Within.arg.left.left).mono (by decide)

theorem dense_lc_counted {N A ρ : T} {n i j : ℕ} {a : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j) :
    Within (.app (.app denseLcCode N) A) ρ (residue n (lc a))
      (i+j+a.length*denseLeadRound n a.length+120) := by
  apply inspect_counted pos hn ha
  intro cap
  unfold lc
  cases h : leading a with
  | none =>
    change Within lcBack (leadFrame .nil lcBack cap) (residue n 0) 8
    rw [residue_pos pos,ZMod.val_zero,num_zero]
    exact (Within.no Within.arg Within.literal).mono (by decide)
  | some v =>
    obtain ⟨_,_⟩ := v
    exact (Within.yes Within.arg Within.arg.left.right).mono (by decide)

theorem dense_zero_counted {N A ρ : T} {n i j : ℕ} {a : Dense (ZMod n)}
    (pos : 0<n) (hn : Within N ρ (num n) i) (ha : Within A ρ (denseTree a) j) :
    Within (.app (.app denseZeroCode N) A) ρ (.bit (zero a))
      (i+j+a.length*denseLeadRound n a.length+120) := by
  apply inspect_counted pos hn ha
  intro cap
  unfold zero
  cases h : leading a with
  | none => exact (Within.no Within.arg Within.literal).mono (by decide)
  | some v =>
    obtain ⟨_,_⟩ := v
    exact (Within.yes Within.arg Within.literal).mono (by decide)

end BitYPre
