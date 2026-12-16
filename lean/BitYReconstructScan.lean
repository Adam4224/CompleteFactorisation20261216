module

public import BitYReconstructLiftSupport
public import BitYScalarCompare

@[expose] public section

/-! The seed scan charges and remembers the test at each address. It
stops at the first successful seed, retaining its exact accumulated debit. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitYScalar (optionTree)
open BitPublicOrderClock (Run)
open BitPublicLiftClock (scanRun)

set_option maxRecDepth 21000
set_option maxHeartbeats 7200000

def scanAfter : T :=
  let old := T.fst .outer
  let A := T.fst (.snd (.snd .outer))
  let cursor := T.mk (suc (.fst old)) (pred (.snd old))
  let later := T.app (.snd .outer) cursor
  let found := T.mk (.fst .arg) (plus (.snd .arg) (suc A))
  .branch (.fst .arg) (.app (.lam billThree) (.mk later (.mk (.snd .arg) (suc A)))) found

def scanLoop : T :=
  let test := T.snd .outer
  let A := T.fst .outer
  .branch (.snd .arg) (.mk (.literal .nil) (suc A))
    (.app (.lam scanAfter) (.app test (.fst .arg)))

def scanCode (M P I C : T) :=
  T.app (.mk (.literal scanLoop) (.mk M P)) (.mk I C)

def scanEnv (A : ℕ) (f : T) (i fuel : ℕ) :=
  push (.pair (num i) (num fuel)) scanLoop (.pair (num A) f)

def scanWork (B F : ℕ) := F+240*B+240

abbrev Trial {X : Type} (B F : ℕ) (enc : X → T) (test : ℕ → Run (Option X))
    (p : T) (first last : ℕ) :=
  ∀ i, first ≤ i → i<last → (test i).2.size≤B →
    Call p (num i) (runTree (optionTree enc) (test i)) (F*(test i).2)

theorem scan_loop_counted {X : Type} (A B F : ℕ) (enc : X → T) (test : ℕ → Run (Option X))
    (p : T) (i fuel : ℕ) (width : (i+fuel).size≤B) (fit : (scanRun A test i fuel).2.size≤B)
    (call : Trial B F enc test p i (i+fuel)) :
    Within scanLoop (scanEnv A p i fuel) (runTree (optionTree enc) (scanRun A test i fuel))
      (scanWork B F*(scanRun A test i fuel).2) := by
  induction fuel generalizing i with
  | zero =>
    let e := scanEnv A p i 0
    have up : A.size≤B := (Nat.size_le_size (Nat.le_succ A)).trans fit
    have ready : Within (.snd .arg) e .nil 3 := by rw [←num_zero]; exact Within.arg.right
    have a : Within (.fst .outer) e (num A) 4 := Within.outer.left
    have bound := Nat.le_mul_of_pos_right (scanWork B F) (show 0<A+1 by omega)
    have room : 15*B+20≤scanWork B F := by unfold scanWork; omega
    exact (Within.no ready (Within.mk (Within.literal (y:=.nil)) (suc_small a up))).mono
      (show _≤scanWork B F*(A+1) from by omega)
  | succ n ih =>
    let e := scanEnv A p i (n+1)
    let s := test i
    let f := scanRun A test (i+1) n
    have d : Within (.snd .arg) e (num (n+1)) 3 := Within.arg.right
    have cb : Within (.snd .outer) e p 4 := Within.outer.right
    have ix : Within (.fst .arg) e (num i) 3 := Within.arg.left
    let e' := push (runTree (optionTree enc) s) scanAfter e
    have a : Within (.fst (.snd (.snd .outer))) e' (num A) 6 := Within.outer.right.right.left
    have pay : Within (.snd .arg) e' (num s.2) 3 := Within.arg.right
    have rst := Nat.le_mul_of_pos_right (240*B+240) (show 0<A+1 by omega)
    cases got : s.1 with
    | none =>
      have result : scanRun A test i (n+1) = (f.1,s.2+f.2+(A+1)) := by
        simp only [scanRun,show test i=s from rfl,got,f]
      have fit' : (s.2+f.2+(A+1)).size≤B := by rwa [result] at fit
      have clip {v : ℕ} (h : v≤s.2+f.2+(A+1)) : v.size≤B := (Nat.size_le_size h).trans fit'
      have run := (call i le_rfl (by omega) (clip (v:=s.2) (by omega))).run cb ix
      change Within _ _ _ (4+3+F*s.2+1) at run
      have done : Within (.fst .arg) e' .nil 3 := by
        have h : Within (.fst .arg) e' (optionTree enc s.1) 3 := Within.arg.left
        rw [got] at h
        exact h
      have outerI : Within (.fst (.fst .outer)) e' (num i) 5 := Within.outer.left.left
      have outerN : Within (.snd (.fst .outer)) e' (num (n+1)) 5 := Within.outer.left.right
      have wI := (Nat.size_le_size (show i ≤ i+(n+1) by omega)).trans width
      have wN := (Nat.size_le_size (show n+1 ≤ i+(n+1) by omega)).trans width
      have bounds : i+1+n=i+(n+1) := by omega
      have next := ih (i+1) (bounds.symm ▸ width) (clip (v:=f.2) (by omega))
        (fun j lo hi h => call j (by omega) (by omega) h)
      change Within _ _ _ (scanWork B F*f.2) at next
      have inc := suc_small outerI wI
      have dec := (pred_apply outerN).mono (show _≤5+15*B+6 by omega)
      rw [show n+1-1=n by omega] at dec
      have tail := Within.app Within.outer.right (Within.mk inc dec) next
      have bill := bill_three (optionTree enc f.1) e' (a:=s.2) (b:=f.2) (c:=A+1)
        (clip (by omega)) (clip (by omega)) (clip (by omega)) (clip (by omega))
      have later := Within.app Within.lam (Within.mk tail (Within.mk pay (suc_small a (clip (v:=A) (by omega))))) bill
      have leave : Within scanAfter e' (runTree (optionTree enc) (f.1,s.2+f.2+(A+1)))
          (scanWork B F*f.2+220*B+200) :=
        (Within.no done later).mono (by omega)
      have out := Within.positive (a:=.mk (.literal .nil) (suc (.fst .outer))) d (Nat.zero_lt_succ n)
        (Within.app Within.lam run leave)
      rw [result]
      refine out.mono ?_
      change _≤scanWork B F*(s.2+f.2+(A+1))
      rw [Nat.mul_add _ (s.2+f.2),Nat.mul_add _ s.2 f.2]
      have one := Nat.mul_le_mul_right s.2 (show F≤scanWork B F by unfold scanWork; omega)
      have extra := rst.trans (Nat.mul_le_mul_right (A+1) (show 240*B+240≤scanWork B F by unfold scanWork; omega))
      omega
    | some x =>
      have res : scanRun A test i (n+1) = (some x,s.2+(A+1)) := by
        simp only [scanRun,show test i=s from rfl,got]
      have fit' : (s.2+(A+1)).size≤B := by rwa [res] at fit
      have clip {v : ℕ} (h : v≤s.2+(A+1)) : v.size≤B := (Nat.size_le_size h).trans fit'
      have run := (call i le_rfl (by omega) (clip (v:=s.2) (by omega))).run cb ix
      change Within _ _ _ (4+3+F*s.2+1) at run
      have done : Within (.fst .arg) e' (.pair (enc x) .nil) 3 := by
        have h : Within (.fst .arg) e' (optionTree enc s.1) 3 := Within.arg.left
        rw [got] at h
        exact h
      have base := suc_small a (clip (v:=A) (by omega))
      have bill := plus_small pay base (clip (by omega)) (clip (by omega))
      have leave : Within scanAfter e' (runTree (optionTree enc) (some x,s.2+(A+1))) (95*B+60) :=
        (Within.yes done (Within.mk done bill)).mono (by omega)
      have out := Within.positive (a:=.mk (.literal .nil) (suc (.fst .outer))) d (Nat.zero_lt_succ n)
        (Within.app Within.lam run leave)
      rw [res]
      refine out.mono ?_
      change _≤scanWork B F*(s.2+(A+1))
      rw [Nat.mul_add]
      have one := Nat.mul_le_mul_right s.2 (show F≤scanWork B F by unfold scanWork; omega)
      have extra := rst.trans (Nat.mul_le_mul_right (A+1) (show 240*B+240≤scanWork B F by unfold scanWork; omega))
      omega

theorem scan_counted {X : Type} {M P I C ρ p : T} {A B F ni np nx nc i fuel : ℕ}
    (enc : X → T) (test : ℕ → Run (Option X)) (m : Within M ρ (num A) ni)
    (h : Within P ρ p np) (start : Within I ρ (num i) nx) (count : Within C ρ (num fuel) nc)
    (width : (i+fuel).size≤B) (fit : (scanRun A test i fuel).2.size≤B)
    (call : Trial B F enc test p i (i+fuel)) :
    Within (scanCode M P I C) ρ (runTree (optionTree enc) (scanRun A test i fuel))
      (ni+np+nx+nc+scanWork B F*(scanRun A test i fuel).2+5) :=
  (Within.app (Within.mk Within.literal (Within.mk m h)) (Within.mk start count)
    (scan_loop_counted A B F enc test p i fuel width fit call)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.scan_counted
