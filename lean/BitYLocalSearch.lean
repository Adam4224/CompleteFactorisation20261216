module

public import BitYLocalEuler
public import BitYLocalAll

@[expose] public section

/-! Price every reached nonresidue-search draw and Euler test. A failed
draw returns its exact suffix. The delayed continuation receives that
same suffix only if the candidate was tested and rejected. -/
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
open KalaiFactoredBits (readIndex readIndex_lt)
open KalaiTonelliSearch (search good)
open BitYIndexRead (record)
theorem enter (h : Call (delay smaller x g (closure smaller x ρ)) .nil y i)
    (u : Within a ρ x j) (v : Within z ρ g k) :
    Within (.app (.app (.lam (.lam (BitYDelayed.call smaller))) a) z) ρ y (i+j+k+15) :=
  (Within.app (.app .lam u .lam) v (h.run (.app .lam Within.outer.left .lam) .literal)).mono (by omega)

namespace Search
variable [Fact p.Prime] {w : List Bool}

noncomputable def code := YPrograms.code.KalaiTonelliSearch.search
noncomputable def step := YPrograms.code.KalaiTonelliSearch.search._f
noncomputable def body := (T.right^[6]) step
noncomputable def base (p b : ℕ) (ρ : T) := put [num p,.nil,num b] (curry 6 body) ρ
noncomputable def handler (u : T) := T.pair body.lam.lam u
noncomputable def state (u : T) (n : ℕ) (r : T) (bits : List Bool) :=
  put [num n,r,.bits bits] (curry 3 body) u
noncomputable def branch := body.right.left.right.right.right.right.right
noncomputable def on (u : T) (n : ℕ) (r : T) (bits : List Bool) :=
  put [num n,.bits bits,r] (curry 3 branch) (state u (n+1) r bits)
noncomputable def request := branch.right.right

def opt (x : Option (ZMod p)) : T := match x with
  | none => .nil
  | some v => .pair (residue p v) .nil

def packet (x : Option (ZMod p) × List Bool) := T.pair (opt x.1) (.bits x.2)

def tick (W b : ℕ) := BitYIndexRead.fee W b+Euler.fee W+3*unitCost W+1400
def cost (W b m n : ℕ) := n*(tick W b+30*m.size+650)+450
def fee (W b n : ℕ) := cost W b n n+140

theorem empty (u r : T) (bits : List Bool) :
    Within body (state u 0 r bits) (.pair .nil (.bits bits)) 400 := by
  have a := within_eval% body at (state u 0 r bits) using []
  exact a.mono (by decide)

theorem more {u : T} (a : Within branch (on u n r bits) x H) :
    Within body (state u (n+1) r bits) x (H+15*(n+1).size+400) := by
  have s := within_eval% body at (state u (n+1) r bits) using [a,@BitYReaders.successor]
  exact s.mono (by omega)

omit [Fact p.Prime] in
theorem read (hp : p.size ≤ W) (b n : ℕ) (bits : List Bool) (ρ r : T) :
    Within request (on (base p b ρ) n r bits) (record (readIndex (p-1) b bits))
      (BitYIndexRead.fee W b+unitCost W+55) := by
  let g := on (base p b ρ) n r bits
  have s := nSub (relax hp) (show Nat.size 1 ≤ window W by
    rw [show Nat.size 1=1 from rfl]; unfold window; omega) (idx 8 (num p) (env:=g) rfl) .literal
  have l := (Nat.size_le_size (Nat.sub_le p 1)).trans hp
  exact (BitYPick.get l s (idx 6 (num b) (env:=g) rfl)
    (idx 1 (.bits bits) (env:=g) rfl)).mono (by omega)

theorem test (hp : p.size ≤ W) {a : ZMod p} {B : Bool}
    (eq : decide (good a) = B) {P E X ρ : T} {i j k : ℕ}
    (u : Within P ρ (num p) i) (v : Within E ρ .nil j) (t : Within X ρ (residue p a) k) :
    Within (((Euler.good.app P).app E).app X) ρ (.bit B) (i+j+k+Euler.fee W+40) := by
  rw [←eq]
  exact Euler.decision hp u v t

omit [Fact p.Prime] in
theorem short (hp : p.size ≤ W) (h : readIndex (p-1) b bits = ⟨none,w,k⟩) (n : ℕ) (ρ r : T) :
    Within branch (on (base p b ρ) n r bits) (.pair .nil (.bits w)) (tick W b) := by
  have s := read hp b n bits ρ r
  rw [h] at s
  have v := within_eval% branch at (on (base p b ρ) n r bits) using [s]
  exact v.mono (by unfold tick; omega)

theorem found (hp : p.size ≤ W) (h : readIndex (p-1) b bits = ⟨some i,w,k⟩)
    (yes : good ((i+1 : ℕ) : ZMod p)) (n : ℕ) (ρ r : T) :
    Within branch (on (base p b ρ) n r bits)
      (.pair (.pair (residue p (i+1 : ℕ)) .nil) (.bits w)) (tick W b) := by
  have s := read hp b n bits ρ r
  rw [h] at s
  have lt := readIndex_lt _ _ _ (congrArg KalaiFactoredBits.IndexRead.value h)
  have size := relax ((Nat.size_le_size (by omega : i+1≤p)).trans hp)
  have pos := (Fact.out : p.Prime).pos
  have v := within_eval% branch at (on (base p b ρ) n r bits)
    using [s,test hp (decide_eq_true yes),castNat pos size,BitYPre.add_apply]
  have low := (Nat.size_le_size (Nat.le_succ i)).trans size
  exact v.mono (by have := unit_ge W; unfold tick; rw [show Nat.size 1=1 from rfl]; omega)

theorem retry (hp : p.size ≤ W) (h : readIndex (p-1) b bits = ⟨some i,w,k⟩)
    (no : ¬good ((i+1 : ℕ) : ZMod p)) (prev : Build.More r w y K) (n : ℕ) (ρ : T) :
    Within branch (on (base p b ρ) n r bits) y (tick W b+K) := by
  have s := read hp b n bits ρ r
  rw [h] at s
  have lt := readIndex_lt _ _ _ (congrArg KalaiFactoredBits.IndexRead.value h)
  have size := relax ((Nat.size_le_size (by omega : i+1≤p)).trans hp)
  have pos := (Fact.out : p.Prime).pos
  have v := within_eval% branch at (on (base p b ρ) n r bits)
    using [s,test hp (decide_eq_false no),castNat pos size,BitYPre.add_apply,Build.previous prev]
  have low := (Nat.size_le_size (Nat.le_succ i)).trans size
  exact v.mono (by have := unit_ge W; unfold tick; rw [show Nat.size 1=1 from rfl]; omega)

theorem loop (hp : p.size ≤ W) (b m n : ℕ) (hn : n ≤ m) (bits : List Bool) (ρ η : T) :
    Build.More (delay smaller (num n) (handler (base p b ρ)) η) bits
      (packet (search p b n bits)) (cost W b m n) := by
  let g := base p b ρ
  induction n generalizing bits with
  | zero =>
    have a := head (BitYDelayCost.stop smaller (handler g) η) (Call.body .lam) (Call.body .lam)
    exact ⟨_,_,_,a,Call.body (empty g .nil bits),by simp [cost]⟩
  | succ n ih =>
    let r := delay smaller (num n) (handler g) η
    have a := head (BitYDelayCost.number n (handler g) η) (Call.body .lam) (Call.body .lam)
    have small := Nat.size_le_size hn
    rw [search]
    cases eq : readIndex (p-1) b bits with
    | mk opt w k =>
      cases opt with
      | none =>
        exact ⟨_,_,_,a,Call.body (more (short hp eq n ρ r)),by unfold cost; rw [Nat.succ_mul n]; omega⟩
      | some i =>
        dsimp only
        split
        · rename_i yes
          exact ⟨_,_,_,a,Call.body (more (found hp eq yes n ρ r)),by
            unfold cost; rw [Nat.succ_mul n]; omega⟩
        · rename_i no
          have p := ih (by omega) w
          exact ⟨_,_,_,a,Call.body (more (retry hp eq no p n ρ)),by
            unfold cost; rw [Nat.succ_mul n]; omega⟩

theorem run (hp : p.size ≤ W) (b n : ℕ) (bits : List Bool)
    {A B C D E ρ : T} {i j k l m : ℕ}
    (u : Within A ρ (num p) i) (v : Within B ρ .nil j)
    (s : Within C ρ (num b) k) (t : Within D ρ (num n) l) (w : Within E ρ (.bits bits) m) :
    Within (((((code.app A).app B).app C).app D).app E) ρ (packet (search p b n bits))
      (i+j+k+l+m+fee W b n) := by
  let e := put [num p,.nil,num b,num n,.bits bits] code ρ
  have a := idx 4 (num p) (env:=e) rfl
  have c := idx 2 (num b) (env:=e) rfl
  have d := idx 1 (num n) (env:=e) rfl
  have f := idx 0 (.bits bits) (env:=e) rfl
  have st : Within (((step.app (index 4)).app (.literal .nil)).app (index 2)) e
      (handler (base p b e)) 35 :=
    (Within.app (.app (.app .lam a .lam) .literal .lam) c .lam).mono (by decide)
  obtain ⟨_,_,_,r,q,le⟩ := loop hp b n n le_rfl bits e (closure smaller (num n) e)
  have z := q.run (enter r d st) f
  exact (Within.app (.app (.app (.app (.app .lam u .lam) v .lam) s .lam) t .lam)
    w z).mono (by unfold fee; omega)

theorem fee_rate {X : ℕ → Type} {w b n : Cost X} (hw : Rate 0 w)
    (hb : Rate 0 b) (hn : Rate 0 n) : Rate 0 (fun N x => fee (w N x) (b N x) (n N x)) := by
  have c := Rate.c (X:=X)
  have h := (hw.left (((c 15).left hw.size).add (c 50))).add (c 11)
  have v := (h.add (BitYClassLabel.root_rate hw)).add ((c 300).left hw)
  have u := ((v.add ((c 100).left hb)).add ((c 20).left (hb.left hw))).add (c 3000)
  have z := ((hb.left u).add ((c 15).left hb)).add (c 550)
  have t := ((z.add (Euler.fee_rate hw)).add ((c 3).left (unit_rate hw))).add (c 1400)
  exact ((hn.left ((t.add ((c 30).left hn.size)).add (c 650))).add (c 450)).add (c 140)

end Search
end BitYLocal
#print axioms BitYLocal.Search.run
