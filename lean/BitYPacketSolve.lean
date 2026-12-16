module

public import BitYPacketResult

@[expose] public section

/-! The mounted reader calls the supplied field core only on a full
packet and returns its exact original suffix on all complete reads. -/
namespace BitYPacket
open BitXCode BitYCost BitYSparseCode BitYSparseCore
open BitSparsePaidMounted (solve core coreBudget)
open BitSparseLiveReserve (Mounted)
open SparseSolverField (width)
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
noncomputable section

def input (m c j : ℕ) (x : T) (bits : List Bool) :=
  T.pair (base m c j) (.pair x (.bits bits))

def finish : T :=
  receipt (.mk (.mk (.fst .arg) (.snd (.fst (BitXCode.index 1)))) (.literal .nil))
    (plus (.snd (.snd (BitXCode.index 2))) (.fst (.snd .arg)))

def found (p : T) : T :=
  let orig := BitXCode.index 2
  let mc := T.fst (.fst orig)
  let matrix := T.fst (.snd orig)
  let src := T.mk (.mk (.snd (.fst orig)) (.fst (.snd (BitXCode.index 1))))
    (.mk mc (.fst (.fst .arg)))
  .app (.lam finish) (.app (.lam p) (.mk mc (.mk matrix (.app (.lam parse) src))))

def miss := receipt (.literal .nil)
  (plus (.app (.lam lengthBody) (.snd (.snd (BitXCode.index 2)))) (.literal (num 2)))

def selectArm (p : T) := T.branch .arg miss (found p)
def readOn (p : T) := T.app (.lam (selectArm p))
  (read (.fst .arg) (.snd (.snd (BitXCode.index 1))))
def runBody (p : T) := T.app (.lam (readOn p)) (.app (.lam metadata) (.fst .arg))

def cost (f : ℕ → ℕ → ℕ → ℕ) (m c s j : ℕ) :=
  generationCost m c j + BitYCoin.price (q m c j) + q m c j*(tick (q m c j)+15) +
    parsePrice j m c (width m) + f m c s + 15*(debit m c j).size +
    64*(coreBudget m c s (width m)).size + 15*(q m c j).size + 550

abbrev RAnswer := RO (RP (RO (RL (RP RN (RZ 2)))) (RL RB))

variable {p : T} {f : ℕ → ℕ → ℕ → ℕ} {m c : ℕ} {x : T}

theorem run (spec : CoreSpec p f) {M : Mounted m c} (h : RMount m c M x)
    (j : ℕ) (bits : List Bool) (ρ : T) :
    ∃ t, Within (runBody p) (push (input m c j x bits) (runBody p) ρ)
      (paid t (solve M j bits).work) (cost f m c M.visits j) ∧
      RAnswer (solve M j bits).value t := by
  let arg := input m c j x bits
  let t0 := push arg (runBody p) ρ
  have src : Within .arg t0 (input m c j x bits) 2 := .arg
  have e0 := Within.app .lam src.left (cost_meta m c j t0)
  let t1 := push (info m c j) (readOn p) t0
  have fields : Within .arg t1 (info m c j) 2 := .arg
  have e1 := prefixCost fields.left (idx 1 arg (env:=t1) rfl).right.right
  by_cases len : bits.length < q m c j
  · obtain ⟨v,b⟩ := incomplete M len
    rw [short _ _ len] at e1
    rw [v,b]
    let t2 := push .nil (selectArm p) t1
    have orig := idx 2 arg (env:=t2) rfl
    have l := Within.app .lam orig.right.right (length_cost _ bits len.le t2)
    have z := paid_eval (Within.literal (y:=.nil)) (plus_eval l (Within.literal (y:=num 2)))
    have b1 := Nat.mul_le_mul_right (tick (q m c j)+15) len.le
    have b2 := Nat.size_le_size len.le
    have b3 : (2:ℕ).size = 2 := by decide
    exact ⟨.nil,(Within.app .lam e0 (Within.app .lam e1 (Within.no .arg z))).mono
      (by unfold cost; omega),rfl⟩
  obtain ⟨a,tail,full,_⟩ := enough (q m c j) bits (Nat.le_of_not_gt len)
  rw [full] at e1
  let w := KalaiExactCoin.encode (q m c j) a
  have hfront := front (q m c j) a
  let first := T.pair (.pair (.bits w) (.bits tail)) .nil
  have he : Within (read (.fst .arg) (.snd (.snd (BitXCode.index 1)))) t1 first
      (3+(4+1+1)+BitYCoin.price (q m c j)+3) := by
    simp only [BitYCoin.output,hfront.1] at e1
    exact e1
  let t2 := push first (selectArm p) t1
  obtain ⟨pkt,rest,y,seen,ep,hp⟩ := parsed j m c (width m) w hfront.2.symm t2
  obtain ⟨v,b⟩ := complete M full seen
  obtain ⟨t,coreRun,answer⟩ := spec M pkt h hp t2
  have orig := idx 2 arg (env:=t2) rfl
  have dim := idx 1 (info m c j) (env:=t2) rfl
  have head : Within .arg t2 first 2 := .arg
  have pack := Within.app .lam ((orig.left.right.mk dim.right.left).mk
    (orig.left.left.mk head.left.left)) ep
  have call := Within.app .lam (orig.left.left.mk (orig.right.left.mk pack)) coreRun
  let t3 := push (paid t (core M pkt).work) finish t2
  have res : Within .arg t3 (paid t (core M pkt).work) 2 := .arg
  have bill := plus_eval (idx 2 (info m c j) (env:=t3) rfl).right.right res.right.left
  have node := (res.left.mk (idx 1 first (env:=t3) rfl).left.right).mk (Within.literal (y:=.nil))
  have saved := paid_eval node bill
  have size := Nat.size_le_size (core M pkt).fits
  rw [v,b]
  refine ⟨.pair (.pair t (.bits tail)) .nil,?_,⟨_,rfl,_,_,rfl,answer,bool_bits tail⟩⟩
  exact (Within.app .lam e0 (Within.app .lam he
    (Within.yes head (Within.app .lam call saved)))).mono (by unfold cost; omega)

end
end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.run
