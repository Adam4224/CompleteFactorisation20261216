module

public import BitYPacketParse
public import BitYSparseSeedRate

@[expose] public section

/-! Compute all public charges for a complete packet from the dimensions,
in time polynomial in their bit lengths. -/
namespace BitYPacket
open BitXCode BitYFeasible BitYCost BitYSparseCode
open SparseSolverField (width)
set_option maxHeartbeats 3000000

def q (m c j : ℕ) := count j m c (width m)
def debit (m c j : ℕ) := q m c j+3*q m c j+packetFee j m c (width m)+8
def base (m c j : ℕ) := T.pair (.pair (num m) (num c)) (num j)
def info (m c j : ℕ) := T.pair (num (q m c j)) (.pair (num (width m)) (num (debit m c j)))
def weight (m c j : ℕ) := m.size+c.size+j.size

abbrev Dim := ℕ × ℕ × ℕ
def inputs (d : Dim) := base d.1 d.2.1 d.2.2
def size (d : Dim) := weight d.1 d.2.1 d.2.2

theorem generate : Fast inputs size (fun d => info d.1 d.2.1 d.2.2) := by
  have table : Fast inputs size (fun d => T.pair (num d.1) (num d.2.1)) :=
    Fast.left (y:=fun d => num d.2.2) Fast.input
  have m : Num inputs size Prod.fst :=
    ⟨Small.scale.mono (by intro d; unfold size weight; omega),table.left⟩
  have c : Num inputs size (fun d => d.2.1) :=
    ⟨Small.scale.mono (by intro d; unfold size weight; omega),table.right⟩
  have j : Num inputs size (fun d => d.2.2) :=
    ⟨Small.scale.mono (by intro d; unfold size weight; omega),
    Fast.right (x:=fun d => T.pair (num d.1) (num d.2.1)) Fast.input⟩
  have n := (Num.const 64).mul (m.power 2)
  have w : BitYSeed.Bounded inputs size (fun d => width d.1) :=
    ⟨(Num.const 2).clog n,n.width.mono fun _ => Nat.clog_le_of_le_pow (Nat.lt_size_self _).le⟩
  have z := j.add ((((Num.const 3).mul m).add c).mul w.num)
  have bill := ((z.add ((Num.const 3).mul z)).add (packetNum w j m c)).add (.const 8)
  exact z.fast.pair (w.num.fast.pair bill.fast)

noncomputable def metadata := BitYSeed.body generate
noncomputable def generationCost (m c j : ℕ) := (weight m c j+2)^BitYSeed.exp generate

theorem cost_meta (m c j : ℕ) (ρ : T) :
    Within metadata (push (base m c j) metadata ρ) (info m c j) (generationCost m c j) :=
  BitYSeed.priced generate (m,c,j) _

theorem rate {X : ℕ → Type} {m c j : BitYBackend.Cost X} {a b d : ℝ}
    (hm : BitYBackend.Rate a m) (hc : BitYBackend.Rate b c) (hj : BitYBackend.Rate d j) :
    BitYBackend.Rate 0 (fun N x => generationCost (m N x) (c N x) (j N x)) :=
  (((hm.size.add hc.size).add hj.size).add (.c 2)).pow _

end BitYPacket
set_option linter.hashCommand false in
#print axioms BitYPacket.cost_meta
