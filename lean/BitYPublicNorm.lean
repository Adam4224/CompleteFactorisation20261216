module

public import BitYMetadataSigned
public import BitYPublicLookups

@[expose] public section

/-! Homogeneous norm. Evaluate each coefficient once, using binary
powering on the two point coordinates. The externally supplied width
and access bounds need only hold on the actual finite field form. -/
noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible BitYMetadata
open BitYProbeCount (lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
namespace Norm
structure Input where
  d : ℕ
  f : FieldIncidences.Form d
  t : T
  W : ℕ
  K : ℕ
  x : ℕ
  y : ℕ
  coefficient : ∀ j, Call t (num j.val) (integer (f j)) K
  width : ∀ j, (f j).natAbs.size ≤ W

def arg (s : Input) := T.pair (num s.d) (.pair s.t (.pair (num s.x) (num s.y)))
def bound (s : Input) := s.d + s.W + s.K + s.x.size + s.y.size
def part (s : Input) (i : ℕ) := (if h : i<s.d+1 then s.f ⟨i,h⟩ else 0) *
  (s.x:ℤ)^i * (s.y:ℤ)^(s.d-i)
def total (s : Input) (i : ℕ) := ∑ j ∈ Finset.range i, part s j
def termWidth (s : Input) := s.W + (s.d*s.x.size+1) + (s.d*s.y.size+1)

theorem answer (s : Input) : (total s (s.d+1)).natAbs =
    BitPrivateInternalInput.norm s.f (s.x,s.y) := by
  unfold total BitPrivateInternalInput.norm
  rw [List.sum_ofFn,←Fin.sum_univ_eq_sum_range]
  simp only [part,dite_eq_left (Fin.isLt _),Fin.eta,LiteralPublicFlags.binary_pow]

theorem width (s : Input) (i : ℕ) (h : i≤s.d+1) :
    (total s i).natAbs.size ≤ termWidth s+i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have k : i<s.d+1 := h
    have w := s.width ⟨i,k⟩
    have a := BitYArithmetic.size_pow s.x i
    have b := BitYArithmetic.size_pow s.y (s.d-i)
    have x := Nat.mul_le_mul_right s.x.size (show i≤s.d by omega)
    have y := Nat.mul_le_mul_right s.y.size (Nat.sub_le s.d i)
    have va : ((s.x:ℤ)^i).natAbs.size ≤ s.d*s.x.size+1 := by
      rw [←Nat.cast_pow,Int.natAbs_natCast]
      omega
    have vb : ((s.y:ℤ)^(s.d-i)).natAbs.size ≤ s.d*s.y.size+1 := by
      rw [←Nat.cast_pow,Int.natAbs_natCast]
      omega
    have t : (part s i).natAbs.size ≤ termWidth s := by
      unfold part termWidth
      rw [dite_eq_left k]
      exact (BitYBird.int_size_mul _ _).trans (Nat.add_le_add
        ((BitYBird.int_size_mul _ _).trans (Nat.add_le_add w va)) vb)
    rw [total,Finset.sum_range_succ]
    apply (BitYBird.int_size_add _ _).trans
    have p := ih (by omega)
    unfold total at p
    omega

def steps (s : Input) := s.d+1
def enc (s : Input) (i : ℕ) := integer (total s i)
abbrev Stage := Index steps
def work (u : Stage) := bound u.1
def env := inputs arg steps enc

theorem fast : Fast arg bound (fun s => num (BitPrivateInternalInput.norm s.f (s.x,s.y))) := by
  have d : Small bound (fun s => s.d) := Small.scale.mono (by intro s; unfold bound; omega)
  have w : Small bound (fun s => s.W) := Small.scale.mono (by intro s; unfold bound; omega)
  have x : Small bound (fun s => s.x.size) := Small.scale.mono (by intro s; unfold bound; omega)
  have y : Small bound (fun s => s.y.size) := Small.scale.mono (by intro s; unfold bound; omega)
  have count : Small bound steps := d.add (.const 1)
  have wt : Small bound termWidth := (w.add ((d.mul x).add (.const 1))).add ((d.mul y).add (.const 1))
  have wd := wt.add count
  have nd : Num arg bound (fun s => s.d) := Num.of_small d Fast.input.left
  have ns : Num arg bound steps := nd.add (.const 1)
  have nx : Num arg bound (fun s => s.x) := ⟨x,Fast.input.right.right.left⟩
  have ny : Num arg bound (fun s => s.y) := ⟨y,Fast.input.right.right.right⟩
  have begin' : Fast arg bound (fun s => enc s 0) := by
    simp only [enc,total,Finset.range_zero,Finset.sum_empty]
    exact .const _
  have p : Fast env work (fun u : Stage => arg u.1) := base _ _ _ _
  have idx : Num env work (fun u : Stage => u.2.val) := BitYFeasible.index _ _ count
  have f : Signed env work (fun u : Stage => u.1.f u.2) := by
    refine ⟨(w.pull Sigma.fst).mono (fun u => u.1.width u.2),?_⟩
    have lim : Small work (fun u : Stage => u.1.K) :=
      Small.scale.mono (by intro u; unfold work bound; omega)
    refine ⟨.app (.fst (.snd (.fst .arg))) (.fst (.snd .arg)),_,(lim.add (.const 10)),?_⟩
    intro u ρ
    have a : Within .arg (.pair (env u) ρ) (env u) 2 := .arg
    exact ((u.1.coefficient u.2).run a.left.right.left a.right.left).mono (by omega)
  have prev : Signed env work (fun u : Stage => total u.1 u.2.val) :=
    ⟨(wd.pull Sigma.fst).mono (fun u => (width _ _ u.2.isLt.le).trans
      (Nat.add_le_add_left u.2.isLt.le _)),state _ _ _ _⟩
  have low : Small work (fun u : Stage => u.2.val) :=
    (count.pull Sigma.fst).mono fun u => u.2.isLt.le
  have rest := (nd.bind Sigma.fst p).sub idx
  have low' : Small work (fun u : Stage => u.1.d-u.2.val) :=
    (d.pull Sigma.fst).mono fun u => Nat.sub_le _ _
  have xx := BitYMetadata.cast ((nx.bind Sigma.fst p).pow idx low)
  have yy := BitYMetadata.cast ((ny.bind Sigma.fst p).pow rest low')
  have step : Signed env work (fun u : Stage => total u.1 (u.2.val+1)) :=
    (prev.add ((f.mul xx).mul yy)).eq (by
      intro u
      have hu : u.2.val<u.1.d+1 := u.2.isLt
      simp only [total,Finset.sum_range_succ,part,dite_eq_left hu,Nat.cast_pow]
      rfl)
  have sum : Signed arg bound (fun s => total s (steps s)) :=
    ⟨wd.mono (fun s => width s _ le_rfl), Fast.iterate (x:=enc) ns count begin' step.fast⟩
  exact (sum.abs.eq answer).fast

end Norm
end BitYPublic
#print axioms BitYPublic.Norm.fast
