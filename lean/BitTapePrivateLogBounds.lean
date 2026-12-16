module

public import BitTapePrivateLog
public import BitTapePrivateClassCheck
public import BitYSparseMain

@[expose] public section

/-! Tree record widths follow from the reached row volume once the two
omitted label fields are supplied. They are independent of log length. -/
namespace BitTape.Private.Log
open BitXCode (T num integer residue)
open TreeIO (width)
open BitYPrivate (listTree pairTree rowTree pairCodeTree)
open BitFlagScan (pair atom walk record join read)
open BitYSparse (wordBits volume FactorRoom)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)

private theorem list_bound {α : Type} (f : α→T) (g : α→BitFlagScan.Meter) (x : List α) (b : ℕ)
    (hb : 1≤b) (bound : ∀ a∈x,width (f a)+1≤b*((g a).bits+1)) :
    width (listTree f x)≤b*(walk g x).bits := by
  induction x with
  | nil => simpa only [listTree,List.foldr_nil,walk,BitFlagScan.read,TreeIO.nil_width,Nat.size_zero,zero_add,Nat.mul_one] using hb
  | cons a x ih =>
    have h := bound a List.mem_cons_self
    have t := ih (fun z hz=>bound z (List.mem_cons_of_mem _ hz))
    change width (.pair (f a) (listTree f x))≤b*((g a).bits+(walk g x).bits+1)
    rw [TreeIO.pair_width, show (g a).bits+(walk g x).bits+1=(g a).bits+1+(walk g x).bits by omega,Nat.mul_add]
    omega

theorem point_width (p : ℕ×ℕ) : width (pointTree p)≤4*(pair p).bits := by
  have x := Genus.width_num p.1
  have y := Genus.width_num p.2
  simp only [pointTree,pairTree,pair,join,BitFlagScan.read,TreeIO.pair_width]
  omega

theorem factors_width (x : SmallPart.Factors) : width (factorsTree x)≤4*(walk pair x).bits := by
  refine list_bound pointTree pair x 4 (by decide) ?_
  intro a _
  have := point_width a
  omega

theorem atom_width (a : Atom) (B : ℕ) (h : a.parent.size≤B) : width (atomTree a)+1≤(4*B+12)*((atom a).bits+1) := by
  have p := point_width a.point
  have x := factors_width a.rational
  have y := factors_width a.algebraic
  have s := Genus.width_num a.parent
  have pay := Nat.mul_le_mul_right ((atom a).bits+1) (show 4≤4*B+4 by omega)
  rw [Nat.add_mul] at pay
  have m := Nat.le_mul_of_pos_right (4*B+8) (show 0<(atom a).bits+1 by omega)
  have tot : (4*B+12)*((atom a).bits+1)=4*((atom a).bits+1)+(4*B+8)*((atom a).bits+1) := by
    rw [←Nat.add_mul,show 4+(4*B+8)=4*B+12 by omega]
  rw [tot]
  simp only [atomTree,atom,join,TreeIO.pair_width,TreeIO.nil_width] at *
  omega

theorem word_width {w : Word} {B : ℕ} (h : ∀ x∈w,x.parent.size≤B) :
    width (wordTree w)≤(4*B+12)*wordBits w :=
  list_bound atomTree atom w _ (by omega) (fun x hx=>atom_width x B (h x hx))

theorem records_width {xs : Records} {B : ℕ} (labels : ∀ x∈xs,x.1.1.size≤B)
    (parents : ∀ x∈xs,∀ a∈x.2,a.parent.size≤B) : width (recordsTree xs)≤(8*B+20)*volume xs := by
  refine list_bound recordTree record xs _ (by omega) ?_
  intro a ha
  have w := word_width (parents a ha)
  have n := Genus.width_num a.1.1
  have m := Genus.width_num a.1.2
  have nb := labels a ha
  simp only [recordTree,pairTree,pointTree,TreeIO.pair_width,record,join,BitFlagScan.read]
  change width (num a.1.1)+width (num a.1.2)+1+width (wordTree a.2)+1+1 ≤
    (8*B+20)*(a.1.2.size+1+wordBits a.2+1+1)
  simp only [Nat.mul_add,Nat.mul_one]
  have q := Nat.mul_le_mul_right (wordBits a.2) (show 4*B+12≤8*B+20 by omega)
  have z := Nat.mul_le_mul_right a.1.2.size (show 4≤8*B+20 by omega)
  omega

theorem kept_width {N i : ℕ} {xs : Records} {B V W : ℕ} {single : BitDirectPrivateSlots.Trial N}
    (origin : BitYSparse.Origin single xs) (count : i.size≤W) (vol : volume xs≤V)
    (labels : N.size≤B) (parents : ∀ x∈xs,∀ a∈x.2,a.parent.size≤B) :
    width (.pair (num i) (recordsTree xs))≤4*W+(8*B+20)*V+2 := by
  have room : FactorRoom N.size (xs.map Prod.fst) := ⟨origin.1,origin.2.1.trans_lt (Nat.lt_size_self N)⟩
  have w := records_width (fun a ha=>(room.label (List.mem_map.mpr ⟨a,ha,rfl⟩)).1.trans labels) parents
  have s := Genus.width_num i
  have q := Nat.mul_le_mul_left (8*B+20) vol
  simp only [TreeIO.pair_width]
  omega

theorem scalar_width {N i : ℕ} {r : PrivateChronological.Row N} (pos : 0<N)
    (a : r.endpoint.a.size≤N.size+3) (b : r.endpoint.r.natAbs.size≤N.size+3) :
    width (.pair (num i) (rowTree r))≤4*i.size+12*N.size+40 := by
  have h := Genus.width_num i
  have x := Genus.width_num r.endpoint.a
  have y := Class.width_int r.endpoint.r
  have : NeZero N := ⟨pos.ne'⟩
  have z := Genus.width_num r.scalar.val
  have sz := Nat.size_le_size (ZMod.val_lt r.scalar).le
  rw [rowTree,pairCodeTree,BitYPre.residue_pos pos]
  simp only [TreeIO.nil_width,TreeIO.pair_width]
  omega

theorem accepted_width {N : ℕ} (pos : 0<N) (i : ℕ) (a : KalaiClassLaw.Reduced N) (r : ZMod N) :
    width (.pair (num i) (rowTree ⟨PrivateCanonicalProduct.PairCode.ofAccepted a,r⟩))
      ≤4*i.size+12*N.size+40 :=
  scalar_width pos (Class.class_width a).1 (Class.class_width a).2

end BitTape.Private.Log
