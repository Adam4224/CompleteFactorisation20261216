module

public import BitTapeRationalLinks
public import BitTapeRationalSkip

@[expose] public section

/-! Consume one point, the algebraic list (unused in the rational
calculation), and every prime-power pair in the rational list. -/
namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}

open MainInternalRequestLoop (Atom)
variable (F : Family N k) (j : ℕ) {m B : ℕ}

def terms (j m : ℕ) (a : Atom) : List Entry :=
  (FifthSignedSourceWord.correction j a).map fun v=>(v.1,(m:ℤ)*v.2)

def single (B m : ℕ) (q : ℕ × ℕ) := packet F.keyResidue B (Emit.term m q.1 q.2)

theorem terms_eq (B m : ℕ) (a : Atom) :
    tape F.keyResidue B (terms j m a)=
      pairPackets F B j m ++ a.rational.flatMap (single F B m) := by
  simp only [tape,terms,FifthSignedSourceWord.correction,List.map_cons,List.map_map,List.flatMap_cons,List.flatMap_map,
    mul_one,pairPackets,List.append_assoc]
  rfl

def primes := Each.block factor .src
def point := Skip.pair.seq Skip.manyPairs
def atom := (point.seq marks).seq primes
def atomPrice (B n : ℕ) := 4*B+5+markPrice B n+B*(factorPrice B n+2)

theorem primes_exec (pos : 0<N) (width : 0<B) (hm : m<2^B) (ps : List (ℕ × ℕ))
    (fit : (stream factors ps).length≤B) :
    stage F B (den F B j) (times B m) primes (stream factors ps)
      (ps.flatMap (single F B m)) ((stream factors ps).length*(factorPrice B N.size+2)) := by
  have h := walk (F:=F) (B:=B) (P:=factor) (D:=den F B j) (M:=times B m)
    coords id (single F B m) (factorPrice B N.size) (by
      rintro ⟨p,e⟩ g
      change (stream coords (p,e)).length≤B at g
      rw [coords,pair_eq,List.length_append,nat_length,nat_length] at g
      exact (factor_exec (p:=p) (e:=e) pos width hm (by omega) (by omega)).mono
        (by rw [Nat.succ_mul];omega)) ps (by rw [List.map_id];exact fit)
  rw [List.map_id] at h
  exact h

theorem atom_exec (pos : 0<N) (width : 0<B) (hm : m<2^B) (a : Atom)
    (fit : (stream atoms (coordinates a)).length≤B) :
    stage F B (den F B j) (times B m) atom (stream atoms (coordinates a))
      (tape F.keyResidue B (terms j m a)) (atomPrice B N.size) := by
  rw [atoms,coordinates,pair_eq,pair_eq,List.length_append,List.length_append] at fit
  have alg : (stream factors a.algebraic).length≤B := by omega
  have rat : (stream factors a.rational).length≤B := by omega
  have q := (Skip.pair_exec (F:=F) (D:=den F B j) (M:=times B m) (B:=B) a.point).pair
    (Skip.many_exec _ alg)
  intro s o
  have h := q (stream factors a.rational++s) o
  have g := (h.seq (marks_exec F j _ o hm)).seq (primes_exec F j pos width hm a.rational rat s _)
  rw [atoms,coordinates,pair_eq,pair_eq,terms_eq,push_append]
  simp only [List.append_assoc] at g ⊢
  exact g.mono (by
    have le := Nat.mul_le_mul_right (factorPrice B N.size+2) rat
    unfold atomPrice
    omega)

def allAtoms := Each.block atom .src

theorem allAtoms_exec (pos : 0<N) (width : 0<B) (hm : m<2^B) (as : List Atom)
    (fit : (stream (many atoms) (as.map coordinates)).length≤B) :
    stage F B (den F B j) (times B m) allAtoms (stream (many atoms) (as.map coordinates))
      (tape F.keyResidue B (as.map (terms j m)).flatten)
        ((stream (many atoms) (as.map coordinates)).length*(atomPrice B N.size+2)) := by
  have h := walk (F:=F) (B:=B) (P:=atom) (D:=den F B j) (M:=times B m)
    atoms coordinates (fun a=>tape F.keyResidue B (terms j m a)) (atomPrice B N.size)
    (fun a ha=>(atom_exec F j pos width hm a ha).mono (by rw [Nat.succ_mul];omega)) as fit
  have eq : tape F.keyResidue B (as.map (terms j m)).flatten =
      as.flatMap (fun a=>tape F.keyResidue B (terms j m a)) := by
    clear h fit
    induction as with
    | nil => rfl
    | cons a as ih => rw [List.map_cons,List.flatten_cons,tape_append,ih,List.flatMap_cons]
  rw [eq]
  exact h

end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.allAtoms_exec
