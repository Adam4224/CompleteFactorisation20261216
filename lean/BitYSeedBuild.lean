module

public import BitYBinaryPoly
public import BitYDispatchEnter
public import BitYBinaryRate

@[expose] public section

/-! Cost of constructing the seed data. Both occurrences of the binary
candidate search are charged. The two coefficient functions are closures
and have separate costs on application. -/
namespace BitYSeedBuild
open BitXCode BitYCost BitYSparseCode BitYBinaryPoly BitYBinary
open BitOrderedBinarySeed (word)
open BitYBackend (Rate)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

def z := T.literal T.nil
def ix := BitXCode.index
def offset (p : T) := plus p (.literal (num 2))
def proofSlots := T.mk z (.mk z (.mk z z))
def binary := T.lam (.lam (.mk (.app (.lam build) (.app wordCode (ix 1))) proofSlots))
def base := T.mk (.app (.lam (.fst (ix 0))) (ix 3))
  (.mk z (.mk z (.mk z (.mk (.mk (ix 2) (.mk (ix 0) (.mk z z))) z))))

def assemble (c e : T) : T :=
  let a := T.app (.lam base) (.lam e)
  let b := T.app (.lam a) (.app wordCode (offset (ix 5)))
  let d := T.app (.lam b) (.lam c)
  .lam (.lam (.lam (.lam (.lam (.app (.lam d) (.app (.app binary (offset (ix 3))) z))))))

def makeSeed (c e N n h : T) :=
  T.app (.app (.app (.app (.app (assemble c e) N) n) h) z) z

theorem offset_cost {p ρ : T} {n i : ℕ} (h : Within p ρ (num n) i) :
    Within (offset p) ρ (num (n+2)) (i+15*(n+2).size+153) := by
  have le := Nat.size_le_size (show n ≤ n+2 by omega)
  have : (2:ℕ).size = 2 := by decide
  exact (plus_eval h (Within.literal (y:=num 2))).mono (by omega)

def price (d : ℕ) := 2*fee d+30*d.size+charge (d+1)+900

theorem charge_mono {a b : ℕ} (h : a ≤ b) : charge a ≤ charge b := by
  have := Nat.size_le_size h
  exact Nat.add_le_add_right (Nat.mul_le_mul h (by unfold tick; omega)) _

theorem build_seed (c e : T) {N n h ρ : T} {u d v i j l : ℕ}
    (hn : Within N ρ (num u) i) (hd : Within n ρ (num d) j) (hh : Within h ρ (num v) l) :
    ∃ y, Within (makeSeed c e N n h) ρ y (i+j+l+price (d+2)) := by
  have z := within_eval% (makeSeed c e N n h) at ρ using
    [hn,hd,hh,@offset_cost,@word_counted,@compiled]
  have le := charge_mono (bounded (d+2))
  exact ⟨_,z.mono (by unfold price; omega)⟩

theorem price_rate {X : ℕ → Type} {d : BitYBackend.Cost X} (small : Rate 0 d)
    (hit : Rate 0 (fun N x => fee (d N x))) : Rate 0 (fun N x => price (d N x)) := by
  let C := Rate.c (X:=X)
  have k := small.add (C 1)
  have h := (k.left (((C 256).left (k.size.add (C 1))).add (C 40))).add (C 25)
  exact ((((C 2).left hit).add ((C 30).left small.size)).add h).add (C 900)

end
end BitYSeedBuild
set_option linter.hashCommand false in
#print axioms BitYSeedBuild.build_seed
